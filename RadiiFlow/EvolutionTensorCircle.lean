module

public import RadiiFlow.EvolutionTensorInverse

/-! # Identification of the diffusion terms along principal great circles -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}


open GuanMa GuanMa.Parallel Real
variable (B u) (i j a : Fin n)

def curve (t : ℝ) := (point B u a t).val

@[simp] theorem curve_zero : curve B u a 0 = u.val := by simp [curve]

theorem curve_second : deriv (deriv (curve B u a)) 0 = -u.val := by
  have he : deriv (curve B u a) = fun t =>
      -sin t • u.val + cos t • direction B u a := by
    funext t
    exact (((Real.hasDerivAt_cos t).smul_const u.val).add
      ((Real.hasDerivAt_sin t).smul_const (direction B u a))).deriv
  rw [he]
  refine (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
    ((Real.hasDerivAt_cos 0).smul_const (direction B u a))).deriv.trans ?_
  simp

theorem transport_eq (t : ℝ) (ht : 0 < 1 + cos t) :
    transport B u i (curve B u a t) = vector B u a i t := by
  have hn : ‖curve B u a t‖ = 1 := norm_eq_of_mem_sphere (point B u a t)
  have he : unit (curve B u a t) = curve B u a t := by simp [Continuation.unit,hn]
  have hc : curve B u a t = cos t • u.val + sin t • direction B u a := rfl
  have hq : q B u i (curve B u a t) = sin t * δ i a * (1 + cos t)⁻¹ := by
    rw [q,hn,hc]
    simp [inner_add_right,real_inner_smul_right,perpendicular,normal,dot,δ]
  rw [transport,he,hq,hc,vector]
  by_cases h : i = a
  · subst i
    simp only [δ,ite_true,mul_one]
    have h₁ : sin t * (1 + cos t)⁻¹ * (1 + cos t) = sin t := by field_simp
    have h₂ : 1 - sin t * (1 + cos t)⁻¹ * sin t = cos t := by
      field_simp
      nlinarith [sin_sq_add_cos_sq t]
    rw [← add_assoc,← one_smul ℝ u.val,smul_smul,← add_smul,smul_add,smul_smul,smul_smul,
      mul_one,h₁,sub_add_eq_sub_sub,sub_right_comm]
    rw [← one_smul ℝ (direction B u a),smul_smul,mul_one,← sub_smul,h₂]
    simp [sub_eq_add_neg,add_comm]
  · simp [δ,h]

theorem shape_circle (h : Hom B.s) :
    (fun t => shape B u (curve B u a t)) =ᶠ[𝓝 (0:ℝ)] pathMatrix B u a := by
  have hc : ContinuousAt (fun t => 1 + cos t) 0 := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds (show (0:ℝ) < 1 + cos 0 by simp))] with t ht
  funext b c
  rw [shape_entry B u b c (show curve B u a t ≠ 0 from unit_ne (point B u a t)) h,
    transport_eq B u b a t ht,transport_eq B u c a t ht]
  have he : unit (curve B u a t) = curve B u a t := by
    simp [Continuation.unit,curve]
  rw [he]
  rfl

theorem shape_ray (h : Hom B.s) (s : ℝ) (hs : 0 < s) :
    shape B u (s • u.val) = shape B u u.val := by
  have he : unit (s • u.val) = u.val := by
    simp [Continuation.unit,norm_smul,abs_of_pos hs,smul_smul,hs.ne']
  have hv (b : Fin n) : transport B u b (s • u.val) = direction B u b := by
    simp [transport,q,real_inner_smul_right,normal]
  funext b c
  rw [shape_entry B u b c (smul_ne_zero hs.ne' (unit_ne u)) h,he,hv,hv,shape_initial B u h]
  exact Spatial.principal_basis u B b c

theorem along_circle {g : Ambient n → ℝ} (hc : ContDiffAt ℝ ∞ g u.val)
    (hr : ∀ s : ℝ, 0 < s → g (s • u.val) = g u.val) :
    twice (fun t => g (curve B u a t)) =
      dd g u.val (direction B u a) (direction B u a) := by
  have h₁ : HasDerivAt (fun s : ℝ => s • u.val) u.val 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const u.val
  have h₂ : HasFDerivAt g (fderiv ℝ g u.val) ((1:ℝ) • u.val) := by
    simpa using (hc.differentiableAt (by simp)).hasFDerivAt
  have h₃ : fderiv ℝ g u.val u.val = 0 := (h₂.comp_hasDerivAt 1 h₁).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq
      ((lt_mem_nhds zero_lt_one).mono fun _ hs => hr _ hs))
  have hd : ContDiffAt ℝ ∞ (curve B u a) 0 := by
    unfold curve point circle
    fun_prop
  have he : ContDiffAt ℝ ∞ g (curve B u a 0) := by rwa [curve_zero]
  have hf : deriv (curve B u a) 0 = direction B u a := (point_deriv B u a).deriv
  rw [twice_comp he hd,hf,curve_second,curve_zero,map_neg,h₃,neg_zero,add_zero]
  rfl

theorem dd_shape_circle (h : Hom B.s) :
    dd (shape B u) u.val (direction B u a) (direction B u a) i j =
      twice (fun s => pathMatrix B u a s i j) := by
  rw [← dd_entry _ _ (shape_c B u) i j]
  have hc := contDiffAt_pi.mp (contDiffAt_pi.mp (shape_c B u) i) j
  rw [← along_circle B u a hc (fun s hs => by rw [shape_ray B u h s hs])]
  have he : (fun t => shape B u (curve B u a t) i j) =ᶠ[𝓝 (0:ℝ)] fun t =>
      pathMatrix B u a t i j :=
    (shape_circle B u a h).mono fun _ ht => congrFun (congrFun ht i) j
  exact he.deriv.deriv_eq

theorem dd_inverse_circle (h : Hom B.s) (hs : B.Strict) :
    dd (inverse ∘ shape B u) u.val (direction B u a) (direction B u a) i j =
      twice (fun s => inverse (pathMatrix B u a s) i j) := by
  have hu := inverse_comp (shape_c B u) (hs u) (shape_initial B u h)
  rw [← dd_entry _ _ hu i j]
  have hc := contDiffAt_pi.mp (contDiffAt_pi.mp hu i) j
  rw [← along_circle B u a hc (fun s hs => by simp [shape_ray B u h s hs])]
  have he : (fun t => (inverse ∘ shape B u) (curve B u a t) i j) =ᶠ[𝓝 (0:ℝ)] fun t =>
      inverse (pathMatrix B u a t) i j :=
    (shape_circle B u a h).mono fun _ ht =>
      congrFun (congrFun (congrArg inverse ht) i) j
  exact he.deriv.deriv_eq

end RadiiFlow.EvolutionTensor
