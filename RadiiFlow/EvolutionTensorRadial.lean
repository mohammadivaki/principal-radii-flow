module

public import RadiiFlow.EvolutionTensorCalc

/-! # The homogeneous extension in Lemma 2.3 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Continuation Parabolic Estimates
variable {n : ℕ} {u : Directions n} {B : WeakLimit.Support (Ambient n) n}

structure Hom (f : Ambient n → ℝ) : Prop where
  hom : ∀ a : ℝ, 0 ≤ a → ∀ x, f (a • x) = a * f x
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x

theorem homogeneous (z : Spherical.Space n) : Hom (Spatial.extSupport z) := by
  constructor
  · intro a ha x
    rcases ha.eq_or_lt with rfl | h
    · simp [Spatial.extSupport,extend]
    by_cases hx : x = 0
    · simp [hx,Spatial.extSupport,extend]
    simp [Spatial.extSupport,extend,hx,h.ne',norm_smul,abs_of_pos h,smul_smul,mul_assoc]
  · intro x hx
    let y : Directions n := ⟨_,unit_mem hx⟩
    have hc := (contDiffAt_norm ℝ hx).mul
      ((Spherical.Space.smooth z y).comp (f:=Continuation.unit) x (unit_smooth hx))
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with v hv
    change extend _ v = ‖v‖ * extend _ (Continuation.unit v)
    rw [extend_dir _ (show Directions n from ⟨_,unit_mem hv⟩)]
    rw [extend,dite_eq_right hv]
    rfl

namespace Hom

variable {x : Ambient n} {a : ℝ} {g : Ambient n → ℝ} (hg : Hom g)
include hg

theorem c2 (x : Ambient n) (hx : x ≠ 0) : ContDiffAt ℝ 2 g x :=
  (hg.smooth x hx).of_le (by simp)

theorem fderiv_smul (hx : x ≠ 0) (ha : 0 < a) :
    fderiv ℝ g (a • x) = fderiv ℝ g x := by
  have hd := ((hg.c2 _ (smul_ne_zero ha.ne' hx)).differentiableAt two_ne_zero).hasFDerivAt.comp
    (f := fun z => a • z) x ((hasFDerivAt_id x).const_smul a)
  have he : g ∘ (fun z => a • z) =ᶠ[𝓝 x] a • g := Eventually.of_forall (hg.hom a ha.le)
  have h₁ := ((hg.c2 x hx).differentiableAt two_ne_zero).hasFDerivAt.const_smul a
  have hh := hd.unique (h₁.congr_of_eventuallyEq he)
  ext w
  apply mul_left_cancel₀ ha.ne'
  simpa using DFunLike.congr_fun hh w

theorem fderiv₂_smul (hx : x ≠ 0) (ha : 0 < a) :
    fderiv ℝ (fderiv ℝ g) (a • x) = a⁻¹ • fderiv ℝ (fderiv ℝ g) x := by
  have h₁ := (((hg.c2 _ (smul_ne_zero ha.ne' hx)).fderiv_right (m := 1)
    le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun z => a • z) x
      ((hasFDerivAt_id x).const_smul a)
  have h₂ := (((hg.c2 x hx).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt
  have he : fderiv ℝ g ∘ (fun z => a • z) =ᶠ[𝓝 x] fderiv ℝ g :=
    (eventually_ne_nhds hx).mono fun _ hz => hg.fderiv_smul hz ha
  have hh := h₁.unique (h₂.congr_of_eventuallyEq he)
  rw [← hh]
  ext v w
  simp [ha.ne']

theorem euler (hx : x ≠ 0) : fderiv ℝ g x x = g x := by
  have hd : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have h₁ : HasFDerivAt g (fderiv ℝ g x) ((1 : ℝ) • x) := by
    simpa using ((hg.c2 x hx).differentiableAt two_ne_zero).hasFDerivAt
  have h₂ : HasDerivAt (fun r : ℝ => r * g x) (g x) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (g x)
  exact (h₁.comp_hasDerivAt 1 hd).unique
    (h₂.congr_of_eventuallyEq ((lt_mem_nhds zero_lt_one).mono fun r hr => hg.hom r hr.le x))

theorem radial_zero (hx : x ≠ 0) : fderiv ℝ (fderiv ℝ g) x x = 0 := by
  have hd : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have h₁ : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) ((1 : ℝ) • x) := by
    simpa using (((hg.c2 x hx).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt
  exact (h₁.comp_hasDerivAt 1 hd).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((lt_mem_nhds zero_lt_one).mono fun _ hr => hg.fderiv_smul hx hr))


theorem zero_right (hx : x ≠ 0) (v : Ambient n) : dd g x v x = 0 := by
  rw [dd,(hg.c2 x hx).isSymmSndFDerivAt (by simp) v x,hg.radial_zero hx]
  rfl

theorem zero_left (hx : x ≠ 0) (v : Ambient n) : dd g x x v = 0 := by
  rw [dd,hg.radial_zero hx]
  rfl

theorem form_eq (hx : x ≠ 0) (v w : Ambient n) : form g x v w = dd g x v w := by
  rw [form,hg.euler hx,sub_self,zero_mul,add_zero,(hg.c2 x hx).isSymmSndFDerivAt
    (by simp) w v]
  rfl

theorem d_radial (hx : x ≠ 0) (v w : Ambient n) :
    d (fun y => dd g y x w) x v = -dd g x v w := by
  have hc := hg.smooth x hx
  have hd := ((hc.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞)
    (by simp)).differentiableAt (by simp)
  have he : (fun y => fderiv ℝ (fderiv ℝ g) y (id y)) =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_ne_nhds hx).mono fun _ hy => hg.radial_zero hy
  have h₀ := DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) v
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_id x)).fderiv] at h₀
  unfold dd d
  rw [((hd.hasFDerivAt.clm_apply (hasFDerivAt_const x x)).clm_apply
    (hasFDerivAt_const w x)).fderiv]
  have h := DFunLike.congr_fun h₀ w
  simp at h ⊢
  linarith

end Hom

end RadiiFlow.EvolutionTensor
