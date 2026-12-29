module

public import RadiiFlow.Loss
public import RadiiFlow.LossLocalProblem

/-! # The initial support and weight for the short-time problem -/

@[expose] public section
noncomputable section
namespace RadiiFlow.LossLocal
open Set Metric Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical Spherical.Newton
open ChristoffelMinkowski.Short
open RadiiFlow.Loss

variable {n j : ℕ}

def initialHeight (z : ℝ) :=
  if z ∈ Icc (-1:ℝ) 1 then profile (arcsin z) else 1 + (axial (π/2) - 1) * |z|

private theorem initialHeight_smooth {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ContDiffAt ℝ ∞ initialHeight z := by
  let c := axial (π/2) - 1
  rcases hz.1.eq_or_lt with h | h
  · subst z
    have hc : Tendsto (fun u : ℝ => arcsin (-u)) (𝓝 (-1)) (𝓝 (π/2)) := by
      simpa only [Function.comp_def,neg_neg,arcsin_one] using!
        (continuous_arcsin.comp continuous_neg).tendsto (-1)
    have he : initialHeight =ᶠ[𝓝 (-1:ℝ)] fun u => 1 + c * -u := by
      filter_upwards [hc.eventually near_pole,gt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with u hu hu'
      unfold initialHeight
      split
      next h =>
        have he := hu.1
        rw [arcsin_neg,profile_even,sin_neg,sin_arcsin h.1 h.2] at he
        exact he
      next => rw [abs_of_neg hu']
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun u : ℝ => 1 + c * -u) (-1)).congr_of_eventuallyEq he
  rcases hz.2.eq_or_lt with h' | h'
  · subst z
    have hc : Tendsto arcsin (𝓝 1) (𝓝 (π/2)) := arcsin_one ▸ continuous_arcsin.tendsto 1
    have he : initialHeight =ᶠ[𝓝 (1:ℝ)] fun u => 1 + c * u := by
      filter_upwards [hc.eventually near_pole,lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with u hu hu'
      unfold initialHeight
      split
      next h => exact hu.1.trans (by rw [sin_arcsin h.1 h.2])
      next => rw [abs_of_pos hu']
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun u : ℝ => 1 + c * u) 1).congr_of_eventuallyEq he
  refine (profile_smooth.contDiffAt.comp z
    (contDiffAt_arcsin h.ne' h'.ne)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds h h'] with u hu
  exact ite_eq_left hu

def support (a : Directions n) (x : Ambient n) := initialHeight ⟪a.val,x⟫

private theorem inner_bounds (a u : Directions n) : ⟪a.val,u.val⟫ ∈ Icc (-1:ℝ) 1 := by
  rw [← sin_latitude]
  exact ⟨neg_one_le_sin _,sin_le_one _⟩

theorem support_value (a u : Directions n) : support a u.val = rotational a profile u :=
  ite_eq_left (inner_bounds a u)

theorem support_smooth (a : Directions n) : Smooth (support a) :=
  fun u => (initialHeight_smooth (inner_bounds a u)).comp u.val
    (innerSL ℝ a.val).contDiff.contDiffAt

theorem ambient_weight (a : Directions n) (q : ℝ) :
    ∃ φ : Ambient n → ℝ, ContDiff ℝ ∞ φ ∧ ∀ u : Directions n, φ u.val = rotational a (Loss.weight q) u := by
  let r (z : Ambient n) := 1 - ⟪a.val,z⟫ ^ 2 + 1/2
  have hh : ContDiff ℝ ∞ (fun z : Ambient n => ⟪a.val,z⟫) := (innerSL ℝ a.val).contDiff
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have he (u : Directions n) : r u.val = Loss.base (latitude a u) := by
    unfold r Loss.base
    rw [← sin_latitude]
    linarith [sin_sq_add_cos_sq (latitude a u)]
  have hs : sphere (0 : Ambient n) 1 ⊆ {z | 0 < r z} := by
    intro x hx
    exact (base_pos _).trans_eq (he ⟨x,hx⟩).symm
  obtain ⟨φ,hφ,_,hv⟩ := extend_smooth (fun z => r z ^ q)
    (isCompact_sphere _ _) (isOpen_lt continuous_const hr.continuous) hs
    (fun z hz => ((contDiffAt_rpow_const_of_ne (ne_of_gt hz)).comp z hr.contDiffAt).contDiffWithinAt)
  refine ⟨φ,hφ,fun u => ?_⟩
  exact (hv _ u.prop).eq_of_nhds.trans (congrArg (fun x => x ^ q) (he u))

private theorem shift_form (s : Ambient n → ℝ) (x v w : Ambient n) :
    form (fun z => s z + 1) x v w = form s x v w + ⟪v,w⟫ := by
  have h : fderiv ℝ (fun z => s z + 1) = fderiv ℝ s := funext fun _ => fderiv_add_const _
  rw [form,h,form]
  ring

def radii (m : Fin n) (a u : Directions n) :=
  spectrum m (meridian profile (latitude a u)) (parallelRadius profile (latitude a u))

/-- The diagonalization used for the Newton coefficients remains valid
when the meridian radius vanishes. Translate the matrix by the identity. -/
theorem frame (m : Fin n) (a u : Directions n) :
    ∃ e : Fin n → Ambient n, Frame u.val e ∧
      (fun i l => form (support a) u.val (e i) (e l)) = diag (radii m a u) := by
  let s := fun z => support a z + 1
  let r := spectrum m (meridian (perturbed 1) (latitude a u))
    (parallelRadius (perturbed 1) (latitude a u))
  have hs : Smooth s := fun v => (support_smooth a v).add contDiffAt_const
  have he : (fun x : Directions n => s x.val) = rotational a (perturbed 1) := by
    funext x
    unfold s
    rw [support_value]
    rfl
  have hp : PrincipalRadii (fun x : Directions n => s x.val) u r := by
    rw [he]
    refine ⟨?_,perturbed_frame m a u 1⟩
    intro i
    have h := (strict_perturbation zero_lt_one).2.2 _ (latitude_bound a u)
    unfold r Loss.spectrum
    split
    · exact h.2.1
    · exact h.2.2
  obtain ⟨e,hef,hf⟩ := Newton.principal_form hs hp
  refine ⟨e,hef,?_⟩
  funext i l
  have h : form s u.val (e i) (e l) = diag r i l := congrFun (congrFun hf i) l
  unfold s at h
  rw [shift_form,hef.orth] at h
  by_cases hil : i = l
  · subst l
    by_cases h' : i = m <;>
      simpa only [diag,r,radii,Loss.spectrum,h',↓reduceIte,perturbed_meridian,perturbed_parallel,
        meridian_profile,add_left_inj] using h
  · simp only [diag,ite_eq_right hil,add_zero] at h
    simpa only [diag,ite_eq_right hil] using h

theorem base_of_profile (hj : j+1 < n) (a : Directions n) :
    ∃ c : ℝ, Base j c (support a) := by
  have hc := Smooth.cont (support_smooth a)
  let _ : Nonempty (Directions n) := directions_nonempty n
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    hc.continuousOn
  have hp : 0 < support a u.val := by rw [support_value]; exact profile_pos (latitude_bound a u)
  let m : Fin n := ⟨j+1,hj⟩
  obtain ⟨b,hb,hb'⟩ := example_4_1_ellipticity hj m
  refine ⟨_,⟨hp,support_smooth a,fun v => hm (mem_univ v),b,hb,?_⟩⟩
  intro x
  obtain ⟨e,he,h⟩ := frame m a x
  refine ⟨e,radii m a x,he,h,fun i => ?_⟩
  simpa only [radii,perturbed_zero] using hb' 0 le_rfl _ (latitude_bound a x) i

end RadiiFlow.LossLocal
