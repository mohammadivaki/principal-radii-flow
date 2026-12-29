module

public import RadiiFlow.LossFrame
public import ChristoffelMinkowski.SupportBody

/-! # The bodies of revolution in Example 4.1 -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Homotopy ChristoffelMinkowski.Spherical

variable {n : ℕ}

theorem latitude_continuous (a : Sphere n) : Continuous (latitude a) :=
  continuous_arcsin.comp (continuous_const.inner continuous_subtypeVal)

theorem perturbed_smooth (a : Sphere n) (ε : ℝ) (u : Sphere n) :
    ∃ G : Space n → ℝ, ContDiffAt ℝ ∞ G u.val ∧
      ∀ᶠ v in 𝓝 u, G v.val = rotational a (perturbed ε) v := by
  have hi : ContDiffAt ℝ ∞ (fun z : Space n => ⟪a.val,z⟫) u.val :=
    (innerSL ℝ a.val).contDiff.contDiffAt
  rcases (latitude_bound a u).eq_or_lt with h | h
  · obtain ⟨c,hc⟩ := profile_affine_at_pole h
    refine ⟨fun z => 1 + c * ⟪a.val,z⟫ + ε, by fun_prop, ?_⟩
    filter_upwards [(latitude_continuous a).continuousAt.eventually hc] with v hv
    rw [rotational,perturbed,hv,sin_latitude]
  · have hl := neg_pi_div_two_lt_arcsin.mp (abs_lt.mp h).1
    have hu := arcsin_lt_pi_div_two.mp (abs_lt.mp h).2
    refine ⟨fun z => perturbed ε (arcsin ⟪a.val,z⟫), ?_, Eventually.of_forall fun _ => rfl⟩
    have hh : ContDiff ℝ ∞ (perturbed ε) := profile_smooth.add contDiff_const
    exact hh.contDiffAt.comp u.val ((contDiffAt_arcsin hl.ne' hu.ne).comp u.val hi)

theorem weight_smooth_sphere (a : Sphere n) (q : ℝ) (u : Sphere n) :
    ∃ G : Space n → ℝ, ContDiffAt ℝ ∞ G u.val ∧
      ∀ v : Sphere n, G v.val = rotational a (weight q) v := by
  have hi : ContDiffAt ℝ ∞ (fun z : Space n => ⟪a.val,z⟫) u.val :=
    (innerSL ℝ a.val).contDiff.contDiffAt
  let G (z : Space n) := 1 - ⟪a.val,z⟫ ^ 2 + 1/2
  have he (v : Sphere n) : G v.val = base (latitude a v) := by
    unfold G base
    rw [← sin_latitude]
    linarith [sin_sq_add_cos_sq (latitude a v)]
  have hp : 0 < G u.val := (he u).symm ▸ base_pos _
  refine ⟨fun z => G z ^ q,(contDiffAt_rpow_const_of_ne hp.ne').comp u.val
    (by unfold G; fun_prop : ContDiffAt ℝ ∞ G u.val), ?_⟩
  intro v
  exact congrArg (fun r : ℝ => r ^ q) (he v)

private def projection (a u : Sphere n) := u.val - sin (latitude a u) • a.val

private theorem projection_norm (a u : Sphere n) : ‖projection a u‖ = cos (latitude a u) := by
  have hc : 0 ≤ cos (latitude a u) := cos_arcsin_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) hc).mp
  rw [projection,norm_sub_sq_real,norm_eq_of_mem_sphere,real_inner_smul_right,
    real_inner_comm,← sin_latitude,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,sq_abs]
  linarith [sin_sq_add_cos_sq (latitude a u)]

private def unitHorizontal (a u : Sphere n) := (cos (latitude a u))⁻¹ • projection a u

private theorem contact_inner (a u : Sphere n) :
    ⟪unitHorizontal a u,u.val⟫ = cos (latitude a u) := by
  rw [unitHorizontal,projection,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,real_inner_smul_left,← sin_latitude]
  rw [show (1:ℝ)^2 - sin (latitude a u) * sin (latitude a u) = cos (latitude a u)^2 by
    linarith [sin_sq_add_cos_sq (latitude a u)]]
  by_cases h : cos (latitude a u) = 0
  · rw [h]; norm_num
  · field_simp

private theorem horizontal_inner (a u v : Sphere n) :
    ⟪unitHorizontal a u,v.val⟫ ≤ cos (latitude a v) := by
  have ho : ⟪unitHorizontal a u,a.val⟫ = 0 := by
    rw [unitHorizontal,projection,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,real_inner_comm,sin_latitude]
    ring
  have hn : ‖unitHorizontal a u‖ ≤ 1 := by
    have hc : 0 ≤ cos (latitude a u) := cos_arcsin_nonneg _
    rw [unitHorizontal,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (inv_nonneg.mpr hc), projection_norm]
    by_cases h : cos (latitude a u) = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have h := (real_inner_le_norm (unitHorizontal a u) (projection a v)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rwa [one_mul,projection_norm,projection,inner_sub_right,real_inner_smul_right,ho,
    mul_zero,sub_zero] at h

theorem horizontal_nonneg {θ : ℝ} (hθ : |θ| ≤ π / 2) : 0 ≤ horizontal θ := by
  rcases hθ.eq_or_lt with h | h
  · have h' : horizontal |θ| = horizontal θ := by
      rcases le_total 0 θ with hl | hl
      · rw [abs_of_nonneg hl]
      · rw [abs_of_nonpos hl, horizontal_neg]
    rw [← h',h,horizontal]
    simp
  · exact (horizontal_pos h).le

/-- Attainment of support in each direction in the full ambient space. -/
theorem perturbed_isSupport (a : Sphere n) {ε : ℝ} (he : 0 ≤ ε) :
    Support.IsSupport (Approximation.body (rotational a (perturbed ε)))
      (rotational a (perturbed ε)) := by
  intro u
  let θ := latitude a u
  let X := horizontal θ • unitHorizontal a u + axial θ • a.val + ε • u.val
  refine ⟨⟨X,?_,?_⟩, ?_⟩
  · intro v
    have h := mul_le_mul_of_nonneg_left (horizontal_inner a u v)
      (horizontal_nonneg (latitude_bound a u))
    have hc := real_inner_le_norm u.val v.val
    rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,one_mul] at hc
    have hs := support_inequality (latitude_bound a v) (latitude_bound a u)
    simp only [X,inner_add_left,real_inner_smul_left,rotational,perturbed,θ]
    rw [← sin_latitude a v]
    exact add_le_add ((add_le_add_left h _).trans hs)
      (mul_le_of_le_one_right he hc)
  · simp only [X,inner_add_left,real_inner_smul_left,rotational,perturbed,θ]
    rw [contact_inner,← sin_latitude,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,profile]
    ring
  · rintro _ ⟨x,hx,rfl⟩
    exact hx u

theorem perturbed_body (a : Sphere n) {ε : ℝ} (he : 0 ≤ ε) :
    ∃ K : Set (Space n), IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧
      Support.IsSupport K (rotational a (perturbed ε)) := by
  have hc : Continuous (rotational a (perturbed ε)) :=
    (profile_smooth.continuous.add continuous_const).comp (latitude_continuous a)
  refine ⟨_, Approximation.compact_body hc,Approximation.convex_body _,?_,
    perturbed_isSupport a he⟩
  apply (Approximation.mem_interior_iff hc).mpr
  intro u
  rw [gap,inner_zero_left,sub_zero,rotational,perturbed]
  exact add_pos_of_pos_of_nonneg (profile_pos (latitude_bound a u)) he

/-- Restrict a putative support function to a meridian through the axis. -/
theorem meridian_of_support (j : Fin n) (a : Sphere n) {K : Set (Space n)} {f : ℝ → ℝ}
    (hs : Support.IsSupport K (rotational a f)) : MeridianSupport f := by
  obtain ⟨_,e,_⟩ := principal_constant a zero_lt_one
  let w : Sphere n := ⟨e j, by rw [Metric.mem_sphere,dist_zero_right]; exact e.norm_eq_one j⟩
  have hw : ⟪a.val,w.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e j).prop
  have ho : ⟪w.val,a.val⟫ = 0 := by rw [real_inner_comm,hw]
  let P (x : Space n) : Plane := (⟪x,w.val⟫,⟪x,a.val⟫)
  refine ⟨P '' K, ?_⟩
  intro θ hθ
  have hl : latitude a (circle w a ho θ) = θ := by
    simp only [latitude,circle,inner_add_right,real_inner_smul_right,hw,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,one_pow,mul_zero,zero_add,mul_one]
    exact arcsin_sin (abs_le.mp hθ).1 (abs_le.mp hθ).2
  have h := hs (circle w a ho θ)
  rw [rotational,hl] at h
  have he (x : Space n) : (P x).1 * cos θ + (P x).2 * sin θ =
      ⟪x,(circle w a ho θ).val⟫ := by
    simp only [P,circle,inner_add_right,real_inner_smul_right]
    ring
  constructor
  · obtain ⟨x,hx,hx'⟩ := h.1
    exact ⟨P x,mem_image_of_mem _ hx,(he x).trans hx'⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (he x).trans_le (h.2 (mem_image_of_mem _ hx))

end RadiiFlow.Loss
