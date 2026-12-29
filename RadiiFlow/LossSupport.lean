module

public import RadiiFlow.LossMixed
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The initial supporting lines and the obstruction at a negative meridian radius -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

theorem support_gap (θ α : ℝ) :
    profile θ - (horizontal α * cos θ + axial α * sin θ) =
      ∫ x in α..θ, radius x * sin (θ-x) := by
  have hc : Continuous (fun x => radius x * cos x) := radius_smooth.continuous.mul continuous_cos
  have hs : Continuous (fun x => radius x * sin x) := radius_smooth.continuous.mul continuous_sin
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 α) (hc.intervalIntegrable α θ)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hs.intervalIntegrable (μ := volume) α θ) (hs.intervalIntegrable θ (π / 2))
  have hi : (∫ x in α..θ, radius x * sin (θ-x)) =
      ∫ x in α..θ, sin θ * (radius x * cos x) - cos θ * (radius x * sin x) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [sin_sub]; ring
  have ha : Continuous (fun x => sin θ * (radius x * cos x)) := continuous_const.mul hc
  have hb : Continuous (fun x => cos θ * (radius x * sin x)) := continuous_const.mul hs
  rw [hi,intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    profile,horizontal,horizontal,axial,axial,← h₁,← h₂]
  ring

theorem support_inequality {θ α : ℝ} (hθ : |θ| ≤ π / 2) (hα : |α| ≤ π / 2) :
    horizontal α * cos θ + axial α * sin θ ≤ profile θ := by
  rw [← sub_nonneg, support_gap]
  obtain ⟨hl,hu⟩ := abs_le.mp hθ
  obtain ⟨hl',hu'⟩ := abs_le.mp hα
  rcases le_total α θ with h | h
  · apply intervalIntegral.integral_nonneg h
    intro x hx
    apply mul_nonneg (radius_nonneg _)
    exact sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.2) (by linarith [hx.1])
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg h
    intro x hx
    rw [← mul_neg, ← sin_neg, neg_sub]
    apply mul_nonneg (radius_nonneg _)
    exact sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1) (by linarith [hx.2])

/-- The restriction to a meridian of any support function has this property.
The set may be the orthogonal projection of the original body onto the plane. -/
def MeridianSupport (f : ℝ → ℝ) : Prop :=
  ∃ K : Set Plane, ∀ θ : ℝ, |θ| ≤ π / 2 →
    IsGreatest ((fun z : Plane => z.1 * cos θ + z.2 * sin θ) '' K) (f θ)

theorem perturbed_support {ε : ℝ} (he : 0 ≤ ε) : MeridianSupport (perturbed ε) := by
  let z (x : ℝ) : Plane := (horizontal x + ε * cos x, axial x + ε * sin x)
  refine ⟨z '' {x : ℝ | |x| ≤ π / 2}, ?_⟩
  intro θ hθ
  constructor
  · refine ⟨z θ, ⟨θ,hθ,rfl⟩, ?_⟩
    dsimp [z, perturbed, profile]
    linear_combination ε * sin_sq_add_cos_sq θ
  · rintro _ ⟨_,⟨α,hα,rfl⟩,rfl⟩
    have hc := mul_le_mul_of_nonneg_left (cos_le_one (α-θ)) he
    rw [cos_sub] at hc
    dsimp [z,perturbed]
    linarith only [hc,support_inequality hθ hα]

theorem local_min_second_nonneg {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hm : IsLocalMin f 0) : 0 ≤ deriv (deriv f) 0 := by
  by_contra! h
  have hd := (contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp) 0
  have hneg := right_negative hd.hasDerivAt h
  rw [hm.deriv_eq_zero] at hneg
  obtain ⟨b,hb,hb'⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hneg
  have hmin : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0 ≤ f t :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hm
  obtain ⟨t,ht,ht'⟩ := (hmin.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 b from
    (nhdsGT_basis _).mem_of_mem hb)).exists
  obtain ⟨u,hu,hu'⟩ := exists_deriv_eq_slope f ht'.1 hs.continuous.continuousOn
    (hs.differentiable (by simp)).differentiableOn
  have hp : deriv f u < 0 := hb' (show u ∈ Ioo 0 b from ⟨hu.1,hu.2.trans ht'.2⟩)
  rw [hu'] at hp
  exact hp.not_ge (div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'.1.le))

theorem support_meridian_nonneg {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hf : MeridianSupport f) :
    0 ≤ meridian f 0 := by
  obtain ⟨K,hK⟩ := hf
  obtain ⟨z,hz,h0⟩ := (hK 0 (by rw [abs_zero]; positivity)).1
  dsimp only at h0
  let F : ℝ → ℝ := fun θ => f θ - (z.1 * cos θ + z.2 * sin θ)
  have hm : IsLocalMin F 0 := by
    filter_upwards [belt_nhds] with θ hθ
    have h := (hK θ (by linarith [pi_pos])).2 (mem_image_of_mem _ hz)
    change f 0 - (z.1 * cos 0 + z.2 * sin 0) ≤ f θ - (z.1 * cos θ + z.2 * sin θ)
    rw [h0, sub_self]
    exact sub_nonneg.mpr h
  have hs' : ContDiff ℝ ∞ F :=
    hs.sub ((contDiff_const.mul contDiff_cos).add (contDiff_const.mul contDiff_sin))
  have dh (t : ℝ) := (hs.differentiable (by simp) t).hasDerivAt
  have df : deriv F = fun t => deriv f t - (z.1 * -sin t + z.2 * cos t) := by
    funext t
    exact ((dh t).fun_sub (((hasDerivAt_cos t).const_mul z.1).fun_add
      ((hasDerivAt_sin t).const_mul z.2))).deriv
  have hd := (contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp) 0
  have d₂ := (hd.hasDerivAt.fun_sub (((hasDerivAt_sin 0).fun_neg.const_mul z.1).fun_add
    ((hasDerivAt_cos 0).const_mul z.2))).deriv
  have h := local_min_second_nonneg hs' hm
  rw [df,d₂] at h
  simp only [sin_zero,cos_zero] at h h0
  rw [meridian,← h0]
  linarith

end RadiiFlow.Loss
