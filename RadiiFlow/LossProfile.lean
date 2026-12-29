module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-! # The initial profile in Example 4.1 (pp. 15–16)

The meridian radius vanishes on the closed equatorial belt. We choose it
constant near the poles. This also gives regularity in a height coordinate. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

/-- Smooth, even, π-periodic choice of the function r on p. 16. -/
def radius (θ : ℝ) : ℝ := smoothTransition (-2 * cos (2 * θ))

theorem radius_smooth : ContDiff ℝ ∞ radius := by
  unfold radius
  exact smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => -2 * cos (2 * x)))

theorem radius_nonneg (θ : ℝ) : 0 ≤ radius θ := smoothTransition.nonneg _

@[simp] theorem radius_neg (θ : ℝ) : radius (-θ) = radius θ := by
  simp only [radius, mul_neg, cos_neg]

theorem radius_periodic : Function.Periodic radius π := by
  intro θ
  rw [radius, mul_add, cos_add_two_pi, radius]

theorem radius_belt {θ : ℝ} (hθ : |θ| ≤ π / 4) : radius θ = 0 := by
  apply smoothTransition.zero_of_nonpos
  have hc : 0 ≤ cos (2 * θ) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.mp hθ).1])
      (by linarith [(abs_le.mp hθ).2])
  linarith

theorem radius_off_belt {θ : ℝ} (h : π / 4 < |θ|) (hθ : |θ| ≤ π / 2) :
    0 < radius θ := by
  apply smoothTransition.pos_of_pos
  have hc := cos_neg_of_pi_div_two_lt_of_lt (x := 2 * |θ|) (by linarith)
    (by linarith [Real.pi_pos])
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_mul, cos_abs] at hc
  linarith

theorem radius_near_pole : ∀ᶠ θ in 𝓝 (π / 2 : ℝ), radius θ = 1 := by
  have hc : Continuous (fun x : ℝ => -2 * cos (2 * x)) := by fun_prop
  have hp : (1:ℝ) < -2 * cos (2 * (π / 2)) := by
    rw [show 2 * (π / 2) = π by ring, cos_pi]
    norm_num
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  exact smoothTransition.one_of_one_le (le_of_lt hx)

def axial (θ : ℝ) : ℝ := ∫ α in (0:ℝ)..θ, radius α * cos α
def horizontal (θ : ℝ) : ℝ := ∫ α in θ..(π / 2), radius α * sin α

/-- The two integrals defining the initial support function on p. 16. -/
def profile (θ : ℝ) : ℝ := sin θ * axial θ + cos θ * horizontal θ

theorem axial_deriv (θ : ℝ) : HasDerivAt axial (radius θ * cos θ) θ := by
  have hc := radius_smooth.continuous.mul Real.continuous_cos
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem horizontal_deriv (θ : ℝ) :
    HasDerivAt horizontal (-(radius θ * sin θ)) θ := by
  have hc : Continuous (fun x => radius x * sin x) := radius_smooth.continuous.mul Real.continuous_sin
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem axial_smooth : ContDiff ℝ ∞ axial := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun θ => (axial_deriv θ).differentiableAt, ?_⟩
  rw [show deriv axial = fun θ => radius θ * cos θ from funext fun θ => (axial_deriv θ).deriv]
  exact radius_smooth.mul Real.contDiff_cos

theorem horizontal_smooth : ContDiff ℝ ∞ horizontal := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun θ => (horizontal_deriv θ).differentiableAt, ?_⟩
  rw [show deriv horizontal = fun θ => -(radius θ * sin θ) from
    funext fun θ => (horizontal_deriv θ).deriv]
  exact (radius_smooth.mul Real.contDiff_sin).neg

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  (Real.contDiff_sin.mul axial_smooth).add (Real.contDiff_cos.mul horizontal_smooth)

theorem profile_deriv (θ : ℝ) :
    HasDerivAt profile (cos θ * axial θ - sin θ * horizontal θ) θ := by
  convert ((hasDerivAt_sin θ).fun_mul (axial_deriv θ)).fun_add
    ((hasDerivAt_cos θ).fun_mul (horizontal_deriv θ)) using 1
  · rfl
  · ring

theorem profile_deriv_eq :
    deriv profile = fun θ => cos θ * axial θ - sin θ * horizontal θ :=
  funext fun θ => (profile_deriv θ).deriv

theorem profile_second (θ : ℝ) :
    HasDerivAt (deriv profile) (radius θ - profile θ) θ := by
  rw [profile_deriv_eq]
  convert ((hasDerivAt_cos θ).fun_mul (axial_deriv θ)).sub
    ((hasDerivAt_sin θ).fun_mul (horizontal_deriv θ)) using 1
  unfold profile
  linear_combination -(radius θ) * Real.sin_sq_add_cos_sq θ

/-- The radius in the meridian and the common transverse radius. -/
def meridian (f : ℝ → ℝ) (θ : ℝ) : ℝ := deriv (deriv f) θ + f θ

def transverse (f : ℝ → ℝ) (θ : ℝ) : ℝ := f θ - tan θ * deriv f θ

@[simp] theorem meridian_profile (θ : ℝ) : meridian profile θ = radius θ := by
  rw [meridian, (profile_second θ).deriv, sub_add_cancel]

theorem transverse_profile {θ : ℝ} (hθ : cos θ ≠ 0) :
    transverse profile θ = horizontal θ / cos θ := by
  rw [transverse, profile_deriv_eq, profile, tan_eq_sin_div_cos]
  field_simp
  linear_combination horizontal θ * Real.sin_sq_add_cos_sq θ

@[simp] theorem axial_zero : axial 0 = 0 := by simp [axial]
@[simp] theorem profile_deriv_zero : deriv profile 0 = 0 := by simp [profile_deriv_eq]
@[simp] theorem profile_zero : profile 0 = horizontal 0 := by simp [profile]

theorem axial_neg (θ : ℝ) : axial (-θ) = -axial θ := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := θ) (fun u => radius u * cos u)
  simp only [radius_neg, cos_neg, neg_zero] at h
  rw [axial, axial, h, intervalIntegral.integral_symm]

theorem horizontal_neg (θ : ℝ) : horizontal (-θ) = horizontal θ := by
  have hc : Continuous (fun x => radius x * sin x) := radius_smooth.continuous.mul Real.continuous_sin
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := θ) (fun u => radius u * sin u)
  simp only [radius_neg, sin_neg, neg_zero, mul_neg, intervalIntegral.integral_neg] at h
  unfold horizontal
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-θ) 0)
    (hc.intervalIntegrable 0 (π / 2)), ← h, intervalIntegral.integral_symm θ 0, neg_neg,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable θ 0)
      (hc.intervalIntegrable 0 (π / 2))]

theorem profile_even (θ : ℝ) : profile (-θ) = profile θ := by
  simp [profile, axial_neg, horizontal_neg]


theorem horizontal_pos_right {θ : ℝ} (h : 0 ≤ θ) (ht : θ < π / 2) :
    0 < horizontal θ := by
  apply intervalIntegral.integral_pos ht
  · exact (radius_smooth.continuous.mul Real.continuous_sin).continuousOn
  · intro x hx
    exact mul_nonneg (radius_nonneg x) (Real.sin_nonneg_of_nonneg_of_le_pi
      (h.trans hx.1.le) (by linarith [hx.2, pi_pos]))
  · refine ⟨π / 2, right_mem_Icc.mpr ht.le, ?_⟩
    rw [sin_pi_div_two, mul_one]
    exact radius_off_belt (by rw [abs_of_pos (by positivity : 0 < π / 2)]; linarith [pi_pos])
      (by rw [abs_of_pos (by positivity : 0 < π / 2)])

theorem horizontal_pos {θ : ℝ} (h : |θ| < π / 2) : 0 < horizontal θ := by
  have hh := horizontal_pos_right (abs_nonneg θ) h
  rcases le_total 0 θ with hθ | hθ
  · rwa [abs_of_nonneg hθ] at hh
  · rwa [abs_of_nonpos hθ, horizontal_neg] at hh

theorem transverse_pos {θ : ℝ} (h : |θ| < π / 2) :
    0 < transverse profile θ := by
  have hp := cos_pos_of_mem_Ioo (abs_lt.mp h)
  rw [transverse_profile hp.ne']
  exact div_pos (horizontal_pos h) hp

theorem axial_nonneg {θ : ℝ} (h : 0 ≤ θ) (ht : θ ≤ π / 2) : 0 ≤ axial θ := by
  apply intervalIntegral.integral_nonneg h
  intro x hx
  exact mul_nonneg (radius_nonneg x) (cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos, hx.1]) (hx.2.trans ht))

theorem axial_pole_pos : 0 < axial (π / 2) := by
  apply intervalIntegral.integral_pos (by positivity : 0 < π / 2)
  · exact (radius_smooth.continuous.mul Real.continuous_cos).continuousOn
  · intro x hx
    exact mul_nonneg (radius_nonneg x) (cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [pi_pos,hx.1]) hx.2)
  · refine ⟨π / 3, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    have h : |π / 3| = π / 3 := abs_of_pos (by positivity)
    exact mul_pos (radius_off_belt (by rw [h]; linarith [pi_pos]) (by rw [h]; linarith [pi_pos]))
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)

theorem profile_pos {θ : ℝ} (h : |θ| ≤ π / 2) : 0 < profile θ := by
  have he : profile |θ| = profile θ := by
    rcases le_total 0 θ with hθ | hθ
    · rw [abs_of_nonneg hθ]
    · rw [abs_of_nonpos hθ, profile_even]
  rw [← he, profile]
  rcases h.eq_or_lt with heq | hlt
  · rw [heq, sin_pi_div_two, cos_pi_div_two, zero_mul, one_mul, add_zero]
    exact axial_pole_pos
  · have hs := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos])
    have hc := cos_pos_of_mem_Ioo (abs_lt.mp (by rwa [abs_abs] : |(|θ|)| < π / 2))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs (axial_nonneg (abs_nonneg θ) h))
      (mul_pos hc (horizontal_pos_right (abs_nonneg θ) hlt))

theorem belt_integrals {θ : ℝ} (h : |θ| ≤ π / 4) :
    axial θ = 0 ∧ horizontal θ = horizontal 0 := by
  have hv : ∀ α ∈ uIcc 0 θ, radius α = 0 := by
    intro α hα
    apply radius_belt
    have hbounds := abs_le.mp h
    exact abs_le.mpr ⟨le_trans (le_min (by linarith [pi_pos]) hbounds.1) hα.1,
      le_trans hα.2 (max_le (by linarith [pi_pos]) hbounds.2)⟩
  have hi (g : ℝ → ℝ) : (∫ α in (0:ℝ)..θ, radius α * g α) = 0 := by
    trans ∫ _ in (0:ℝ)..θ, (0:ℝ)
    · apply intervalIntegral.integral_congr
      intro α hα
      simp only [hv α hα, zero_mul]
    · simp
  refine ⟨hi cos, ?_⟩
  have hc : Continuous (fun x => radius x * sin x) := radius_smooth.continuous.mul continuous_sin
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 θ) (hc.intervalIntegrable θ (π / 2))
  rwa [hi sin, zero_add] at hh

theorem profile_belt {θ : ℝ} (h : |θ| ≤ π / 4) :
    profile θ = cos θ * horizontal 0 ∧
    transverse profile θ = horizontal 0 / cos θ := by
  have ht : |θ| < π / 2 := by linarith [pi_pos]
  obtain ⟨ha,hb⟩ := belt_integrals h
  rw [transverse_profile (cos_pos_of_mem_Ioo (abs_lt.mp ht)).ne', profile,ha,hb,
    mul_zero,zero_add]
  exact ⟨rfl,rfl⟩

end RadiiFlow.Loss
