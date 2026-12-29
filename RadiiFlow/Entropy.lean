module

public import Mathlib

/-! # The normalization (1.2) and the equality case of the Hölder estimate on p. 6 -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology

namespace RadiiFlow.Entropy

variable {X : Type*} [MeasurableSpace X]

def mass (μ : Measure X) (φ : X → ℝ) : ℝ := ∫ x, 1 / φ x ∂μ

def moment (μ : Measure X) (φ : X → ℝ) (p : ℝ) (h : X → ℝ) : ℝ :=
  ∫ x, h x ^ p / φ x ∂μ

def logMoment (μ : Measure X) (φ h : X → ℝ) : ℝ := ∫ x, log (h x) / φ x ∂μ

def mixed (μ : Measure X) (h σ : X → ℝ) : ℝ := ∫ x, h x * σ x ∂μ

def energy (μ : Measure X) (φ : X → ℝ) (p : ℝ) (h σ : X → ℝ) : ℝ :=
  ∫ x, φ x * h x ^ (2 - p) * σ x ^ 2 ∂μ

def gap (μ : Measure X) (φ : X → ℝ) (p : ℝ) (h σ : X → ℝ) : ℝ :=
  energy μ φ p h σ * moment μ φ p h - mixed μ h σ ^ 2

def eta (μ : Measure X) (φ h σ : X → ℝ) : ℝ := mixed μ h σ / mass μ φ

def speed (φ : X → ℝ) (p : ℝ) (h σ : X → ℝ) (x : X) : ℝ :=
  φ x * h x ^ (2 - p) * σ x

def velocity (μ : Measure X) (φ : X → ℝ) (p : ℝ) (h σ : X → ℝ) (x : X) : ℝ :=
  speed φ p h σ x - h x * eta μ φ h σ

/-- Dilation of the hypersurface in (1.2). -/
def scale (μ : Measure X) (φ : X → ℝ) (p : ℝ) (h : X → ℝ) : ℝ :=
  if p = 0 then exp (-logMoment μ φ h / mass μ φ)
  else (mass μ φ / moment μ φ p h) ^ p⁻¹

/-- The two expressions for the functional on p. 6. -/
def functional (μ : Measure X) (φ : X → ℝ) (k : ℕ) (p : ℝ) (h σ : X → ℝ) : ℝ :=
  if p = 0 then exp (-((k:ℝ) + 1) / mass μ φ * logMoment μ φ h) * mixed μ h σ
  else mixed μ h σ * moment μ φ p h ^ (-((k:ℝ) + 1) / p)

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {φ h σ : X → ℝ} {p : ℝ}

theorem int_of_cont {f : X → ℝ} (hc : Continuous f) : Integrable f μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem weight_cont (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hh : Continuous h)
    (hh₀ : ∀ x, 0 < h x) (p : ℝ) : Continuous (fun x => h x ^ p / φ x) :=
  (hh.rpow_const (fun x => Or.inl (hh₀ x).ne')).div hφ (fun x => (hφ₀ x).ne')

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem energy_cont (hφ : Continuous φ) (hh : Continuous h)
    (hh₀ : ∀ x, 0 < h x) (hσ : Continuous σ) (p : ℝ) :
    Continuous (fun x => φ x * h x ^ (2 - p) * σ x ^ 2) :=
  (hφ.mul (hh.rpow_const fun x => Or.inl (hh₀ x).ne')).mul (hσ.pow 2)

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem logWeight_cont (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hh : Continuous h)
    (hh₀ : ∀ x, 0 < h x) : Continuous (fun x => log (h x) / φ x) :=
  (hh.log (fun x => (hh₀ x).ne')).div hφ (fun x => (hφ₀ x).ne')

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem moment_zero (μ : Measure X) (φ h : X → ℝ) : moment μ φ 0 h = mass μ φ := by
  simp [moment, mass]

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
theorem moment_mul (hh₀ : ∀ x, 0 < h x) (p : ℝ) {a : ℝ} (ha : 0 < a) :
    moment μ φ p (fun x => a * h x) = a ^ p * moment μ φ p h := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.mul_rpow ha.le (hh₀ x).le, mul_div_assoc]

theorem logMoment_mul (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hh : Continuous h)
    (hh₀ : ∀ x, 0 < h x) {a : ℝ} (ha : 0 < a) :
    logMoment μ φ (fun x => a * h x) = log a * mass μ φ + logMoment μ φ h := by
  have ip : Integrable (fun x => 1 / φ x) μ :=
    int_of_cont (continuous_const.div hφ fun x => (hφ₀ x).ne')
  unfold logMoment mass
  rw [← integral_const_mul, ← integral_add (ip.const_mul _)
    (int_of_cont (logWeight_cont hφ hφ₀ hh hh₀))]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.log_mul ha.ne' (hh₀ x).ne']
  ring

/-- Completion of the square in the Hölder inequality of Lemma 2.1. -/
theorem square_integral (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hσ : Continuous σ) (p c : ℝ) :
    (∫ x, (h x ^ p / φ x) * (φ x * h x ^ (1 - p) * σ x - c) ^ 2 ∂μ) =
      energy μ φ p h σ - 2 * c * mixed μ h σ + c ^ 2 * moment μ φ p h := by
  have i₁ : Integrable _ μ := int_of_cont (energy_cont hφ hh hh₀ hσ p)
  have i₂ : Integrable (fun x => 2 * c * (h x * σ x)) μ := (int_of_cont (hh.mul hσ)).const_mul (2 * c)
  have i₃ : Integrable _ μ := (int_of_cont (weight_cont hφ hφ₀ hh hh₀ p)).const_mul (c ^ 2)
  unfold energy mixed moment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i₁ i₂,
    ← integral_add (i₁.sub' i₂) i₃]
  apply integral_congr_ae
  filter_upwards with x
  have he : h x ^ p * h x ^ (1 - p) = h x := by
    rw [← Real.rpow_add (hh₀ x), show p + (1 - p) = 1 by ring, Real.rpow_one]
  have he' : h x ^ (2 - p) = h x * h x ^ (1 - p) := by
    rw [show (2 : ℝ) - p = 1 + (1 - p) by ring, Real.rpow_add (hh₀ x), Real.rpow_one]
  rw [he']
  field_simp [(hφ₀ x).ne']
  linear_combination (φ x * (φ x * h x ^ (1 - p) * σ x ^ 2 - 2 * c * σ x)) * he

variable [Nonempty X] [μ.IsOpenPosMeasure]

theorem moment_pos (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hh : Continuous h)
    (hh₀ : ∀ x, 0 < h x) (p : ℝ) : 0 < moment μ φ p h := by
  have hc := weight_cont hφ hφ₀ hh hh₀ p
  have hp (x : X) : 0 < h x ^ p / φ x :=
    div_pos (Real.rpow_pos_of_pos (hh₀ x) _) (hφ₀ x)
  obtain ⟨x⟩ := ‹Nonempty X›
  exact integral_pos_of_integrable_nonneg_ne_zero hc (int_of_cont hc) (fun y => (hp y).le)
    (hp x).ne'

theorem mass_pos (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) : 0 < mass μ φ := by
  rw [← moment_zero μ φ φ]
  exact moment_pos μ hφ hφ₀ hφ hφ₀ _

theorem mixed_pos (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hσ : Continuous σ)
    (hσ₀ : ∀ x, 0 < σ x) : 0 < mixed μ h σ := by
  have hp (x : X) := mul_pos (hh₀ x) (hσ₀ x)
  obtain ⟨x⟩ := ‹Nonempty X›
  exact integral_pos_of_integrable_nonneg_ne_zero (hh.mul hσ) (int_of_cont (hh.mul hσ))
    (fun y => (hp y).le) (hp x).ne'

theorem scale_pos (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hh : Continuous h)
    (hh₀ : ∀ x, 0 < h x) (p : ℝ) : 0 < scale μ φ p h := by
  unfold scale
  split
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos (div_pos (mass_pos μ hφ hφ₀)
      (moment_pos μ hφ hφ₀ hh hh₀ _)) _

theorem normalized_moment (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hp : p ≠ 0) :
    moment μ φ p (fun x => scale μ φ p h * h x) = mass μ φ := by
  have hm := moment_pos μ hφ hφ₀ hh hh₀ p
  have hv := mass_pos μ hφ hφ₀
  rw [moment_mul hh₀ p (scale_pos μ hφ hφ₀ hh hh₀ p), scale, ite_eq_right hp,
    Real.rpow_inv_rpow (div_pos hv hm).le hp, div_mul_cancel₀ _ hm.ne']

theorem normalized_logMoment (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) :
    logMoment μ φ (fun x => scale μ φ 0 h * h x) = 0 := by
  have hv := mass_pos μ hφ hφ₀
  rw [logMoment_mul hφ hφ₀ hh hh₀ (scale_pos μ hφ hφ₀ hh hh₀ 0), scale, ite_eq_left rfl,
    Real.log_exp, div_mul_cancel₀ _ hv.ne', neg_add_cancel]

theorem gap_identity (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hσ : Continuous σ) (p : ℝ) :
    gap μ φ p h σ = moment μ φ p h *
      ∫ x, (h x ^ p / φ x) *
        (φ x * h x ^ (1 - p) * σ x - mixed μ h σ / moment μ φ p h) ^ 2 ∂μ := by
  rw [square_integral hφ hφ₀ hh hh₀ hσ, gap]
  field_simp [(moment_pos μ hφ hφ₀ hh hh₀ p).ne']
  ring

theorem gap_nonneg (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hσ : Continuous σ) (p : ℝ) :
    0 ≤ gap μ φ p h σ := by
  rw [gap_identity hφ hφ₀ hh hh₀ hσ]
  exact mul_nonneg (moment_pos μ hφ hφ₀ hh hh₀ p).le
    (integral_nonneg (fun x => mul_nonneg
      (div_pos (Real.rpow_pos_of_pos (hh₀ x) _) (hφ₀ x)).le (sq_nonneg _)))

theorem gap_eq_zero_iff (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hσ : Continuous σ) (p : ℝ) :
    gap μ φ p h σ = 0 ↔ ∃ c : ℝ, ∀ x, φ x * h x ^ (1 - p) * σ x = c := by
  have hm := moment_pos μ hφ hφ₀ hh hh₀ p
  let c := mixed μ h σ / moment μ φ p h
  have hp (x : X) := div_pos (Real.rpow_pos_of_pos (hh₀ x) p) (hφ₀ x)
  constructor
  · intro hg
    rw [gap_identity hφ hφ₀ hh hh₀ hσ] at hg
    have hc : Continuous (fun x => (h x ^ p / φ x) *
        (φ x * h x ^ (1 - p) * σ x - c) ^ 2) :=
      (weight_cont hφ hφ₀ hh hh₀ p).mul
        ((((hφ.mul (hh.rpow_const (fun x => Or.inl (hh₀ x).ne'))).mul hσ).sub
          continuous_const).pow 2)
    refine ⟨c,fun x => ?_⟩
    by_contra hne
    have hi := integral_pos_of_integrable_nonneg_ne_zero (μ := μ) hc (int_of_cont hc)
      (fun y => mul_nonneg (hp y).le (sq_nonneg _))
      (mul_pos (hp x) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).ne'
    exact (mul_pos hm hi).ne' hg
  · rintro ⟨b,hb⟩
    have he : mixed μ h σ = b * moment μ φ p h := by
      unfold mixed moment
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← hb x]
      have hxp : h x ^ (1 - p) * h x ^ p = h x := by
        rw [← Real.rpow_add (hh₀ x), sub_add_cancel, Real.rpow_one]
      field_simp [(hφ₀ x).ne']
      linear_combination -σ x * hxp
    rw [gap_identity hφ hφ₀ hh hh₀ hσ, he, mul_div_cancel_right₀ _ hm.ne']
    simp [hb]

end RadiiFlow.Entropy
