module

public import RadiiFlow.EntropyDissipation

/-! # The estimates of Lemma 2.2 -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology

namespace RadiiFlow.Entropy

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {φ h σ : X → ℝ} {M p : ℝ} {k : ℕ}

theorem holder_one (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hp : 1 < p) :
    (∫ x, h x ∂μ) ≤ (∫ x, h x ^ p ∂μ) ^ (1 / p) * μ.real univ ^ (1 - 1 / p) := by
  let q := Real.conjExponent p
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have he : 1 / q = 1 - 1 / p := by
    rw [one_div, one_div, eq_sub_iff_add_eq, add_comm]
    exact (Real.holderConjugate_iff.mp hc).2
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := h) (g := fun _ => 1) hc
    (ae_of_all _ (fun x => (hh₀ x).le)) (ae_of_all _ (fun _ => zero_le_one))
    (hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (continuous_const.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, he] using hm

/-- Hölder on the sphere with conjugate exponents p/2 and p/(p-2).
At p=2 the comparison is an equality. -/
theorem holder_two (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hp : 2 ≤ p) :
    (∫ x, h x ^ 2 ∂μ) ≤ (∫ x, h x ^ p ∂μ) ^ (2 / p) * μ.real univ ^ (1 - 2 / p) := by
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simp
  have hb : 1 < p / 2 := by linarith
  have he : 1 / (p / 2) = 2 / p := by ring
  have hw (x : X) : (h x ^ 2) ^ (p / 2) = h x ^ p := by
    rw [← Real.rpow_natCast_mul (hh₀ x).le, show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
  simpa only [hw,he] using holder_one (μ := μ) (h := fun x => h x ^ 2) (hh.pow 2)
    (fun x => pow_pos (hh₀ x) _) hb

theorem weighted_integral_le (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hM : ∀ x, φ x ≤ M) :
    (∫ x, h x ^ p ∂μ) ≤ M * moment μ φ p h := by
  let J : X → ℝ := fun x => h x ^ p / φ x
  have hj : Integrable J μ := int_of_cont (weight_cont hφ hφ₀ hh hh₀ p)
  unfold moment
  rw [← integral_const_mul]
  refine integral_mono (int_of_cont (hh.rpow_const (fun x => Or.inl (hh₀ x).ne')))
    (hj.const_mul _) ?_
  intro x
  change h x ^ p ≤ M * (h x ^ p / φ x)
  rw [← mul_div_assoc, le_div_iff₀ (hφ₀ x), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM x) (Real.rpow_pos_of_pos (hh₀ x) p).le

omit [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem functional_two (μ : Measure X) (k : ℕ) (h σ : X → ℝ) :
    functional μ (fun _ => 1) k 2 h σ =
      mixed μ h σ * (∫ x, h x ^ 2 ∂μ) ^ (-((k:ℝ) + 1) / 2) := by
  simp [functional, moment]

omit [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem functional_unit (μ : Measure X) (k : ℕ) :
    functional μ (fun _ => 1) k 2 (fun _ => 1) (fun _ => 1) =
      μ.real univ * μ.real univ ^ (-((k:ℝ) + 1) / 2) := by
  simp [functional_two, mixed, integral_const]

variable [Nonempty X] [μ.IsOpenPosMeasure]

omit [OpensMeasurableSpace X] [CompactSpace X] in
theorem omega_pos (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    0 < μ.real univ := by
  simp

theorem second_pos (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) :
    0 < ∫ x, h x ^ 2 ∂μ := by
  simpa [moment, Real.rpow_two] using
    moment_pos μ (φ := fun _ => 1) continuous_const (fun _ => zero_lt_one) hh hh₀ 2

/-- The round comparison on p. 6 from the quermassintegral inequality in footnote 4. -/
theorem round_of_mean (hh : Continuous h) (hh₀ : ∀ x, 0 < h x)
    (hq : μ.real univ ^ k * mixed μ h σ ≤ (∫ x, h x ∂μ) ^ (k+1)) :
    functional μ (fun _ => 1) k 2 h σ ≤
      functional μ (fun _ => 1) k 2 (fun _ => 1) (fun _ => 1) := by
  let w := μ.real univ
  let U := ∫ x, h x ^ 2 ∂μ
  let d : ℝ := (k:ℝ) + 1
  have hw : 0 < w := omega_pos μ
  have hu : 0 < U := second_pos hh hh₀
  have hi : (∫ x, h x ∂μ) ≤ U ^ ((1:ℝ)/2) * w ^ ((1:ℝ)/2) := by
    simpa only [Real.rpow_two, show 1 - (1:ℝ)/2 = 1/2 by ring] using
      holder_one (μ := μ) hh hh₀ (by norm_num : (1:ℝ) < 2)
  have he : w ^ k * mixed μ h σ ≤ U ^ (d/2) * w ^ (d/2) := by
    apply hq.trans
    have him : 0 ≤ ∫ x, h x ∂μ := integral_nonneg (fun x => (hh₀ x).le)
    refine (pow_le_pow_left₀ him hi (k+1)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hu.le, ← Real.rpow_mul_natCast hw.le,
      show 1 / 2 * ((k + 1 : ℕ) : ℝ) = d / 2 by simp [d]; ring]
  rw [functional_two,functional_unit]
  change mixed μ h σ * U ^ (-d/2) ≤ w * w ^ (-d/2)
  have hb : 0 < U ^ (-d / 2) := Real.rpow_pos_of_pos hu _
  apply le_of_mul_le_mul_left _ (pow_pos hw k)
  rw [← mul_assoc, ← mul_assoc, ← pow_succ]
  refine (mul_le_mul_of_nonneg_right he hb.le).trans_eq ?_
  rw [mul_right_comm, ← Real.rpow_add hu, show d/2 + -d/2 = 0 by ring,
    Real.rpow_zero, one_mul, ← Real.rpow_natCast, ← Real.rpow_add hw]
  congr 1
  simp [d]
  ring

/-- Uniform upper bound in terms of max φ and the fixed moment. -/
def etaUpper (μ : Measure X) (φ : X → ℝ) (k : ℕ) (p M : ℝ) : ℝ :=
  functional μ (fun _ => 1) k 2 (fun _ => 1) (fun _ => 1) *
    ((M * mass μ φ) ^ (2 / p) * μ.real univ ^ (1 - 2 / p)) ^ (((k:ℝ) + 1) / 2) / mass μ φ

theorem eta_le (hp : 2 ≤ p) (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hM : ∀ x, φ x ≤ M)
    (hm : moment μ φ p h = mass μ φ)
    (ha : functional μ (fun _ => 1) k 2 h σ ≤
      functional μ (fun _ => 1) k 2 (fun _ => 1) (fun _ => 1)) :
    eta μ φ h σ ≤ etaUpper μ φ k p M := by
  have hw := omega_pos μ
  have hu : 0 < ∫ x, h x ^ 2 ∂μ := second_pos hh hh₀
  have hj : 0 ≤ ∫ x, h x ^ p ∂μ :=
    integral_nonneg (fun x => (Real.rpow_pos_of_pos (hh₀ x) _).le)
  have hm' := weighted_integral_le (μ := μ) (p := p) hφ hφ₀ hh hh₀ hM
  rw [hm] at hm'
  have hb := (holder_two (μ := μ) hh hh₀ hp).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hj hm'
      (div_nonneg (by norm_num) (by linarith))) (Real.rpow_pos_of_pos hw _).le)
  unfold eta etaUpper
  refine div_le_div_of_nonneg_right ?_ (mass_pos μ hφ hφ₀).le
  have hm₀ : 0 < functional μ (fun _ => 1) k 2 (fun _ => 1) (fun _ => 1) := by
    rw [functional_unit]
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hu.le hb (by positivity)) hm₀.le)
  rw [functional_two, neg_div,Real.rpow_neg hu.le, ← div_eq_mul_inv] at ha
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hu _)).mp ha

end RadiiFlow.Entropy
