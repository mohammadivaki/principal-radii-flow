module

public import RadiiFlow.EntropyBounds

/-! # Equality in Young's inequality for two positive solutions of (1.5) -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology

namespace RadiiFlow.Entropy

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {φ h g σ : X → ℝ} {a b p c : ℝ}

theorem density_of_rate (hp : 0 < a) {z s : ℝ} (hz : 0 < z)
    (he : z * a ^ (1 - p) * s = c) : s = c * a ^ (p - 1) / z := by
  have ha : a ^ (1 - p) * a ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hp, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
  rw [← he]
  field_simp [hz.ne']
  linear_combination -s * ha

omit [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] [IsFiniteMeasure μ] in
theorem mixed_of_rate (hφ : ∀ x, 0 < φ x) (hh : ∀ x, 0 < h x)
    (he : ∀ x, φ x * h x ^ (1 - p) * σ x = c) :
    mixed μ h σ = c * moment μ φ p h := by
  unfold mixed moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [density_of_rate (hh x) (hφ x) (he x), Real.rpow_sub_one (hh x).ne']
  field_simp [(hh x).ne', (hφ x).ne']

/-- The nonnegative integrand in Young's inequality vanishes exactly on the diagonal. -/
theorem young_gap (ha : 0 < a) (hb : 0 < b) (hp : 1 < p) :
    0 ≤ (1 / p) * b ^ p + (1 - 1 / p) * a ^ p - b * a ^ (p - 1) ∧
      ((1 / p) * b ^ p + (1 - 1 / p) * a ^ p - b * a ^ (p - 1) = 0 ↔ a = b) := by
  have hc := Real.HolderConjugate.conjExponent hp
  have hy := Real.young_inequality_of_nonneg hb.le (Real.rpow_pos_of_pos ha (p-1)).le hc
  have he := Real.young_inequality_eq_iff_of_nonneg hb.le (Real.rpow_pos_of_pos ha (p-1)).le hc
  rw [← Real.rpow_mul ha.le, hc.sub_one_mul_conj] at hy he
  have hq : (Real.conjExponent p)⁻¹ = 1 - 1 / p := by
    rw [one_div,eq_sub_iff_add_eq,add_comm]
    exact hc.inv_add_inv_eq_one
  have hd : (1 / p) * b ^ p + (1 - 1 / p) * a ^ p =
      b ^ p / p + a ^ p / Real.conjExponent p := by
    rw [← hq,one_div,div_eq_inv_mul,div_eq_inv_mul]
  rw [hd,sub_nonneg,sub_eq_zero,eq_comm,he,Real.rpow_left_inj hb.le ha.le
    (by linarith : p ≠ 0),eq_comm]
  exact ⟨hy, Iff.rfl⟩

theorem young_comparison (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hg : Continuous g) (hg₀ : ∀ x, 0 < g x)
    (hσ : Continuous σ) (hp : 1 < p) (hc : 0 < c)
    (he : ∀ x, φ x * h x ^ (1 - p) * σ x = c)
    (hm : moment μ φ p h = moment μ φ p g) :
    mixed μ g σ ≤ mixed μ h σ ∧
      (μ.IsOpenPosMeasure → mixed μ h σ ≤ mixed μ g σ → h = g) := by
  let f : X → ℝ := fun x => (c * (1/p)) * (g x ^ p / φ x) +
    (c * (1 - 1/p)) * (h x ^ p / φ x) - g x * σ x
  have cf : Continuous f :=
    ((continuous_const.mul (weight_cont hφ hφ₀ hg hg₀ p)).add
      (continuous_const.mul (weight_cont hφ hφ₀ hh hh₀ p))).sub (hg.mul hσ)
  have heq (x : X) : f x = c / φ x *
      ((1/p) * g x ^ p + (1 - 1/p) * h x ^ p - g x * h x ^ (p - 1)) := by
    unfold f
    rw [density_of_rate (hh₀ x) (hφ₀ x) (he x)]
    ring
  have hf (x : X) : 0 ≤ f x := by
    rw [heq]
    exact mul_nonneg (div_pos hc (hφ₀ x)).le (young_gap (hh₀ x) (hg₀ x) hp).1
  have hi : ∫ x, f x ∂μ = mixed μ h σ - mixed μ g σ := by
    have i₁ := (int_of_cont (μ := μ) (weight_cont hφ hφ₀ hg hg₀ p)).const_mul (c * (1/p))
    have i₂ := (int_of_cont (μ := μ) (weight_cont hφ hφ₀ hh hh₀ p)).const_mul (c * (1 - 1/p))
    have i₃ : Integrable (fun x => g x * σ x) μ := int_of_cont (hg.mul hσ)
    rw [mixed_of_rate hφ₀ hh₀ he]
    unfold f
    rw [integral_sub _ i₃, integral_add i₁ i₂, integral_const_mul, integral_const_mul]
    change c * (1/p) * moment μ φ p g + c * (1 - 1/p) * moment μ φ p h -
      mixed μ g σ = _
    rw [hm]
    ring
    exact i₁.add i₂
  have hi₀ := integral_nonneg (f := f) (μ := μ) hf
  rw [hi] at hi₀
  refine ⟨sub_nonneg.mp hi₀,?_⟩
  intro hμ hle
  have hz : (∫ x, f x ∂μ) = 0 := hi.trans (sub_eq_zero.mpr (hle.antisymm (sub_nonneg.mp hi₀)))
  have he' : f = 0 := (cf.ae_eq_iff_eq μ continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hf (int_of_cont cf)).mp hz)
  funext x
  have hfx : f x = 0 := congrFun he' x
  rw [heq] at hfx
  exact (young_gap (hh₀ x) (hg₀ x) hp).2.mp
    ((mul_eq_zero.mp hfx).resolve_left (div_pos hc (hφ₀ x)).ne')

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem density_cont_of_rate (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (hh₀ : ∀ x, 0 < h x)
    (he : ∀ x, φ x * h x ^ (1 - p) * σ x = c) : Continuous σ := by
  rw [show σ = fun x => c * h x ^ (p - 1) / φ x from
    funext fun x => density_of_rate (hh₀ x) (hφ₀ x) (he x)]
  exact (continuous_const.mul
    (hh.rpow_const (fun x => Or.inl (hh₀ x).ne'))).div hφ (fun x => (hφ₀ x).ne')

variable [Nonempty X] [μ.IsOpenPosMeasure]

/-- At a solution with constant datum, the two factors in the covariance
have the same sign. The reverse bound forces the support to be constant. -/
theorem constant_of_mean_le (hh : Continuous h) (hh₀ : ∀ x, 0 < h x) (hp : 1 < p)
    (hc : 0 < c) (he : ∀ x, 1 * h x ^ (1 - p) * σ x = c)
    (hcov : μ.real univ * mixed μ h σ ≤ (∫ x, h x ∂μ) * (∫ x, σ x ∂μ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, h x = a := by
  let w := μ.real univ
  have hw : 0 < w := omega_pos μ
  let m := (∫ x, h x ∂μ) / w
  have hm : 0 < m := by
    refine div_pos ?_ hw
    simpa [mixed] using mixed_pos μ hh hh₀ continuous_const (fun _ => one_pos)
  let d := c * m ^ (p - 1)
  have heq (x : X) : σ x = c * h x ^ (p - 1) := by
    simpa using density_of_rate (hh₀ x) one_pos (he x)
  let f : X → ℝ := fun x => (h x * σ x - m * σ x) - d * (h x - m)
  have hf (x : X) : h x ≠ m → 0 < f x := by
    intro hx
    have hg : f x = (h x - m) * (c * h x ^ (p - 1) - d) := by
      unfold f
      rw [heq]
      ring
    rw [hg]
    rcases lt_or_gt_of_ne hx with hl | hl
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl)
        (sub_neg.mpr (mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow (hh₀ x).le hl (sub_pos.mpr hp)) hc))
    · exact mul_pos (sub_pos.mpr hl)
        (sub_pos.mpr (mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow hm.le hl (sub_pos.mpr hp)) hc))
  have hf₀ (x : X) : 0 ≤ f x := by
    by_cases hx : h x = m
    · simp [f,hx]
    · exact (hf x hx).le
  have hs := density_cont_of_rate continuous_const (fun _ => one_pos) hh hh₀ he
  have ci : Continuous (fun x => h x * σ x - m * σ x) :=
    (hh.mul hs).sub (continuous_const.mul hs)
  have cj : Continuous (fun x => h x - m) := hh.sub continuous_const
  have cf : Continuous f := ci.sub (continuous_const.mul cj)
  have hint : (∫ x, f x ∂μ) ≤ 0 := by
    unfold f
    have chi : Integrable (fun x => h x * σ x) μ := int_of_cont (hh.mul hs)
    rw [integral_sub (int_of_cont ci) ((int_of_cont cj).const_mul d),
      integral_sub chi ((int_of_cont hs).const_mul m),
      integral_const_mul, integral_const_mul, integral_sub (int_of_cont hh) (integrable_const m),
      integral_const, smul_eq_mul]
    have hm' : μ.real univ * m = ∫ x, h x ∂μ := mul_div_cancel₀ _ hw.ne'
    rw [hm', sub_self, mul_zero, sub_zero, sub_nonpos]
    unfold m
    rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm]
    exact hcov
  have hz : (∫ x, f x ∂μ) = 0 := hint.antisymm (integral_nonneg (f := f) hf₀)
  have he' : f = 0 := (cf.ae_eq_iff_eq μ continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hf₀ (int_of_cont cf)).mp hz)
  exact ⟨m, hm, fun x => by_contra fun hx => (hf x hx).ne' (congrFun he' x)⟩

end RadiiFlow.Entropy
