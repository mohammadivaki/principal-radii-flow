module

public import RadiiFlow.Basic
public import RadiiFlow.EntropyEvolution

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

namespace Entropy

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [Nonempty X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {D : Set ℝ} {φ : X → ℝ} {p t : ℝ} {H S : ℝ → X → ℝ}

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [Nonempty X] in
theorem mixed_scale (μ : Measure X) (h s : X → ℝ) (a : ℝ) (k : ℕ) :
    mixed μ (fun x => a * h x) (fun x => a ^ k * s x) =
      (a * a ^ k) * mixed μ h s := by
  unfold mixed
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- The factor in (1.2) normalizes the p-moment. This equality is also valid at p=0. -/
theorem scale_identity {h : X → ℝ} (cp : Continuous φ) (hp : ∀ x, 0 < φ x)
    (ch : Continuous h) (hh : ∀ x, 0 < h x) (p : ℝ) :
    scale μ φ p h ^ p * moment μ φ p h = mass μ φ := by
  by_cases h0 : p = 0
  · rw [h0, Real.rpow_zero, one_mul, moment_zero]
  rw [← moment_mul hh p (scale_pos μ cp hp ch hh p)]
  exact normalized_moment cp hp ch hh h0

theorem FlowOn.scale_deriv (F : FlowOn D φ p H S (fun _ => 0))
    (ht : t ∈ interior D) :
    HasDerivAt (fun r => scale μ φ p (H r))
      (-scale μ φ p (H t) * (mixed μ (H t) (S t) / moment μ φ p (H t))) t := by
  have hi := mass_pos μ F.contφ F.posφ
  have hm := moment_pos μ F.contφ F.posφ (slice_cont F.conth (interior_subset ht))
    (F.posh _ (interior_subset ht)) p
  by_cases h0 : p = 0
  · subst p
    have H' := (((F.diff_logMoment (μ := μ) ht).neg.div_const (mass μ φ)).exp)
    simp only [scale, ite_true, moment_zero]
    apply H'.congr_deriv
    simp only [Pi.neg_apply]
    ring
  · have hc := (hasDerivAt_const t (mass μ φ)).div (F.diff_moment (μ := μ) ht) hm.ne'
    have hq := div_pos hi hm
    simp only [scale, h0, ite_false]
    apply (hc.rpow_const (p := p⁻¹) (Or.inl hq.ne')).congr_deriv
    simp only [Pi.div_apply]
    rw [Real.rpow_sub_one hq.ne']
    field_simp
    ring


/-- In unnormalized time, dτ/dt is the displayed positive factor. -/
def timeRate (k : ℕ) (p a : ℝ) := a ^ (-(1 + (k:ℝ) - p))

theorem timeRate_mul {a M I : ℝ} (ha : 0 < a) (hm : 0 < M) (hi : a ^ p * M = I)
    (k : ℕ) (b : ℝ) :
    timeRate k p a * (a * a ^ k * b / I) = b / M := by
  rw [← hi, timeRate, show -(1+(k:ℝ)-p) = p - (1+k) by ring, Real.rpow_sub ha,
    Real.rpow_add ha, Real.rpow_one, Real.rpow_natCast]
  have hp := Real.rpow_pos_of_pos ha p
  field_simp

theorem timeRate_speed {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (k : ℕ) (p φ s : ℝ) :
    timeRate k p a * RadiiFlow.speed p φ (a * h) (a ^ k * s) =
      a * RadiiFlow.speed p φ h s := by
  rw [speed_eq _ _ _ (mul_pos ha hh), rate_scale ha hh, speed_eq _ _ _ hh,
    timeRate, Real.rpow_neg ha.le]
  have hq := Real.rpow_pos_of_pos ha (1 + k - p)
  field_simp

end Entropy

end RadiiFlow
