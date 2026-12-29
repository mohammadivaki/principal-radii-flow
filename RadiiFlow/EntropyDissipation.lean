module

public import RadiiFlow.EntropyEvolution

/-! # The derivative in Lemma 2.1, including the logarithmic case -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology

namespace RadiiFlow.Entropy

variable {X : Type*} [MeasurableSpace X]

def coefficient (μ : Measure X) (φ : X → ℝ) (k : ℕ) (p : ℝ) (h : X → ℝ) : ℝ :=
  if p = 0 then
    ((k:ℝ) + 1) / mass μ φ * exp (-((k:ℝ) + 1) / mass μ φ * logMoment μ φ h)
  else ((k:ℝ) + 1) * moment μ φ p h ^ (-((k:ℝ) + 1) / p - 1)

/-- The first variation computed by the divergence theorem. The spherical calculation
for the normalized elementary symmetric polynomial is in EntropySphere. -/
def FirstVariation (μ : Measure X) (k : ℕ) (D : Set ℝ)
    (φ : X → ℝ) (p : ℝ) (h σ : ℝ → X → ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t ∈ interior D, HasDerivAt (fun s => mixed μ (h s) (σ s))
    (((k:ℝ) + 1) * ∫ x, rate φ p h σ c t x * σ t x ∂μ) t

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [Nonempty X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {φ : X → ℝ} {k : ℕ} {p t : ℝ} {h σ : ℝ → X → ℝ} {c : ℝ → ℝ}
    {D : Set ℝ}

theorem coefficient_pos {f : X → ℝ} (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous f) (hh₀ : ∀ x, 0 < f x) (k : ℕ) (p : ℝ) :
    0 < coefficient μ φ k p f := by
  have hm := mass_pos μ hφ hφ₀
  have hp := moment_pos μ hφ hφ₀ hh hh₀ p
  unfold coefficient
  split <;> positivity

theorem FlowOn.cont_functional (H : FlowOn D φ p h σ c) (k : ℕ) :
    ContinuousOn (fun s => functional μ φ k p (h s) (σ s)) D := by
  unfold functional
  by_cases hp : p = 0
  · simp only [hp, ite_true]
    exact (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.fun_mul H.cont_logMoment)).fun_mul H.cont_mixed
  · simp only [hp, ite_false]
    exact H.cont_mixed.fun_mul (H.cont_moment.rpow_const (fun s hs =>
      Or.inl (moment_pos μ H.contφ H.posφ (slice_cont H.conth hs) (H.posh s hs) p).ne'))

theorem FlowOn.diff_functional (H : FlowOn D φ p h σ c)
    (hv : FirstVariation μ k D φ p h σ c) (ht : t ∈ interior D) :
    HasDerivAt (fun s => functional μ φ k p (h s) (σ s))
      (coefficient μ φ k p (h t) * gap μ φ p (h t) (σ t)) t := by
  have hs := interior_subset ht
  have hm := mass_pos μ H.contφ H.posφ
  have hj := moment_pos μ H.contφ H.posφ (slice_cont H.conth hs) (H.posh t hs) p
  have dh := hv t ht
  rw [H.integral_rate hs] at dh
  unfold functional coefficient gap
  by_cases hp : p = 0
  · subst p
    simp only [ite_true, moment_zero]
    apply (((H.diff_logMoment (μ := μ) ht).const_mul
      (-((k:ℝ) + 1) / mass μ φ)).exp.fun_mul dh).congr_deriv
    field_simp [hm.ne']
    ring
  · simp only [hp, ite_false]
    apply (dh.fun_mul ((H.diff_moment (μ := μ) ht).rpow_const
      (p := -((k:ℝ)+1) / p) (Or.inl hj.ne'))).congr_deriv
    rw [Real.rpow_sub_one hj.ne']
    field_simp [hj.ne',hp]
    ring

theorem FlowOn.lemma_2_1 (H : FlowOn D φ p h σ c) (hd : Convex ℝ D)
    (hv : FirstVariation μ k D φ p h σ c) :
    MonotoneOn (fun s => functional μ φ k p (h s) (σ s)) D := by
  refine monotoneOn_of_deriv_nonneg hd (H.cont_functional k)
    (fun s hs => (H.diff_functional hv hs).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [(H.diff_functional hv hs).deriv]
  have hs' := interior_subset hs
  have hc := slice_cont H.conth hs'
  exact mul_nonneg (coefficient_pos H.contφ H.posφ hc (H.posh _ hs') k p).le
    (gap_nonneg H.contφ H.posφ hc (H.posh _ hs') (slice_cont H.contσ hs') p)

theorem FlowOn.deriv_eq_zero_iff (H : FlowOn D φ p h σ c)
    (hv : FirstVariation μ k D φ p h σ c) (ht : t ∈ interior D) :
    deriv (fun s => functional μ φ k p (h s) (σ s)) t = 0 ↔
      ∃ b : ℝ, ∀ x, φ x * h t x ^ (1 - p) * σ t x = b := by
  have hu := interior_subset ht
  have hc := slice_cont H.conth hu
  rw [(H.diff_functional hv ht).deriv, mul_eq_zero,
    or_iff_right (coefficient_pos (μ := μ) H.contφ H.posφ hc (H.posh _ hu) k p).ne',
    gap_eq_zero_iff H.contφ H.posφ hc (H.posh _ hu) (slice_cont H.contσ hu) p]

end RadiiFlow.Entropy
