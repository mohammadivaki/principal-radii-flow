module

public import RadiiFlow.Entropy

/-! # The variations of the three integrals on pp. 2 and 6 -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology

namespace RadiiFlow.Entropy

variable {X : Type*} [TopologicalSpace X] {D : Set ℝ} {t : ℝ} {F G : ℝ → X → ℝ}

theorem slice_cont (hf : ContinuousOn (Function.uncurry F) (D ×ˢ univ)) (ht : t ∈ D) :
    Continuous (F t) :=
  hf.comp_continuous (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

/-- Both flows enter the variation formulas. In (1.3), c = 0. In (1.4), c = η. -/
structure FlowOn (D : Set ℝ) (φ : X → ℝ) (p : ℝ) (h σ : ℝ → X → ℝ) (c : ℝ → ℝ) : Prop where
  contφ : Continuous φ
  posφ : ∀ x, 0 < φ x
  conth : ContinuousOn (Function.uncurry h) (D ×ˢ univ)
  posh : ∀ t ∈ D, ∀ x, 0 < h t x
  contσ : ContinuousOn (Function.uncurry σ) (D ×ˢ univ)
  contc : ContinuousOn c D
  equation : ∀ t ∈ interior D, ∀ x, HasDerivAt (fun s => h s x)
    (speed φ p (h t) (σ t) x - h t x * c t) t

variable {φ : X → ℝ} {k : ℕ} {p : ℝ} {h σ : ℝ → X → ℝ} {c : ℝ → ℝ}

def rate (φ : X → ℝ) (p : ℝ) (h σ : ℝ → X → ℝ) (c : ℝ → ℝ) (t : ℝ) (x : X) : ℝ :=
  speed φ p (h t) (σ t) x - h t x * c t

theorem FlowOn.cont_rate (H : FlowOn D φ p h σ c) :
    ContinuousOn (Function.uncurry (rate φ p h σ c)) (D ×ˢ univ) := by
  have hv : ContinuousOn (fun z : ℝ × X => c z.1) (D ×ˢ univ) :=
    H.contc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  exact (((H.contφ.comp continuous_snd).continuousOn.fun_mul
    (H.conth.rpow_const (fun _ hz => Or.inl (H.posh _ hz.1 _).ne'))).fun_mul
      H.contσ).sub (H.conth.fun_mul hv)

variable [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

theorem cont_int (hf : ContinuousOn (Function.uncurry F) (D ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, F t x ∂μ) D :=
  continuousOn_integral_of_compact_support isCompact_univ hf
    (fun _ x _ hx => (hx (mem_univ x)).elim)

/-- Compactness bounds the time derivative on a small closed time interval. -/
theorem diff_int (hf : ContinuousOn (Function.uncurry F) (D ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry G) (interior D ×ˢ univ))
    (hd : ∀ s ∈ interior D, ∀ x, HasDerivAt (fun u => F u x) (G s x) s)
    (ht : t ∈ interior D) : HasDerivAt (fun u => ∫ x, F u x ∂μ) (∫ x, G t x ∂μ) t := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds ht)
  have hc := (isCompact_closedBall t r).prod (isCompact_univ (X := X))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (hg.mono (fun _ hz => ⟨hsub hz.1,hz.2⟩))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => B) (μ := μ) (Metric.closedBall_mem_nhds t hr)
    _ (int_of_cont (slice_cont hf (interior_subset ht)))
    (slice_cont hg ht).aestronglyMeasurable _ (integrable_const B) _).2
  · filter_upwards [mem_interior_iff_mem_nhds.mp ht] with u hu
    exact (slice_cont hf hu).aestronglyMeasurable
  · filter_upwards with x
    exact fun s hs => hB (s,x) ⟨hs,mem_univ _⟩
  · filter_upwards with x
    exact fun s hs => hd s (hsub hs) x

theorem FlowOn.cont_mixed (H : FlowOn D φ p h σ c) :
    ContinuousOn (fun t => mixed μ (h t) (σ t)) D :=
  cont_int (F := fun t x => h t x * σ t x) (H.conth.fun_mul H.contσ)

theorem FlowOn.cont_moment (H : FlowOn D φ p h σ c) :
    ContinuousOn (fun t => moment μ φ p (h t)) D :=
  cont_int (F := fun t x => h t x ^ p / φ x)
    ((H.conth.rpow_const (fun _ hz => Or.inl (H.posh _ hz.1 _).ne')).div
      (H.contφ.comp continuous_snd).continuousOn (fun _ _ => (H.posφ _).ne'))

theorem FlowOn.cont_logMoment (H : FlowOn D φ p h σ c) :
    ContinuousOn (fun t => logMoment μ φ (h t)) D :=
  cont_int (F := fun t x => Real.log (h t x) / φ x)
    ((H.conth.log (fun _ hz => (H.posh _ hz.1 _).ne')).div
      (H.contφ.comp continuous_snd).continuousOn (fun _ _ => (H.posφ _).ne'))

theorem FlowOn.diff_moment (H : FlowOn D φ p h σ c) (ht : t ∈ interior D) :
    HasDerivAt (fun s => moment μ φ p (h s))
      (p * (mixed μ (h t) (σ t) - c t * moment μ φ p (h t))) t := by
  let G : ℝ → X → ℝ := fun s x => p * (h s x * σ s x - c s * (h s x ^ p / φ x))
  have hg : ContinuousOn (Function.uncurry G) (D ×ˢ univ) := by
    have hc : ContinuousOn (fun z : ℝ × X => c z.1) (D ×ˢ univ) :=
      H.contc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact continuousOn_const.fun_mul ((H.conth.fun_mul H.contσ).sub
      (hc.fun_mul ((H.conth.rpow_const (fun _ hz => Or.inl (H.posh _ hz.1 _).ne')).div
        (H.contφ.comp continuous_snd).continuousOn (fun _ _ => (H.posφ _).ne'))))
  have hd : HasDerivAt (fun s => moment μ φ p (h s)) (∫ x, G t x ∂μ) t := by
    refine diff_int (F := fun s x => h s x ^ p / φ x) (G := G)
      ((H.conth.rpow_const (fun _ hz => Or.inl (H.posh _ hz.1 _).ne')).div
        (H.contφ.comp continuous_snd).continuousOn (fun _ _ => (H.posφ _).ne'))
      (hg.mono (fun _ hz => ⟨interior_subset hz.1,hz.2⟩)) ?_ ht
    intro s hs x
    have hp := H.posh s (interior_subset hs) x
    apply (((H.equation s hs x).rpow_const (p := p) (Or.inl hp.ne')).div_const
      (φ x)).congr_deriv
    have he : h s x ^ (2 - p) * h s x ^ (p - 1) = h s x := by
      rw [← Real.rpow_add hp, show 2 - p + (p - 1) = 1 by ring, Real.rpow_one]
    have he' : h s x * h s x ^ (p - 1) = h s x ^ p := by
      rw [Real.rpow_sub_one hp.ne', mul_div_cancel₀ _ hp.ne']
    unfold G speed
    field_simp [(H.posφ x).ne']
    linear_combination p * φ x * σ s x * he - p * c s * he'
  have hu := interior_subset ht
  have hhc := slice_cont H.conth hu
  have i₁ : Integrable (fun x => h t x * σ t x) μ :=
    int_of_cont (hhc.mul (slice_cont H.contσ hu))
  have i₂ : Integrable _ μ :=
    (int_of_cont (weight_cont H.contφ H.posφ hhc (H.posh t hu) p)).const_mul (c t)
  apply hd.congr_deriv
  unfold G mixed moment
  rw [integral_const_mul, integral_sub i₁ i₂, integral_const_mul]

theorem FlowOn.diff_logMoment (H : FlowOn D φ 0 h σ c) (ht : t ∈ interior D) :
    HasDerivAt (fun s => logMoment μ φ (h s))
      (mixed μ (h t) (σ t) - c t * mass μ φ) t := by
  let G : ℝ → X → ℝ := fun s x => h s x * σ s x - c s * (1 / φ x)
  have hg : ContinuousOn (Function.uncurry G) (D ×ˢ univ) := by
    have hc : ContinuousOn (fun z : ℝ × X => c z.1) (D ×ˢ univ) :=
      H.contc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact (H.conth.fun_mul H.contσ).sub (hc.fun_mul
      (continuousOn_const.div (H.contφ.comp continuous_snd).continuousOn
        (fun _ _ => (H.posφ _).ne')))
  have hd : HasDerivAt (fun s => logMoment μ φ (h s)) (∫ x, G t x ∂μ) t := by
    refine diff_int (F := fun s x => Real.log (h s x) / φ x) (G := G)
      ((H.conth.log (fun _ hz => (H.posh _ hz.1 _).ne')).div
        (H.contφ.comp continuous_snd).continuousOn (fun _ _ => (H.posφ _).ne'))
      (hg.mono (fun _ hz => ⟨interior_subset hz.1,hz.2⟩)) ?_ ht
    intro s hs x
    have hp := H.posh s (interior_subset hs) x
    apply (((H.equation s hs x).log hp.ne').div_const (φ x)).congr_deriv
    unfold G speed
    rw [sub_zero, Real.rpow_two]
    field_simp [(H.posφ x).ne', hp.ne']
  have hu := interior_subset ht
  have i₁ : Integrable (fun x => h t x * σ t x) μ :=
    int_of_cont ((slice_cont H.conth hu).mul (slice_cont H.contσ hu))
  have i₂ : Integrable (fun x => c t * (1 / φ x)) μ :=
    (int_of_cont (continuous_const.div H.contφ (fun x => (H.posφ x).ne'))).const_mul _
  apply hd.congr_deriv
  unfold G mixed mass
  rw [integral_sub i₁ i₂, integral_const_mul]

theorem FlowOn.integral_rate (H : FlowOn D φ p h σ c) (ht : t ∈ D) :
    (∫ x, rate φ p h σ c t x * σ t x ∂μ) =
      energy μ φ p (h t) (σ t) - c t * mixed μ (h t) (σ t) := by
  have hc := slice_cont H.conth ht
  have hs := slice_cont H.contσ ht
  have i₁ : Integrable _ μ := int_of_cont (energy_cont H.contφ hc (H.posh t ht) hs p)
  have i₂ : Integrable (fun x => c t * (h t x * σ t x)) μ :=
    (int_of_cont (hc.mul hs)).const_mul _
  unfold energy mixed
  rw [← integral_const_mul, ← integral_sub i₁ i₂]
  apply integral_congr_ae
  filter_upwards with x
  unfold rate speed
  ring

section Conservation

variable {a b : ℝ}

theorem end_values_eq {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : f b = f a := by
  have he (t : ℝ) (ht : t ∈ interior (Icc a b)) : HasDerivAt f 0 t :=
    hd t (by rwa [interior_Icc] at ht)
  have hfd : DifferentiableOn ℝ f (interior (Icc a b)) :=
    fun t ht => (he t ht).differentiableAt.differentiableWithinAt
  have hi := monotoneOn_of_deriv_nonneg (convex_Icc a b) hf hfd (fun t ht => (he t ht).deriv.ge)
  have hj := antitoneOn_of_deriv_nonpos (convex_Icc a b) hf hfd (fun t ht => (he t ht).deriv.le)
  exact (hj (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab).antisymm
    (hi (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)

/-- A zero of the difference from the normalizing constant persists. -/
theorem conservation {f q : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hq : ContinuousOn q (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (-(q t) * f t) t) (ha : f a = 0) : f b = 0 := by
  let Q : ℝ → ℝ := fun t => ∫ s in a..t, q s
  have hc : ContinuousOn Q (Icc a b) := by
    have hi := hq.integrableOn_Icc (μ := volume)
    rw [← uIcc_of_le hab] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hi
  have he : exp (Q b) * f b = exp (Q a) * f a := by
    refine end_values_eq (f := fun t => exp (Q t) * f t) hab ((Real.continuous_exp.comp_continuousOn hc).fun_mul hf) ?_
    intro t ht
    have hi : ContinuousOn q (uIcc a t) := by
      rw [uIcc_of_le ht.1.le]
      exact hq.mono (Icc_subset_Icc_right ht.2.le)
    have hm := (hq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      (μ := volume)
    have hQ : HasDerivAt Q (q t) t := intervalIntegral.integral_hasDerivAt_right
      hi.intervalIntegrable hm (hq.continuousAt (Icc_mem_nhds ht.1 ht.2))
    exact (hQ.exp.fun_mul (hd t ht)).congr_deriv (by ring)
  rw [ha,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne'

variable [Nonempty X] [μ.IsOpenPosMeasure]

theorem moment_conserved
    (H : FlowOn D φ p h σ (fun s => eta μ φ (h s) (σ s)))
    (hab : a ≤ b) (hs : Icc a b ⊆ D) (ha : moment μ φ p (h a) = mass μ φ) :
    moment μ φ p (h b) = mass μ φ := by
  have hm := mass_pos μ H.contφ H.posφ
  apply sub_eq_zero.mp
  refine conservation (f := fun s => moment μ φ p (h s) - mass μ φ)
    (q := fun s => p * eta μ φ (h s) (σ s)) hab
    ((H.cont_moment (μ := μ)).mono hs |>.sub continuousOn_const)
    (continuousOn_const.fun_mul (H.contc.mono hs)) ?_ (sub_eq_zero.mpr ha)
  intro t ht
  have hd : t ∈ interior D :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hs)
  apply ((H.diff_moment (μ := μ) hd).sub_const (mass μ φ)).congr_deriv
  unfold eta
  field_simp [hm.ne']
  ring

theorem logMoment_conserved
    (H : FlowOn D φ 0 h σ (fun s => eta μ φ (h s) (σ s)))
    (hab : a ≤ b) (hs : Icc a b ⊆ D) :
    logMoment μ φ (h b) = logMoment μ φ (h a) := by
  refine end_values_eq hab ((H.cont_logMoment (μ := μ)).mono hs) ?_
  intro t ht
  have hd : t ∈ interior D :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hs)
  apply (H.diff_logMoment (μ := μ) hd).congr_deriv
  rw [eta, div_mul_cancel₀ _ (mass_pos μ H.contφ H.posφ).ne', sub_self]

end Conservation
end RadiiFlow.Entropy
