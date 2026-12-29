module

public import RadiiFlow.Dilation

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

variable {T : ℝ} {a : ℝ → ℝ}

/-- The new clock and its inverse on a finite subinterval of existence. -/
theorem time_change (hT : 0 < T) (ca : ContinuousOn a (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T, 0 < a t) :
    ∃ τ r : ℝ → ℝ, τ 0 = 0 ∧ 0 < τ T ∧ StrictMonoOn τ (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt τ (a t) t) ∧
      (∀ t ∈ Icc 0 T, r (τ t) = t) ∧
      ContinuousOn r (Icc 0 (τ T)) ∧ ∀ s ∈ Ioo 0 (τ T), r s ∈ Ioo 0 T ∧ HasDerivAt r (a (r s))⁻¹ s := by
  let f := fun t => a (min T (max 0 t))
  have hi (t : ℝ) : min T (max 0 t) ∈ Icc 0 T :=
    ⟨le_min hT.le (le_max_left _ _),min_le_left _ _⟩
  have cf : Continuous f :=
    ca.comp_continuous (f := fun t => min T (max 0 t))
      (continuous_const.min (continuous_const.max continuous_id)) hi
  let τ := fun t => ∫ r in (0:ℝ)..t, f r
  have hτ (t : ℝ) : HasDerivAt τ (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have h0 : τ 0 = 0 := intervalIntegral.integral_same
  have cm : Continuous τ := continuous_iff_continuousAt.mpr fun t => (hτ t).continuousAt
  have hm : StrictMono τ := strictMono_of_deriv_pos fun t => by
    rw [(hτ t).deriv]
    exact ha _ (hi t)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt τ (a t) t := by
    simpa only [f,max_eq_right ht.1,min_eq_right ht.2] using hτ t
  let r := Function.invFun τ
  have ir : Function.LeftInverse r τ := Function.leftInverse_invFun hm.injective
  refine ⟨τ,r,h0,h0 ▸ hm hT,hm.strictMonoOn _,fun t ht => he t ⟨ht.1.le,ht.2.le⟩,
    fun t _ => ir t,?_,?_⟩
  · have him : τ '' Icc 0 T = Icc 0 (τ T) := by
      rw [cm.continuousOn.image_Icc_of_monotoneOn hT.le (hm.monotone.monotoneOn _),h0]
    have right (s : ℝ) (hs : s ∈ Icc 0 (τ T)) : τ (r s) = s := by
      rw [← him] at hs
      obtain ⟨t,_,rfl⟩ := hs
      rw [ir t]
    intro s hs
    apply tendsto_order.mpr
    constructor
    · intro b hb
      have hh := hm hb
      rw [right s hs] at hh
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hh)] with y hy hy'
      exact hm.lt_iff_lt.mp ((right y hy).symm ▸ hy' : τ b < τ (r y))
    · intro b hb
      have hh := hm hb
      rw [right s hs] at hh
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with y hy hy'
      exact hm.lt_iff_lt.mp ((right y hy).symm ▸ hy' : τ (r y) < τ b)
  have im : τ '' Ioo 0 T = Ioo 0 (τ T) := by
    rw [cm.image_Ioo_of_strictMono hm, h0]
  have right (s : ℝ) (hs : s ∈ Ioo 0 (τ T)) : τ (r s) = s ∧ r s ∈ Ioo 0 T := by
    rw [← im] at hs
    obtain ⟨t,ht,rfl⟩ := hs
    rw [ir t]
    exact ⟨rfl,ht⟩
  intro s hs
  obtain ⟨hrs,hr⟩ := right s hs
  have nh : ∀ᶠ y in 𝓝 s, τ (r y) = y :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun y hy => (right y hy).1
  have cr : ContinuousAt r s := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      have hh := hm hb
      rw [hrs] at hh
      filter_upwards [nh, lt_mem_nhds hh] with y hy hy'
      exact hm.lt_iff_lt.mp (hy.symm ▸ hy' : τ b < τ (r y))
    · intro b hb
      have hh := hm hb
      rw [hrs] at hh
      filter_upwards [nh, gt_mem_nhds hh] with y hy hy'
      exact hm.lt_iff_lt.mp (hy.symm ▸ hy' : τ (r y) < τ b)
  exact ⟨hr,HasDerivAt.of_local_left_inverse cr (he _ ⟨hr.1.le,hr.2.le⟩)
    (ha _ ⟨hr.1.le,hr.2.le⟩).ne' nh⟩



variable {n k : ℕ} {p : ℝ} {H S : ℝ → Profile n} {φ : Profile n}

/-- Reparametrization in (1.2)–(1.4) on each compact interval of existence,
including the logarithmic normalization. -/
theorem normalizing_clock (hT : 0 < T) (F : ExpandsOn k p φ (Icc 0 T) H S)
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (ch : ContinuousOn H.uncurry (Icc 0 T ×ˢ univ))
    (cs : ContinuousOn S.uncurry (Icc 0 T ×ˢ univ)) :
    ∃ (τ : ℝ → ℝ) (U V : ℝ → Profile n),
      τ 0 = 0 ∧ 0 < τ T ∧ StrictMonoOn τ (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt τ (Entropy.timeRate k p (factor p φ (H t))) t) ∧
      (∀ t ∈ Icc 0 T, U (τ t) = rescaled p φ H t ∧ V (τ t) = rescaledDensity k p φ H S t) ∧
      NormalizedOn k p φ (Ioo 0 (τ T)) U V := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have f := F.toFlowOn cp hp ch cs
  have hc : ContinuousOn (fun t => factor p φ (H t)) (Icc 0 T) := by
    unfold factor Entropy.scale
    split_ifs with h0
    · exact ((f.cont_logMoment (μ := dω n)).neg.div_const _).rexp
    · have hM := Entropy.mass_pos (dω n) cp hp
      have hm (t) (ht : t ∈ Icc 0 T) := Entropy.moment_pos (dω n) cp hp
        (Entropy.slice_cont ch ht) (f.posh t ht) p
      exact (continuousOn_const.div f.cont_moment (fun t ht => (hm t ht).ne')).rpow_const
        fun t ht => Or.inl (div_pos hM (hm t ht)).ne'
  let a := fun t => Entropy.timeRate k p (factor p φ (H t))
  have ha (t) (ht : t ∈ Icc 0 T) : 0 < a t := Real.rpow_pos_of_pos (factor_pos f ht) _
  have ca : ContinuousOn a (Icc 0 T) :=
    hc.rpow_const (fun _ ht => Or.inl (factor_pos f ht).ne')
  obtain ⟨τ,r,h0,hτ,hm,hd,hi,_,hr⟩ := time_change hT ca ha
  refine ⟨τ,rescaled p φ H ∘ r,rescaledDensity k p φ H S ∘ r,h0,hτ,hm,hd,?_,?_⟩
  · intro t ht
    simp only [Function.comp_apply,hi t ht,and_self]
  intro s hs
  obtain ⟨ht,hd'⟩ := hr s hs
  have ht' : r s ∈ Icc 0 T := ⟨ht.1.le,ht.2.le⟩
  refine ⟨(F _ ht').1.scale (factor_pos f ht'),fun u =>
    ⟨mul_pos (factor_pos f ht') (f.posh _ ht' u),?_⟩⟩
  have h := (rescaled_derivative k f (show r s ∈ interior (Icc 0 T) from
    by rwa [interior_Icc]) u).comp s hd'
  rw [mul_right_comm, mul_inv_cancel₀ (ha _ ht').ne', one_mul] at h
  exact h.hasDerivWithinAt

end RadiiFlow
