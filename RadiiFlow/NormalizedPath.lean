module

public import RadiiFlow.InitialTime
public import RadiiFlow.Evolution

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

variable {n k : ℕ} {p T : ℝ} {H S : ℝ → Profile n} {φ : Profile n}

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

/-- Reparametrization from (1.3) to (1.4) in the space of support functions.
The Hölder estimates for the unnormalized flow give joint smoothness, which
is used only to obtain the differentiable path. -/
theorem normalized_path (hk : 0 < k) (hkn : k ≤ n) (hT : 0 < T)
    (F : ExpandsOn k p φ (Icc 0 T) H S)
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (ch : ContinuousOn H.uncurry (Icc 0 T ×ˢ univ))
    (cs : ContinuousOn S.uncurry (Icc 0 T ×ˢ univ))
    (hy : Entropy.SmoothPath (Ico 0 T) H) :
    ∃ (τ : ℝ → ℝ) (U V : ℝ → Profile n),
      τ 0 = 0 ∧ 0 < τ T ∧ StrictMonoOn τ (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt τ (Entropy.timeRate k p (factor p φ (H t))) t) ∧
      (∀ t ∈ Icc 0 T, U (τ t) = rescaled p φ H t ∧ V (τ t) = rescaledDensity k p φ H S t) ∧
      Entropy.SmoothPath (Ico 0 (τ T)) U ∧ NormalizedOn k p φ (Ico 0 (τ T)) U V ∧
      ∃ (r b : ℝ → ℝ), ContinuousOn r (Ico 0 (τ T)) ∧ MapsTo r (Ico 0 (τ T)) (Ico 0 T) ∧
        ContinuousOn b (Ico 0 (τ T)) ∧ ∀ s ∈ Ico 0 (τ T), ∀ u, U s u = b s * H (r s) u := by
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
  obtain ⟨τ,r,h0,hτ,hm,hd,hi,cr,hr⟩ := time_change hT ca ha
  have hzero : r 0 = 0 := by simpa [h0] using hi 0 ⟨le_rfl,hT.le⟩
  have hr' : MapsTo r (Ico 0 (τ T)) (Ico 0 T) := by
    intro s hs
    rcases hs.1.eq_or_lt with he|he
    · subst s
      rw [hzero]
      exact ⟨le_rfl,hT⟩
    exact Ioo_subset_Ico_self (hr s ⟨he,hs.2⟩).1
  let U := rescaled p φ H ∘ r
  let V := rescaledDensity k p φ H S ∘ r
  have hpath : Entropy.SmoothPath (Ico 0 (τ T)) U := by
    obtain ⟨y,cy,dy,ey⟩ := hy
    let b := fun t => factor p φ (H t)
    have hcont := cr.mono Ico_subset_Icc_self
    have cb : ContinuousOn (b ∘ r) (Ico 0 (τ T)) :=
      (hc.mono Ico_subset_Icc_self).comp hcont hr'
    refine ⟨fun s => b (r s) • y (r s), cb.smul (cy.comp hcont hr'),?_,?_⟩
    · intro s hs
      rw [interior_Ico] at hs
      obtain ⟨ht,dr⟩ := hr s hs
      have hy' := dy.differentiableAt (isOpen_interior.mem_nhds
        (show r s ∈ interior (Ico 0 T) by rwa [interior_Ico]))
      have db : DifferentiableAt ℝ b (r s) := (f.scale_deriv (μ := dω n)
        (show r s ∈ interior (Icc 0 T) by rwa [interior_Icc])).differentiableAt
      exact ((db.comp s dr.differentiableAt).smul (F := Spherical.Space n) (f := y ∘ r) (hy'.comp s dr.differentiableAt)).differentiableWithinAt
    · intro s hs
      funext u
      rw [map_smul,smul_apply,smul_eq_mul,congrFun (ey _ (hr' hs)) u]
      rfl
  refine ⟨τ,U,V,h0,hτ,hm,hd,?_,hpath,?_,
    r,fun s => factor p φ (H (r s)),cr.mono Ico_subset_Icc_self,hr',
    hc.comp (cr.mono Ico_subset_Icc_self) (fun _ hs => Ico_subset_Icc_self (hr' hs)),
    fun _ _ _ => rfl⟩
  · intro t ht
    simp only [U,V,Function.comp_apply,hi t ht,and_self]
  have hpos s (hs : s ∈ Ico 0 (τ T)) := factor_pos f (Ico_subset_Icc_self (hr' hs))
  have hdens s (hs : s ∈ Ico 0 (τ T)) : HasDensity k (U s) (V s) :=
    (F _ (Ico_subset_Icc_self (hr' hs))).1.scale (hpos s hs)
  have hu s (hs : s ∈ Ico 0 (τ T)) (u) : 0 < U s u :=
    mul_pos (hpos s hs) (f.posh _ (Ico_subset_Icc_self (hr' hs)) u)
  apply normalized_at_zero hτ hk hkn cp hp hpath hdens hu
  intro s hs
  obtain ⟨ht,hd'⟩ := hr s hs
  have ht' : r s ∈ Icc 0 T := ⟨ht.1.le,ht.2.le⟩
  refine ⟨hdens s (Ioo_subset_Ico_self hs),fun u => ⟨hu s (Ioo_subset_Ico_self hs) u,?_⟩⟩
  have h := (rescaled_derivative k f (show r s ∈ interior (Icc 0 T) from
    by rwa [interior_Icc]) u).comp s hd'
  rw [mul_right_comm, mul_inv_cancel₀ (ha _ ht').ne', one_mul] at h
  exact h.hasDerivWithinAt

end RadiiFlow
