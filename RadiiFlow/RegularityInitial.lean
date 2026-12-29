module

public import RadiiFlow.RegularitySchauder

/-! # The initial time and the all-order estimates on the full orbit -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t s r b τ : ℝ} {φ : Ambient n → ℝ} {x : Ambient n}
    {I : Set ℝ} {B : ℝ → Body n}

def innerBand (n : ℕ) := {x : Ambient n | ‖x‖ ∈ Ioo (63/64:ℝ) (65/64)}
def band (n : ℕ) := {x : Ambient n | ‖x‖ ∈ Icc (63/64:ℝ) (65/64)}

theorem innerBand_open (n : ℕ) : IsOpen (innerBand n) := isOpen_Ioo.preimage continuous_norm

theorem band_compact (n : ℕ) : IsCompact (band n) := by
  refine (isCompact_closedBall (0 : Ambient n) (65/64)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  exact fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem sphere_innerBand (n : ℕ) : sphere (0 : Ambient n) 1 ⊆ innerBand n := by
  intro x hx
  have hn : ‖x‖ = 1 := by simpa using hx
  simp only [innerBand,mem_ofPred,mem_Ioo,hn]
  norm_num

theorem inner_band_sub (n : ℕ) : innerBand n ⊆ band n := fun _ h => Ioo_subset_Icc_self h

theorem band_sub (n : ℕ) : band n ⊆ neighborhood n :=
  fun _ h => ⟨lt_of_lt_of_le (by norm_num : (31:ℝ)/32 < 63/64) h.1,
    lt_of_le_of_lt h.2 (by norm_num : (65:ℝ)/64 < 33/32)⟩

theorem band_tube (n : ℕ) : band n ⊆ tube n :=
  (band_sub n).trans (((neighborhood_sub n).trans (middle_sub n)).trans (collar_tube n))

section Boundary
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Ambient n × ℝ → Y}

theorem slice_smooth_on {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f (tube n ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun z : Ambient n × ℝ => fderiv ℝ (fun x => f (x,z.2)) z.1)
      (tube n ×ˢ J) := by
  let L := ContinuousLinearMap.inl ℝ (Ambient n) ℝ
  have hu : UniqueDiffOn ℝ (tube n ×ˢ J) :=
    (tube_open n).uniqueDiffOn.prod hJ
  have hc := (hf.fderivWithin hu (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := L))
  apply hc.congr
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  have hi : HasFDerivAt (fun y : Ambient n => (y,t)) L x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have he := (hf.differentiableOn (by simp) (x,t) ⟨hx,ht⟩).hasFDerivWithinAt
  have hm : MapsTo (fun y => (y,t)) (tube n) (tube n ×ˢ J) := fun _ hy => ⟨hy,ht⟩
  exact ((he.comp x hi.hasFDerivWithinAt hm).hasFDerivAt ((tube_open n).mem_nhds hx)).fderiv

/-- Only one-sided smoothness is used at time zero. -/
theorem compact_bound {J U : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hU : IsCompact U) (hi : U ⊆ J)
    (hf : ContDiffOn ℝ ∞ f (tube n ×ˢ J)) (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ U, ∀ x ∈ band n,
      ‖iteratedFDeriv ℝ j (fun y => f (y,t)) x‖ ≤ C := by
  induction j generalizing Y with
  | zero =>
    have hsub : band n ×ˢ U ⊆ tube n ×ˢ J :=
      prod_mono (band_tube n) hi
    obtain ⟨C,hC⟩ := ((band_compact n).prod hU).exists_bound_of_continuousOn
      (hf.continuousOn.mono hsub)
    refine ⟨C,fun t ht x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hC (x,t) ⟨hx,ht⟩
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih (slice_smooth_on hJ hf)
    refine ⟨C,fun t ht x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact hC t ht x hx

theorem initial_bound (hf : ContDiffOn ℝ ∞ f (tube n ×ˢ Ici 0)) (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ band n,
      ‖iteratedFDeriv ℝ j (fun y => f (y,t)) x‖ ≤ C :=
  compact_bound (uniqueDiffOn_Ici _) isCompact_Icc Icc_subset_Ici_self hf j

end Boundary

theorem orbit_bound (hk : 0 < k) (hkn : k ≤ n)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b)
    (hf : ContDiffOn ℝ ∞ (uncurry (cone B)) (tube n ×ˢ Ici 0))
    (hpin : ∀ t ∈ Ici (0:ℝ), Pinched (B t) r b) (H : Motion (Ici 0) k p φ B)
    (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Ici (0:ℝ), ∀ x ∈ innerBand n,
      ‖iteratedFDeriv ℝ j (Cone.support (B t)) x‖ ≤ C := by
  have hi : Ioi (0:ℝ) ⊆ Ici 0 := Ioi_subset_Ici_self
  have hp : Family (Ioi 0) k p φ r b B := by
    refine ⟨isOpen_Ioi,?_,fun t ht => hpin t (hi ht),?_⟩
    · exact fun z hz => (hf.mono (prod_mono Subset.rfl hi)).contDiffAt
        (((tube_open n).prod isOpen_Ioi).mem_nhds hz)
    · intro t ht
      exact ⟨(H t (hi ht)).1,fun u =>
        ⟨((H t (hi ht)).2 u).1,((H t (hi ht)).2 u).2.mono hi⟩⟩
  obtain ⟨C,hC⟩ := initial_bound hf j
  obtain ⟨D,_,hD⟩ := all_orders hk hkn p hφ hφ₀ hr hb zero_lt_one
    (band_compact n) (band_sub n) j
  refine ⟨max C D,?_⟩
  intro t ht x hx
  rcases le_or_gt t 1 with h | h
  · exact (hC t ⟨ht,h⟩ x (inner_band_sub n hx)).trans (le_max_left _ _)
  · exact (hD hp t (fun _ hz => (sub_pos.mpr h).trans_le hz.1) x
      (inner_band_sub n hx)).trans (le_max_right _ _)

end RadiiFlow.Regularity
