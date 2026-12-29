module

public import RadiiFlow.Endpoint

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open LabelFlow Continuation Spherical.Newton Parabolic
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
variable {n k : ℕ} {p T : ℝ} {φ : Ambient n → ℝ} {s : Ambient n → ℝ}
  {z : ℝ → Spherical.Space n}

namespace Orbit
open Metric

/- The compactness argument of ChristoffelMinkowski.SmoothFlow,
applied in a neighborhood of each point of the annulus. -/
theorem continuous_jets {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E → V → ℝ} {K : Set E} {U : Set V} {M : ℕ → ℝ}
    (hu : IsOpen U) 
    (hp : ∀ w ∈ U, ContinuousOn (fun y => f y w) K)
    (hd : ∀ y ∈ K, ContDiffOn ℝ ∞ (f y) U)
    (hb : ∀ m y, y ∈ K → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (f y) w‖ ≤ M m)
    (m : ℕ) :
    ContinuousOn (fun p : E × V => iteratedFDeriv ℝ m (f p.1) p.2)
      (K ×ˢ U) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro p
  obtain ⟨A,ha,hsa,hau⟩ := exists_compact_between (isCompact_singleton (x := p.val.2)) hu
    (singleton_subset_iff.mpr p.prop.2)
  have hi := isOpen_interior.mem_nhds (singleton_subset_iff.mp hsa)
  apply tendsto_of_subseq_tendsto
  intro r hr
  let y (j : ℕ) := (r j).val.1
  let w (j : ℕ) := (r j).val.2
  have hy : Tendsto y atTop (𝓝[K] p.val.1) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_fst.comp continuous_subtypeVal).continuousAt.tendsto.comp hr,
      Eventually.of_forall fun j => (r j).prop.1⟩
  have hw' : Tendsto w atTop (𝓝 p.val.2) :=
    (continuous_snd.comp continuous_subtypeVal).continuousAt.tendsto.comp hr
  have hw : Tendsto w atTop (𝓝[interior A] p.val.2) := tendsto_nhdsWithin_iff.mpr
    ⟨hw',hw'.eventually hi⟩
  obtain ⟨σ, g, hσ, hg, hlim⟩ := Compactness.smooth_subseq (f := fun j => f (y j))
    hu ha hau (fun j => hd _ (r j).prop.1) (fun l j => hb l _ (r j).prop.1)
  have he : g =ᶠ[𝓝 p.val.2] f p.val.1 := by
    filter_upwards [hi] with x hx
    have H := (hlim 0).tendsto_at hx
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
    have hxg : Tendsto (fun j => f (y (σ j)) x) atTop (𝓝 (g x)) := by
      simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto _).comp H
    exact tendsto_nhds_unique hxg
      (((hp x (hau (interior_subset hx))) _ p.prop.1).tendsto.comp (hy.comp hσ.tendsto_atTop))
  have hc := (hg.contDiffAt (hi)).continuousAt_iteratedFDeriv
    (k := m) (by simp)
  have ht := (hlim m).tendsto_comp hc.continuousWithinAt (hw.comp hσ.tendsto_atTop)
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds] at ht
  exact ⟨σ, ht⟩



theorem endpoint_jets {Y : Set (Spherical.Space n)} {hk : 0 < k}
    (H : (Model n hk).Bounds Y) (hz : ContinuousOn z (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, z t ∈ closure Y) :
    Mixed 0 T (offZero n) (liftRadial (supp z)) := by
  let A := Model n hk
  obtain ⟨K,hK,hs,hu⟩ := exists_compact_between (isCompact_sphere _ _) H.openSet H.contains
  have hb := A.closure_bounds H.openSet hK hu H.smooth H.bound
  let f := fun t => extend (A.S (z t))
  have h : Mixed 0 T (interior K) f := by
    refine ⟨isOpen_interior,fun t ht => (hb _ (hm t ht)).1,fun j => ?_⟩
    rw [WithTop.coe_zero,contDiffOn_zero]
    have hc := continuous_jets (f := fun x => extend (A.S x))
      isOpen_interior (fun w _ => (A.extend_continuous w).continuousOn)
      (fun x hx => (hb x hx).1) (fun m x hx => (hb x hx).2 m) j
    exact hc.comp ((hz.comp continuous_fst.continuousOn (show MapsTo Prod.fst (Icc 0 T ×ˢ interior K) (Icc 0 T) from fun _ hx => hx.1)).prodMk
      continuous_snd.continuousOn) (fun _ hx => ⟨hm _ hx.1,hx.2⟩)
  have h' := h.precomp (offZero_open n) (unit_on n) (fun _ hx => hs (unit_mem hx))
  have he (t : ℝ) (x : Ambient n) (hx : x ∈ offZero n) :
      liftRadial (supp z) t x = f t (Continuation.unit x) := by
    have hu : Continuation.unit x = (directionOf x).val := by simp [directionOf,show x ≠ 0 from hx]
    rw [hu,show f t = extend (A.S (z t)) from rfl,extend_dir]
    rfl
  refine ⟨offZero_open n,fun t ht => (h'.slices t ht).congr (he t), fun j => ?_⟩
  apply (h'.jets j).congr
  intro q hq
  have e : liftRadial (supp z) q.1 =ᶠ[𝓝 q.2] fun x => f q.1 (Continuation.unit x) :=
    Filter.mem_of_superset ((offZero_open n).mem_nhds hq.2) (he _)
  exact (e.iteratedFDeriv ℝ j).eq_of_nhds

end Orbit
end RadiiFlow
