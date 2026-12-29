module

public import RadiiFlow.NormalizedStart
public import RadiiFlow.SlabSmooth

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

variable {R : ℝ} {w y : ℝ → Spherical.Space n}

structure Piece (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (D : Set ℝ)
    (y : ℝ → Spherical.Space n) : Prop where
  cont : ContinuousOn y D
  spatial : ∀ t ∈ D, ContDiffOn ℝ ∞ (liftRadial (supp y) t) (offZero n)
  joint : ∀ m : ℕ, ContinuousOn (fun q : ℝ × Ambient n =>
    iteratedFDeriv ℝ m (liftRadial (supp y) q.1) q.2) (D ×ˢ offZero n)
  eqn : NormalizedOn k p (fun u => φ u.val) D (supp y) (dens k y)

theorem Piece.slab (F : Piece k p φ (Icc 0 T) z) : Slab k p φ T z := by
  refine ⟨F.cont,⟨offZero_open _, F.spatial,fun m => ?_⟩,F.eqn⟩
  rw [WithTop.coe_zero,contDiffOn_zero]
  exact F.joint m

theorem Slab.piece (F : Slab k p φ T z) {D : Set ℝ} {a : ℝ}
    (hm : MapsTo (fun t => t-a) D (Icc 0 T)) (he : ∀ t ∈ D, y t = z (t-a)) :
    Piece k p φ D y := by
  have hc : Continuous (fun t : ℝ => t-a) := continuous_id.sub continuous_const
  refine ⟨(F.cont.comp hc.continuousOn hm).congr he,?_,?_,?_⟩
  · intro t ht
    have hh : liftRadial (supp y) t = liftRadial (supp z) (t-a) := by
      funext x; simp only [liftRadial,supp,he _ ht]
    rw [hh]
    exact F.jets.slices _ (hm ht)
  · intro m
    apply ((F.jets.jets m).continuousOn.comp
      ((hc.comp continuous_fst).prodMk continuous_snd).continuousOn
      (show MapsTo (fun q : ℝ × Ambient n => (q.1-a,q.2)) (D ×ˢ offZero n)
        (Icc 0 T ×ˢ offZero n) from fun _ hx => ⟨hm hx.1,hx.2⟩)).congr
    intro q hq
    have hh : liftRadial (supp y) q.1 = liftRadial (supp z) (q.1-a) := by
      funext x; simp only [liftRadial,supp,he _ hq.1]
    dsimp only [Function.comp_apply]
    rw [hh]
  · have hs (t) (ht : t ∈ D) : supp y t = supp z (t-a) := by rw [supp,he _ ht]
    have hd (t) (ht : t ∈ D) : dens k y t = dens k z (t-a) := by funext u; rw [dens,he _ ht]
    intro t ht
    rw [hs _ ht,hd _ ht]
    have h := F.eqn _ (hm ht)
    refine ⟨h.1,fun u => ⟨(h.2 u).1,?_⟩⟩
    have hh := (h.2 u).2.comp t (((hasDerivAt_id' t).sub_const a).hasDerivWithinAt) hm
    rw [mul_one] at hh
    exact hh.congr (fun _ hr => congrFun (hs _ hr) u) (congrFun (hs _ ht) u)

theorem Slab.restrict (F : Slab k p φ T z) (h : R ≤ T)
    (he : EqOn y z (Icc 0 R)) : Slab k p φ R y := by
  exact (F.piece (a := 0) (fun _ ht => by dsimp only; rw [sub_zero]; exact Icc_subset_Icc_right h ht)
    (fun t ht => by rw [sub_zero,he ht])).slab

theorem paste (hT : 0 < T) (hR : 0 < R)
    (F : Slab k p φ T z) (G : Slab k p φ R w) (h0 : w 0 = z T) :
    ∃ y, Slab k p φ (T+R) y ∧ EqOn y z (Icc 0 T) := by
  let y := fun t => if t ≤ T then z t else w (t-T)
  have he : EqOn y z (Icc 0 T) := fun _ h => ite_eq_left h.2
  have hl : Piece k p φ (Icc 0 T) y :=
    F.piece (a := 0) (fun _ ht => by simpa only [sub_zero] using ht) (fun t ht => by rw [sub_zero,he ht])
  have hr : Piece k p φ (Icc T (T+R)) y := by
    refine G.piece (a := T) (fun t ht => ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩) ?_
    intro t ht
    rcases ht.1.eq_or_lt with rfl|h
    · simp [y,h0]
    · exact ite_eq_right h.not_ge
  have hu := Icc_union_Icc_eq_Icc hT.le (le_add_of_nonneg_right hR.le)
  refine ⟨y,Piece.slab ?_,he⟩
  rw [← hu]
  refine ⟨hl.cont.union_of_isClosed hr.cont isClosed_Icc isClosed_Icc,
    fun t ht => ht.elim (hl.spatial t) (hr.spatial t),fun m => ?_,?_⟩
  · rw [union_prod]
    intro q hq
    have hq' := hq.elim (fun h => h.2) (fun h => h.2)
    apply ContinuousWithinAt.union
    · by_cases h : q.1 ∈ Icc 0 T
      · exact hl.joint m q ⟨h,hq'⟩
      · apply continuousWithinAt_of_notMem_closure
        rw [closure_prod_eq,isClosed_Icc.closure_eq]
        exact fun hx => h hx.1
    · by_cases h : q.1 ∈ Icc T (T+R)
      · exact hr.joint m q ⟨h,hq'⟩
      · apply continuousWithinAt_of_notMem_closure
        rw [closure_prod_eq,isClosed_Icc.closure_eq]
        exact fun hx => h hx.1
  · intro t ht
    have hh := ht.elim (fun h => (hl.eqn t h).1) (fun h => (hr.eqn t h).1)
    refine ⟨hh,fun u => ⟨ht.elim (fun h => ((hl.eqn t h).2 u).1)
      (fun h => ((hr.eqn t h).2 u).1),?_⟩⟩
    rw [hu] at ht
    rcases lt_trichotomy t T with h|rfl|h
    · apply (((hl.eqn t ⟨ht.1,h.le⟩).2 u).2).mono_of_mem_nhdsWithin
      rw [hu,mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio T,Iio_mem_nhds h,fun _ hq => ⟨hq.2.1,le_of_lt hq.1⟩⟩
    · exact ((hl.eqn _ ⟨ht.1,le_rfl⟩).2 u).2.union ((hr.eqn _ ⟨le_rfl,ht.2⟩).2 u).2
    · apply (((hr.eqn t ⟨h.le,ht.2⟩).2 u).2).mono_of_mem_nhdsWithin
      rw [hu,mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi T,Ioi_mem_nhds h,fun _ hq => ⟨le_of_lt hq.1,hq.2.2⟩⟩

end RadiiFlow
