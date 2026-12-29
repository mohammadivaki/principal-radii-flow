module

public import RadiiFlow.RegularityOrbit
public import RadiiFlow.SlabSmooth

/-! # Higher regularity on the maximal interval of existence

The initial part of a finite interval is compact. Near its right endpoint
we use a moving interval of fixed length in the estimates of §3.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open Function (uncurry)
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation

namespace RadiiFlow.Regularity

open RadiiFlow.Parabolic

variable {n k : ℕ} {p T t r b : ℝ} {φ : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
    {J : Set ℝ}

/-- Every time under consideration belongs to a slightly longer closed slab. -/
def Covered (J : Set ℝ) (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ)
    (z : ℝ → Spherical.Space n) : Prop :=
  J ⊆ Ici 0 ∧ ∀ t ∈ J, ∃ a > t, Slab k p φ a z

theorem finite_cover (F : ∀ t ∈ Ioo (0:ℝ) T, Slab k p φ t z) : Covered (Ico 0 T) k p φ z := by
  refine ⟨Ico_subset_Ici_self,fun t ht => ?_⟩
  obtain ⟨a,hta,ha⟩ := exists_between ht.2
  exact ⟨a,hta,F a ⟨ht.1.trans_lt hta,ha⟩⟩

theorem global_cover (F : ∀ t, 0 < t → Slab k p φ t z) : Covered (Ici 0) k p φ z :=
  ⟨Subset.rfl,fun t ht => ⟨t+1,lt_add_one t,F _ (ht.trans_lt (lt_add_one t))⟩⟩

theorem Covered.eqn (F : Covered J k p φ z) :
    NormalizedOn k p (profile φ) J (supp z) (dens k z) := by
  intro t ht
  obtain ⟨a,hta,H⟩ := F.2 t ht
  obtain ⟨hs,hd⟩ := H.eqn t ⟨F.1 ht,hta.le⟩
  refine ⟨hs,fun u => ⟨(hd u).1,(hd u).2.mono_of_mem_nhdsWithin ?_⟩⟩
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio a,Iio_mem_nhds hta,fun _ h => ⟨F.1 h.2,le_of_lt h.1⟩⟩

theorem slab_extension (hφ : Newton.Smooth φ) (hT : 0 < T) (F : Slab k p φ T z) :
    ContDiffOn ℝ ∞ (extension z) (tube n ×ˢ Icc 0 T) := by
  obtain ⟨g,hg,_,hs⟩ := F.smooth hT hφ
  let W : Ambient n × ℝ → ℝ × Ambient n := fun w => (w.2,Continuation.unit w.1)
  have he (w : Ambient n × ℝ) (hw : w ∈ tube n ×ˢ Icc 0 T) :
      extension z w = ‖w.1‖ * uncurry g (W w) := by
    have hn := tube_ne hw.1
    rw [extension,extend,dite_eq_right hn]
    exact congrArg (fun a : ℝ => ‖w.1‖ * a) (hg _ ⟨_,unit_mem hn⟩).symm
  apply ContDiffOn.congr _ he
  intro w hw
  have hn := tube_ne hw.1
  have hu : ContDiffAt ℝ ∞ W w := contDiffAt_snd.prodMk
    ((unit_smooth hn).comp (f := Prod.fst) w contDiffAt_fst)
  exact ((contDiffAt_norm ℝ hn).comp (f := Prod.fst) w contDiffAt_fst).contDiffWithinAt.mul
    ((hs _ hw.2 ⟨_,unit_mem hn⟩).comp (g := uncurry g) (s := tube n ×ˢ Icc 0 T)
      (t := Icc 0 T ×ˢ univ) w hu.contDiffWithinAt (fun _ hx => ⟨hx.2,mem_univ _⟩))

theorem Covered.smooth (F : Covered J k p φ z) (hφ : Newton.Smooth φ) :
    ContDiffOn ℝ ∞ (extension z) (tube n ×ˢ J) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  obtain ⟨a,hta,H⟩ := F.2 t ht
  have ht₀ := F.1 ht
  apply (slab_extension hφ (ht₀.trans_lt hta) H (x,t)
    ⟨hx,ht₀,hta.le⟩).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Prod.snd ⁻¹' Iio a,continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hta),
      fun _ h => ⟨h.2.1,F.1 h.2.2,le_of_lt h.1⟩⟩

/-- Smoothness required by the global orbit estimates follows from the slabs. -/
theorem smooth_of_slabs (hφ : Newton.Smooth φ) (F : ∀ t, 0 < t → Slab k p φ t z) :
    SmoothEvolution z := (global_cover F).smooth hφ

theorem finite_orbit_bound (hk : 0 < k) (hkn : k ≤ n) (hφ : Newton.Smooth φ)
    (hφ₀ : ∀ u : Sphere n, 0 < φ u.val) (hT : 0 < T) (hr : 0 < r) (hb : r ≤ b)
    {B : ℝ → Body n} (hf : ContDiffOn ℝ ∞ (uncurry (cone B)) (tube n ×ˢ Ico 0 T))
    (hpin : ∀ t ∈ Ico (0:ℝ) T, Pinched (B t) r b) (H : Motion (Ico 0 T) k p φ B)
    (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Ico (0:ℝ) T, ∀ x ∈ innerBand n,
      ‖iteratedFDeriv ℝ j (Cone.support (B t)) x‖ ≤ C := by
  have hi : Ioo (0:ℝ) T ⊆ Ico 0 T := Ioo_subset_Ico_self
  have hp : Family (Ioo 0 T) k p φ r b B := by
    refine ⟨isOpen_Ioo,?_,fun t ht => hpin t (hi ht),?_⟩
    · exact fun z hz => (hf.mono (prod_mono Subset.rfl hi)).contDiffAt
        (((tube_open n).prod isOpen_Ioo).mem_nhds hz)
    · intro t ht
      exact ⟨(H t (hi ht)).1,fun u =>
        ⟨((H t (hi ht)).2 u).1,((H t (hi ht)).2 u).2.mono hi⟩⟩
  have hsub : Icc (0:ℝ) (T/2) ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt (half_lt_self hT)⟩
  obtain ⟨C,hC⟩ := compact_bound (uniqueDiffOn_Ico _ _) isCompact_Icc hsub hf j
  obtain ⟨D,_,hD⟩ := all_orders hk hkn p hφ hφ₀ hr hb (half_pos hT)
    (band_compact n) (band_sub n) j
  refine ⟨max C D,?_⟩
  intro t ht x hx
  rcases le_or_gt t (T/2) with h | h
  · exact (hC t ⟨ht.1,h⟩ x (inner_band_sub n hx)).trans (le_max_left _ _)
  · have hs : Icc (t-T/2) t ⊆ Ioo 0 T :=
      fun _ hz => ⟨(sub_pos.mpr h).trans_le hz.1,hz.2.trans_lt ht.2⟩
    exact (hD hp t hs x (inner_band_sub n hx)).trans (le_max_right _ _)

theorem covered_motion {B : ℝ → Body n} (F : Covered J k p φ z)
    (hB : ∀ t ∈ J, (B t).s = extend (Spherical.Space.S n (z t)))
    (hs : ∀ t ∈ J, Entropy.bodyS k (B t) = dens k z t) :
    Motion J k p φ B := by
  have he (t) (ht : t ∈ J) : Entropy.bodyH (B t) = supp z t := by
    ext u
    rw [Entropy.bodyH,hB t ht,extend_dir]
  intro t ht
  simp only [he t ht,hs t ht]
  refine ⟨(F.eqn t ht).1,fun u => ⟨((F.eqn t ht).2 u).1,?_⟩⟩
  exact ((F.eqn t ht).2 u).2.congr (fun w hw => congrFun (he w hw) u) (congrFun (he t ht) u)

/-- The regularity input for continuation at a finite endpoint. No bounds
for derivatives of order greater than two enter the hypotheses. -/
theorem bounds_ico (hk : 0 < k) (hkn : k ≤ n) (hφ : Newton.Smooth φ)
    (hφ₀ : ∀ u : Sphere n, 0 < φ u.val) (hT : 0 < T)
    (F : ∀ t ∈ Ioo 0 T, Slab k p φ t z) (hr : 0 < r)
    (hh : ∀ t ∈ Ico (0:ℝ) T, ∀ u, supp z t u ∈ Icc r b)
    (hrad : ∀ t ∈ Ico (0:ℝ) T, ∀ u R, PrincipalRadii (supp z t) u R →
      ∀ i, R i ∈ Icc r b) :
    Nonempty ((Orbit.Model n hk).Bounds (z '' Ico 0 T)) := by
  have hc := finite_cover F
  obtain ⟨u⟩ := directions_nonempty n
  have h₀ := hh 0 (left_mem_Ico.mpr hT) u
  have hb := h₀.1.trans h₀.2
  let : Nonempty (Body n) := ⟨Entropy.unitSupport n⟩
  choose! B hpin hB hd using fun t ht =>
    realize (f := z t) hr (hc.eqn t ht).1 (hh t ht) (hrad t ht)
  have he' (t) (ht : t ∈ Ico (0:ℝ) T) : Cone.support (B t) = extend ((Orbit.Model n hk).S (z t)) :=
    cone_eq (hB t ht)
  have hs : ContDiffOn ℝ ∞ (uncurry (cone B)) (tube n ×ˢ Ico 0 T) :=
    (hc.smooth hφ).congr (fun w hw => congrFun (he' w.2 hw.2) w.1)
  have hn := covered_motion hc hB hd
  choose M hM using finite_orbit_bound hk hkn hφ hφ₀ hT hr hb hs hpin hn
  refine ⟨⟨innerBand n,M,innerBand_open n,sphere_innerBand n,?_,?_,r,r,hr,hr,?_,?_⟩⟩
  · rintro _ ⟨t,ht,rfl⟩ x hx
    rw [← he' t ht]
    exact (Cone.smooth (B t) (tube_ne (band_tube n (inner_band_sub n hx)))).contDiffWithinAt
  · rintro j _ ⟨t,ht,rfl⟩ x hx
    rw [← he' t ht]
    exact hM j t ht x hx
  · rintro _ ⟨t,ht,rfl⟩ u
    exact (hh t ht u).1
  · rintro _ ⟨t,ht,rfl⟩ u
    obtain ⟨R,hR,_⟩ := (hc.eqn t ht).1 u
    exact ⟨R,hR,fun i => (hrad t ht u R hR i).1⟩

end RadiiFlow.Regularity
