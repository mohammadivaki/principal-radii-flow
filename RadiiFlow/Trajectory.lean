module

public import RadiiFlow.Pasting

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

variable {D : Set ℝ} {w : ℝ → Spherical.Space n}
structure Trajectory (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (D : Set ℝ)
    (z : ℝ → Spherical.Space n) : Prop where
  times : D ⊆ Ici 0
  later : ∀ t ∈ D, ∃ b, t < b ∧ Slab k p φ b z

namespace Trajectory

theorem finite (h : ∀ b ∈ Ioo 0 T, Slab k p φ b z) :
    Trajectory k p φ (Ico 0 T) z := by
  refine ⟨Ico_subset_Ici_self,fun t ht => ?_⟩
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  exact ⟨b,htb,h b ⟨ht.1.trans_lt htb,hb⟩⟩

theorem global (h : ∀ b, 0 < b → Slab k p φ b z) :
    Trajectory k p φ (Ici 0) z :=
  ⟨Subset.rfl,fun t ht => ⟨t+1,lt_add_one t,h _ (lt_of_le_of_lt ht (lt_add_one t))⟩⟩

variable (F : Trajectory k p φ D z)
include F

theorem cont : ContinuousOn z D := by
  intro t ht
  obtain ⟨b,hb,h⟩ := F.later t ht
  apply (h.cont _ ⟨F.times ht,hb.le⟩).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio b,Iio_mem_nhds hb,fun _ hq => ⟨F.times hq.2,le_of_lt hq.1⟩⟩

theorem diff (hφ : Smooth φ) : DifferentiableOn ℝ z (interior D) := by
  intro t ht
  obtain ⟨b,hb,h⟩ := F.later t (interior_subset ht)
  have ht' := interior_mono F.times ht
  rw [interior_Ici] at ht'
  exact (h.diff hφ t ⟨ht',hb⟩).differentiableWithinAt

theorem eqn : NormalizedOn k p (fun u => φ u.val) D (supp z) (dens k z) := by
  intro t ht
  obtain ⟨b,hb,h⟩ := F.later t ht
  have ht' : t ∈ Icc 0 b := ⟨F.times ht,hb.le⟩
  refine ⟨(h.eqn t ht').1,fun u => ⟨((h.eqn t ht').2 u).1,?_⟩⟩
  apply ((h.eqn t ht').2 u).2.mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio b,Iio_mem_nhds hb,fun _ hq => ⟨F.times hq.2,le_of_lt hq.1⟩⟩

theorem move (he : EqOn w z D) :
    NormalizedOn k p (fun u => φ u.val) D (supp w) (dens k w) := by
  intro t ht
  have hs : EqOn (supp w) (supp z) D := fun _ h => by rw [supp,he h]
  have hd : dens k w t = dens k z t := by funext u; rw [dens,he ht]
  rw [hs ht,hd]
  exact ⟨(F.eqn t ht).1,fun u => ⟨((F.eqn t ht).2 u).1,(((F.eqn t ht).2 u).2).congr
    (fun r hr => congrFun (hs hr) u) (congrFun (hs ht) u)⟩⟩

end Trajectory

theorem global_evolution (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (F : ∀ b, 0 < b → Slab k p φ b z)
    (hm : Entropy.moment (dω n) (fun u => φ u.val) p (supp z 0) =
      Entropy.mass (dω n) (fun u => φ u.val)) :
    Orbit.Evolution hk p (fun u => φ u.val) z :=
  ⟨hkn,hφ.cont,hφ₀,(Trajectory.global F).cont,(Trajectory.global F).diff hφ,hm,
    (Trajectory.global F).eqn⟩

end RadiiFlow
