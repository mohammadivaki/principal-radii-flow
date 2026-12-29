module

public import RadiiFlow.NormalizedPath
public import RadiiFlow.Parabolic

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

def liftRadial (H : ℝ → Profile n) (t : ℝ) (x : Ambient n) :=
  H t (directionOf x)

structure Slab (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (T : ℝ)
    (z : ℝ → Spherical.Space n) : Prop where
  cont : ContinuousOn z (Icc 0 T)
  jets : Mixed 0 T (offZero n) (liftRadial (supp z))
  eqn : NormalizedOn k p (fun u => φ u.val) (Icc 0 T) (supp z) (dens k z)

namespace Local
open Metric ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal

theorem initial_mixed {j : ℕ} {α : ℝ≥0} {c : ℝ} {D : Problem α j p φ s T c}
    (U : Evolution D) : Mixed 0 T (offZero n) (liftRadial U.h) := by
  let S := U.normalized
  let g := U.path
  have hr t (_ : t ∈ Icc 0 T) := U.normalized_ray t
  have he := U.path_value
  have hg := U.smooth_path
  have hh (t) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
      S t x = S t (unit x) := by
    have hu := hr t ht ⟨_,unit_mem hx⟩ ‖x‖ (norm_pos_iff.mpr hx)
    simpa only [Continuation.unit,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)] using hu
  have hC : ContDiffOn ℝ ∞ g (offZero n) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ((hg ⟨_,unit_mem hx⟩).comp x (unit_smooth hx)).congr_of_eventuallyEq
    filter_upwards [(offZero_open n).mem_nhds hx] with y hy
    ext t
    exact (he t y).trans ((hh t t.prop y hy).trans (he t _).symm)

  exact Mixed.of_continuousMap (offZero_open n) hC he

theorem initial_jets (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Directions n, 0 < φ u.val)
    (hs : Smooth s) (hpos : ∀ u : Directions n, 0 < s u.val)
    (hstrict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < form s u.val v.val v.val) :
    ∃ T : ℝ, 0 < T ∧ ∃ (H S : ℝ → Profile n), H 0 = (fun x => s x.val) ∧
      SmoothOn T H ∧ ExpandsOn k p (fun u => φ u.val) (Icc 0 T) H S ∧
      ContinuousOn H.uncurry (Icc 0 T ×ˢ univ) ∧ ContinuousOn S.uncurry (Icc 0 T ×ˢ univ) ∧
      Mixed 0 T (offZero n) (liftRadial H) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨c,hd⟩ := initial_of_strict hs hpos hstrict
  obtain ⟨ψ,hψ,_,hψ'⟩ := extend_field hφ
  have hψ₀ (u : Directions n) : 0 < ψ u.val := (hφ₀ u).trans_eq (hψ' u).symm
  obtain ⟨T,hT,⟨D⟩⟩ := short_problem (α := 1/2) (by norm_num) (by norm_num)
    hkn p hψ hψ₀ hd
  obtain ⟨U⟩ := D.evolution
  have he : U.h 0 = fun x => s x.val := by funext x; rw [Evolution.h,U.initial]
  have hx := U.expands
  simp_rw [hψ'] at hx
  refine ⟨T,hT,U.h,U.σ,he,⟨U.normalized,U.normalized_value,U.normalized_ray,U.joint_smooth⟩,
    hx,U.joint.1,U.joint.2,?_⟩
  exact initial_mixed U

end Local

theorem NormalizedOn.lift {D : Set ℝ} {f : Profile n} {H S : ℝ → Profile n}
    (F : NormalizedOn k p f D H S) (hk : 0 < k) (hkn : k ≤ n)
    (hy : Entropy.SmoothPath D H) :
    ∃ z : ℝ → Spherical.Space n, ContinuousOn z D ∧ EqOn (supp z) H D ∧
      NormalizedOn k p f D (supp z) (dens k z) := by
  obtain ⟨z,hc,_,he⟩ := hy
  have hb : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  refine ⟨z,hc,he,?_⟩
  intro t ht
  have ht' : supp z t = H t := he t ht
  have hs : dens k z t = S t := by
    funext u
    have hm := Entropy.prescribed_density (F t ht).1 hkn
    rw [← ht'] at hm
    have hP := (Spherical.Space.model n k hk).prescribed (z t) _ hm
    unfold dens
    rw [congrFun (show ⇑(Spherical.Space.P n k (z t)) = _ from hP) u,
      mul_div_cancel_left₀ _ hb.ne']
  rw [ht',hs]
  exact ⟨(F t ht).1,fun u => ⟨((F t ht).2 u).1,(((F t ht).2 u).2).congr
    (fun r hr => congrFun (he r hr) u) (congrFun ht' u)⟩⟩

end RadiiFlow
