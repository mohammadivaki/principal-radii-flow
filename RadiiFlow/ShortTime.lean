module

public import RadiiFlow.Temporal

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace Local
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal
variable {n k j : ℕ} {α : ℝ≥0} {p c T M : ℝ} {φ s : Ambient n → ℝ}

theorem initial_of_strict (hs : Smooth s) (hpos : ∀ u : Directions n, 0 < s u.val)
    (hstrict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < form s u.val v.val v.val) :
    ∃ c : ℝ, Initial c s := by
  let K := {q : Directions n × Directions n | ⟪q.1.val,q.2.val⟫ = 0}
  have hK : IsCompact K :=
    (isClosed_eq ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd)) continuous_const).isCompact
  let Q := fun q : Directions n × Directions n =>
    ⟪q.2.val,(state s q.1.val).2.2 q.2.val⟫
  have hc : Continuous (fun x : Directions n => state s x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (state_smooth hs x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hQ : Continuous Q := (continuous_subtypeVal.comp continuous_snd).inner
    ((hc.comp continuous_fst).snd.snd.clm_apply (continuous_subtypeVal.comp continuous_snd))
  have hp (q) (hq : q ∈ K) : 0 < Q q := by
    rw [show Q q = _ from state_form s _ _ _ hq hq]
    exact hstrict _ _ hq
  obtain ⟨a,ha,ha'⟩ := isCompact_univ.exists_forall_le' hs.cont.continuousOn (fun u _ => hpos u)
  obtain ⟨b,hb,hb'⟩ := hK.exists_forall_le' hQ.continuousOn hp
  refine ⟨min a b,lt_min ha hb,hs,fun u => (min_le_left _ _).trans (ha' u trivial),?_,?_⟩
  · intro u v huv
    exact (min_le_right _ _).trans ((hb' (u,v) huv).trans_eq (state_form s _ _ _ huv huv))
  · intro u
    obtain ⟨r,hr,_⟩ := ClassicalRadii.at_normal u ((hs u).of_le (by simp)) (hstrict u) 1
    exact ⟨r,hr⟩

/-- Smoothness up to the ends of the interval is understood in space-time,
using the extension constant on positive rays. -/
def SmoothOn (T : ℝ) (H : ℝ → Profile n) : Prop :=
  ∃ g : ℝ → Ambient n → ℝ, (∀ t, ∀ u : Directions n, g t u.val = H t u) ∧
    (∀ t, ∀ u : Directions n, ∀ r : ℝ, 0 < r → g t (r • u.val) = g t u.val) ∧
    ∀ t ∈ Icc 0 T, ∀ u : Directions n, ContDiffWithinAt ℝ ∞ g.uncurry
      (Icc 0 T ×ˢ univ) (t,u.val)

/-- Smooth short-time existence and uniqueness for (1.3). No estimate
on the evolving hypersurface is assumed. -/
theorem short_time (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Directions n, 0 < φ u.val)
    (hs : Smooth s) (hpos : ∀ u : Directions n, 0 < s u.val)
    (hstrict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < form s u.val v.val v.val) :
    ∃ T : ℝ, 0 < T ∧ ∃ (H S : ℝ → Profile n), H 0 = (fun x => s x.val) ∧
      SmoothOn T H ∧ ExpandsOn k p (fun u => φ u.val) (Icc 0 T) H S ∧
      ContinuousOn H.uncurry (Icc 0 T ×ˢ univ) ∧ ContinuousOn S.uncurry (Icc 0 T ×ˢ univ) ∧
      ∀ G Z : ℝ → Profile n, G 0 = (fun x => s x.val) →
        ExpandsOn k p (fun u => φ u.val) (Icc 0 T) G Z →
        ContinuousOn G.uncurry (Icc 0 T ×ˢ univ) → ContinuousOn Z.uncurry (Icc 0 T ×ˢ univ) →
        EqOn H G (Icc 0 T) ∧ EqOn S Z (Icc 0 T) := by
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
  intro G Z hi hf hg hz
  exact ExpandsOn.unique hkn hφ₀ hφ.cont hx hf U.joint.1 hg U.joint.2 hz (he.trans hi.symm)

end Local
end RadiiFlow
