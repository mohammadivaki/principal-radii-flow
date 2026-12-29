module

public import RadiiFlow.Spatial
public import ChristoffelMinkowski.LabelFlowBootstrap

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
variable {D : Problem α j p φ s T c} {x : Ambient n} {Q : Ambient n → Rotation n}

open LabelFlow Continuation
variable {S : ℝ → Ambient n → ℝ} {m : ℕ∞}

def radial (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (S : ℝ → Ambient n → ℝ)
    (t : ℝ) (x : Ambient n) :=
  speed p (φ (unit x)) (S t x) (ambientDensity k (S t) (unit x) * (n.choose k : ℝ)⁻¹)

theorem mixed_speed (hs : Mixed m T (offZero n) S)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ offZero n, 0 < S t x)
    (hφ : Smooth φ) (k : ℕ) (p : ℝ) : Mixed m T (offZero n) (radial k p φ S) := by
  have hh : ContDiffOn ℝ ∞ (fun x : Ambient n => φ (unit x)) (offZero n) :=
    fun x hx => ((hφ ⟨_,unit_mem hx⟩).comp x (unit_smooth hx)).contDiffWithinAt
  exact ((Mixed.fixed (offZero_open n) hh).mul (hs.rpow hpos _)).mul
    ((radial_density hs k).mul (global_mixed (offZero_open n) contDiff_const))

/-- The spatial estimates of the time paths yield all joint derivatives
by repeated substitution in (1.3). The induction is adapted from
ChristoffelMinkowski.LabelFlow.temporal_bootstrap. -/
theorem time_smooth {g : Ambient n → C(Icc (0:ℝ) T,ℝ)} (hT : 0 < T)
    (hg : ∀ u : Directions n, ContDiffAt ℝ ∞ g u.val)
    (he : ∀ t : Icc (0:ℝ) T, ∀ y, g y t = S t y)
    (hr : ∀ t ∈ Icc 0 T, ∀ u : Directions n, ∀ r : ℝ, 0 < r → S t (r • u.val) = S t u.val)
    (hp : ∀ t ∈ Icc 0 T, ∀ u : Directions n, 0 < S t u.val)
    (hφ : Smooth φ)
    (heq : ∀ t ∈ Icc 0 T, ∀ u : Directions n, HasDerivWithinAt (fun r => S r u.val)
      (speed p (φ u.val) (S t u.val) (density k (S t) u / (n.choose k : ℝ))) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ u : Directions n, ContDiffWithinAt ℝ ∞ S.uncurry
      (Icc 0 T ×ˢ univ) (t,u.val) := by
  have hh (t) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
      S t x = S t (unit x) := by
    have hu := hr t ht ⟨_,unit_mem hx⟩ ‖x‖ (norm_pos_iff.mpr hx)
    simpa only [unit,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)] using hu
  have hC : ContDiffOn ℝ ∞ g (offZero n) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ((hg ⟨_,unit_mem hx⟩).comp x (unit_smooth hx)).congr_of_eventuallyEq
    filter_upwards [(offZero_open n).mem_nhds hx] with y hy
    ext t
    exact (he t y).trans ((hh t t.prop y hy).trans (he t _).symm)
  have hD (t) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
      HasDerivWithinAt (fun r => S r x) (radial k p φ S t x) (Icc 0 T) t := by
    rw [radial,speed,hh t ht x hx,ambientDensity_dir k (S t) ⟨_,unit_mem hx⟩]
    rw [← div_eq_mul_inv]
    exact (heq t ht ⟨_,unit_mem hx⟩).congr (fun r h => hh r h x hx) (hh t ht x hx)
  have hs (m : ℕ) : Mixed m T (offZero n) S := by
    induction m with
    | zero => exact Mixed.of_continuousMap (offZero_open n) hC he
    | succ m ih =>
      rw [Nat.cast_succ]
      exact Mixed.step hT ih (mixed_speed ih (fun r hr y hy => by
        rw [hh r hr y hy]; exact hp r hr ⟨_,unit_mem hy⟩) hφ k p) hD
  intro t ht u
  apply contDiffWithinAt_infty.mpr
  intro m
  have hJ : ContDiffOn ℝ m S.uncurry (Icc 0 T ×ˢ offZero n) := by
    simpa using (hs m).joint
  apply (hJ (t,u.val) ⟨ht,offZero_dir u⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Prod.snd ⁻¹' offZero n,
    continuous_snd.continuousAt.preimage_mem_nhds ((offZero_open n).mem_nhds (offZero_dir u)),
    fun _ h => ⟨h.2.1,h.1⟩⟩



/-- The extension is constant on each positive ray. Here normalized refers to
the argument of the support function. Time is still the time of (1.3). -/
theorem Evolution.joint_smooth (U : Evolution D) :
    ∀ t ∈ Icc 0 T, ∀ u : Directions n, ContDiffWithinAt ℝ ∞ U.normalized.uncurry
      (Icc 0 T ×ˢ univ) (t,u.val) := by
  apply time_smooth (φ := φ) (k := j+1) (p := p) D.time U.smooth_path U.path_value
    (fun r _ => U.normalized_ray r) _ (fun _ => D.datum.contDiffAt)
  · intro r hr y
    have hc := U.normalized_value r
    have he := LabelFlow.density_congr ((U.normalized_spatial ⟨r,hr⟩ y).of_le (by simp))
      (U.spatial r y) hc (j+1)
    simp_rw [U.normalized_value]
    rw [he]
    exact U.equation y ⟨r,hr⟩
  · intro r hr y
    rw [U.normalized_value]
    exact (U.convex y ⟨r,hr⟩).1

end Local
end RadiiFlow
