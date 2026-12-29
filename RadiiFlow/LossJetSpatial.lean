module

public import RadiiFlow.LossJetEquation
public import RadiiFlow.ShortTime

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace LossLocal
open RadiiFlow.Local
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal
variable {n k j : ℕ} {α : ℝ≥0} {p c T M δ : ℝ} {φ s : Ambient n → ℝ}
variable {D : Setup α j p φ s T c} {x : Ambient n} {Q : Ambient n → Rotation n}

open Continuation

/- The rotation argument uses ChristoffelMinkowski.ShortSmoothOrbit.
   In (1.3) φ occurs multiplicatively. We therefore differentiate the
   parameter-dependent equation proved in RotatedEquation. -/
namespace Path
variable (U : Path D δ)

theorem rotated_near (hu : ‖U.Y - D.Z‖ ≤ D.R/2) (h : SmoothRotations Q x) :
    ∀ᶠ y in 𝓝 x, rotate (Q y) U.Y ∈ closedBall D.Z D.R ∧
      rotate (Q y) D.Z ∈ closedBall D.Z D.R := by
  have hm : rotate (Q x) D.Z ∈ ball D.Z (D.R/2) := by
    rw [h.fixed,rotate_one]
    exact mem_ball_self (half_pos D.scales.Rpos)
  filter_upwards [(D.orbit h).continuousAt.eventually (isOpen_ball.mem_nhds hm)] with y hy
  rw [dist_eq_norm] at hy
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm]
  have hh := dist_triangle (rotate (Q y) U.Y) (rotate (Q y) D.Z) D.Z
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← map_sub] at hh
  exact ⟨hh.trans (by linarith [(rotate_norm (Q y) (U.Y - D.Z)).trans hu,D.scales.Rpos]),
    by linarith [D.scales.Rpos]⟩


theorem smooth_orbit (hu : ‖U.Y - D.Z‖ ≤ D.R/2) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) U.Y) x := by
  obtain ⟨b,hb,hb₀,hb'⟩ := D.ratio h
  let L : Round n α T →L[ℝ] Round n α T →L[ℝ] Round n α T :=
    ContinuousLinearMap.mul ℝ _
  let q := fun y => D.W.comp (L (b y))
  let Z := fun y => rotate (Q y) D.Z
  let e := fun y => rotate (Q y) (D.adjusted δ)
  let g := fun y => Contraction.residual D.P D.Z D.W (Z y) +
    Contraction.response D.W (fderiv ℝ D.P D.Z) (e y) - q y (D.P (Z y))
  have hq : ContDiffAt ℝ ∞ q x :=
    (contDiffAt_const (c := D.W)).clm_comp (L.contDiff.contDiffAt.comp x hb)
  have hz : ContDiffAt ℝ ∞ Z x := D.orbit h
  have hc : ContDiff ℝ ∞ (Contraction.residual D.P D.Z D.W) :=
    contDiff_id.sub (D.W.contDiff.comp (D.frozen.smooth.sub (fderiv ℝ D.P D.Z).contDiff))
  have hg : ContDiffAt ℝ ∞ g x := ((hc.contDiffAt.comp x hz).add
    ((Contraction.response D.W (fderiv ℝ D.P D.Z)).contDiff.contDiffAt.comp x
      (D.adjusted_orbit h δ))).sub (hq.clm_apply (D.frozen.smooth.contDiffAt.comp x hz))
  apply smooth_parameter D.frozen D.scales _ hg hq
  · simp [q,hb₀]
  · filter_upwards [U.rotated_near hu h] with y hy
    refine ⟨hy.1,?_⟩
    have H := U.rotated_response _ hy.1 hy.2 (b y) (hb' y)
    dsimp only at H
    rw [map_add,mul_sub,map_sub D.W (b y * _) _] at H
    unfold g Z e q
    simp only [ContinuousLinearMap.comp_apply,show ∀ v w, L v w = v*w from fun _ _ => rfl]
    rw [Contraction.residual,Contraction.residual,Contraction.response,
      add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,Contraction.error,
      Contraction.error]
    simp only [map_sub] at H ⊢
    linear_combination (norm := abel) -H
  · rw [h.fixed,rotate_one]
    linarith [D.scales.Rpos,hu]

def path (U : Path D δ) (y : Ambient n) := Short.Evolution.pathL (directionOf y) U.Y

def normalized (U : Path D δ) (t : ℝ) (y : Ambient n) := U.u t (directionOf y).val

theorem path_value (t : Icc (0:ℝ) T) (y : Ambient n) : U.path y t = U.normalized t y := by
  rw [path,Short.Evolution.pathL_apply,U.trace]
  rfl

theorem normalized_value (t : ℝ) (u : Directions n) : U.normalized t u.val = U.u t u.val := by
  rw [normalized,direction_unit]

theorem normalized_ray (t : ℝ) (u : Directions n) (r : ℝ) (hr : 0 < r) :
    U.normalized t (r • u.val) = U.normalized t u.val := by
  rw [normalized_value,normalized,directionOf_pos_smul hr]

theorem smooth_path (hU : ‖U.Y - D.Z‖ ≤ D.R/2) (u : Directions n) : ContDiffAt ℝ ∞ U.path u.val := by
  obtain ⟨Q,hq,hl,hr,he⟩ := LabelFlow.local_rotations u
  have h : SmoothRotations Q u.val := ⟨hq,hl,hr⟩
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply ((Short.Evolution.pathL u).contDiff.contDiffAt.comp u.val (U.smooth_orbit hU h)).congr_of_eventuallyEq
  filter_upwards [he,eventually_ne_nhds hu] with y hy hy₀
  ext1 t
  rw [U.path_value,normalized,Function.comp_apply,Short.Evolution.pathL_apply,rotate_slabMk,conjugate_apply,
    U.trace]
  change U.u t (directionOf y).val = U.u t (Q y u.val)
  rw [directionOf,dite_eq_right hy₀,hy]
  rfl

theorem normalized_spatial (hU : ‖U.Y - D.Z‖ ≤ D.R/2) (t : Icc (0:ℝ) T) (u : Directions n) :
    ContDiffAt ℝ ∞ (U.normalized t) u.val := by
  let L : C(Icc (0:ℝ) T,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have he : U.normalized t = L ∘ U.path := (funext (U.path_value t)).symm
  rw [he]
  exact L.contDiff.contDiffAt.comp _ (U.smooth_path hU u)


theorem joint_smooth (hU : ‖U.Y - D.Z‖ ≤ D.R/2) :
    ∀ t ∈ Icc 0 T, ∀ u : Directions n, ContDiffWithinAt ℝ ∞ U.normalized.uncurry
      (Icc 0 T ×ˢ univ) (t,u.val) := by
  apply time_smooth (φ := φ) (k := j+1) (p := p) D.time (U.smooth_path hU) U.path_value
    (fun r _ => U.normalized_ray r) _ (fun _ => D.datum.contDiffAt)
  · intro r hr y
    have hc := U.normalized_value r
    have he := LabelFlow.density_congr ((U.normalized_spatial hU ⟨r,hr⟩ y).of_le (by simp))
      (U.spatial r y) hc (j+1)
    simp_rw [U.normalized_value]
    rw [he]
    exact U.equation y ⟨r,hr⟩
  · intro r hr y
    rw [U.normalized_value]
    exact U.positive y ⟨r,hr⟩

/-- The extension is smooth also at times after the first vanishing radius.
Strict convexity is only needed to interpret the scalar equation as a flow
of strictly convex hypersurfaces. -/
theorem smooth (hU : ‖U.Y - D.Z‖ ≤ D.R/2) {b : ℝ} (hb : b ≤ T) : Local.SmoothOn b U.h := by
  refine ⟨U.normalized,U.normalized_value,U.normalized_ray,?_⟩
  intro t ht u
  exact (U.joint_smooth hU t (Icc_subset_Icc_right hb ht) u).mono
    (prod_mono_left (Icc_subset_Icc_right hb))

end Path
end LossLocal
end RadiiFlow
