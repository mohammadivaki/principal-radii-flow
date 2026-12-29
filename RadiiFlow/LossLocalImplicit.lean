module

public import ChristoffelMinkowski.ShortContraction
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Dependence on a perturbation of the initial support

Use the frozen linear solution operator for the original profile throughout.
At the solution for parameter zero the derivative of the error has norm at
most 1/8. The inverse function theorem applies to identity minus this error. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Set Metric Filter Topology
open scoped ContDiff
open ChristoffelMinkowski.Short.Contraction

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y} {z : E} {W : Y →L[ℝ] E} {K L R ε : ℝ}

theorem smooth_perturbation (h : Frozen F z W K L) (hr : Scales K L R ε)
    {b : E} (hb : ‖b‖ ≤ ε) (v : E) :
    ∃ U : ℝ → E, ContDiffAt ℝ ∞ U 0 ∧ ∀ᶠ a in 𝓝 (0:ℝ),
      ContDiffAt ℝ ∞ U a ∧ U a ∈ closedBall z R ∧
      U a = z + (b + a • v) + W (F (U a) - F z -
        fderiv ℝ F z (U a - z - (b + a • v))) := by
  have hc : Small z R ε (fun _ => b) := by
    refine ⟨fun _ _ => hb,fun _ _ _ _ => ?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hb) (norm_nonneg _)
  obtain ⟨u,hu,hfix⟩ := h.exists_solution hr hc
  have hu' : u ∈ ball z R := by
    rw [mem_ball,dist_eq_norm]
    linarith [hr.Rpos]
  let D := fderiv ℝ F z
  let G (x : E) := x - error F W D x
  let A := W.comp (fderiv ℝ F u - D)
  have ha : ‖A‖ < 1 := (h.error_small hr (ball_subset_closedBall hu')).trans_lt (by norm_num)
  let J := ContinuousLinearEquiv.ofUnit (Units.oneSub A ha)
  have hj : (J : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - A := Units.val_oneSub A ha
  have hd : HasFDerivAt G (J : E →L[ℝ] E) u := by
    rw [hj]
    exact (hasFDerivAt_id u).sub (h.error_derivative u)
  have hs : ContDiffAt ℝ ∞ G u :=
    contDiffAt_id.sub (W.contDiff.contDiffAt.comp u
      (h.smooth.contDiffAt.sub D.contDiff.contDiffAt))
  let I := hs.localInverse hd (by simp)
  have hi : ContDiffAt ℝ ∞ I (G u) := hs.to_localInverse hd (by simp)
  have hi' : I (G u) = u := hs.localInverse_apply_image hd (by simp)
  have hev : ∀ᶠ x in 𝓝 (G u), G (I x) = x :=
    (hs.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  let P (a : ℝ) := z + response W D (b + a • v) - error F W D z
  have hp : ContDiff ℝ ∞ P :=
    (contDiff_const.add ((response W D).contDiff.comp
      (contDiff_const.add (contDiff_id.smul contDiff_const)))).sub contDiff_const
  have h₀ : P 0 = G u := by
    have hh : u = update F z W (fun _ => b) u := hfix.trans (update_eq F z W (fun _ => b) u).symm
    unfold update at hh
    simp only [G,P,zero_smul,add_zero,D]
    conv_rhs => lhs; rw [hh]
    abel
  have hi₀ : ContDiffAt ℝ ∞ I (P 0) := h₀.symm ▸ hi
  have hu₀ : I (P 0) ∈ ball z R := by rw [h₀,hi']; exact hu'
  have ht : Tendsto P (𝓝 0) (𝓝 (G u)) := h₀ ▸ hp.continuous.continuousAt (x := 0)
  refine ⟨I ∘ P, hi₀.comp 0 hp.contDiffAt, ?_⟩
  let e := hs.toOpenPartialHomeomorph G hd (by simp)
  have he₀ : G u ∈ e.target := hs.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  filter_upwards [ht.eventually hev,(hi₀.comp 0 hp.contDiffAt).continuousAt.eventually
    (isOpen_ball.mem_nhds hu₀),ht.eventually (e.open_target.mem_nhds he₀)] with a he hu'' ha
  have hn := ball_subset_closedBall hu''
  refine ⟨?_,hn,?_⟩
  · have hs' : ContDiffAt ℝ ∞ G (I (P a)) :=
      contDiffAt_id.sub (W.contDiff.contDiffAt.comp _
        (h.smooth.contDiffAt.sub D.contDiff.contDiffAt))
    let A' := W.comp (fderiv ℝ F (I (P a)) - D)
    have hA' : ‖A'‖ < 1 := (h.error_small hr hn).trans_lt (by norm_num)
    let J' := ContinuousLinearEquiv.ofUnit (Units.oneSub A' hA')
    have hj' : (J' : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - A' := Units.val_oneSub A' hA'
    have hD' : HasFDerivAt G (J' : E →L[ℝ] E) (I (P a)) := by
      rw [hj']
      exact (hasFDerivAt_id _).sub (h.error_derivative _)
    have hs'' : ContDiffAt ℝ ∞ I (P a) := e.contDiffAt_symm (f₀' := J') ha hD' hs'
    exact hs''.comp a hp.contDiffAt
  change I (P a) = _
  have hh : I (P a) = update F z W (fun _ => b + a • v) (I (P a)) := by
    change I (P a) - error F W D (I (P a)) =
      z + response W D (b + a • v) - error F W D z at he
    rw [sub_eq_iff_eq_add] at he
    unfold update
    conv_lhs => rw [he]
    unfold D
    abel
  exact hh.trans (update_eq _ _ _ _ _)

end RadiiFlow.Loss
