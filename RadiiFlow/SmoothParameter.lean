module

public import ChristoffelMinkowski.ShortContraction
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
noncomputable section
open ChristoffelMinkowski.Short
open Set Filter Topology
open scoped ContDiff

namespace RadiiFlow

namespace Local
open Metric ChristoffelMinkowski.Short.Contraction
variable {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : E → Y} {z : E} {W : Y →L[ℝ] E} {K L R ε : ℝ}

theorem image_bound (h : Frozen F z W K L) (hr : Scales K L R ε)
    {u v : E} (hu : u ∈ closedBall z R) (hv : v ∈ closedBall z R) :
    ‖F u - F v‖ ≤ (L*R+L)*‖u-v‖ := by
  apply (convex_closedBall z R).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => h.smooth.differentiable (by simp) p) _ hv hu
  intro p hp
  rw [mem_closedBall,dist_eq_norm] at hp
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    ((h.variation p).trans (mul_le_mul_of_nonneg_left hp hr.Lpos.le)) h.derivative)

theorem perturbed_unique (h : Frozen F z W K L) (hr : Scales K L R ε)
    {u v : E} (hu : u ∈ closedBall z R) (hv : v ∈ closedBall z R)
    {q : Y →L[ℝ] E} (hq : ‖q‖ * (L*R+L) < 1/2)
    (he : Contraction.residual F z W u - q (F u) = Contraction.residual F z W v - q (F v)) : u = v := by
  let D := fderiv ℝ F z
  have he' : u-v = (error F W D u - error F W D v) + q (F u - F v) := by
    rw [map_sub]
    unfold Contraction.residual at he
    unfold D
    linear_combination (norm := abel) he
  have hm := (q.le_opNorm (F u - F v)).trans
    (mul_le_mul_of_nonneg_left (image_bound h hr hu hv) (norm_nonneg _))
  rw [← mul_assoc] at hm
  have hh := (norm_add_le _ _).trans (add_le_add (h.error_lip hr hu hv)
    (hm.trans (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _))))
  rw [← he'] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))

/-- The factor φ rotates with the initial function. Its change multiplies the
unknown speed, so the equation has a small parameter-dependent linear map q. -/
theorem smooth_parameter [CompleteSpace E] [CompleteSpace X] (h : Frozen F z W K L)
    (hr : Scales K L R ε) {x : X} {u g : X → E} {q : X → Y →L[ℝ] E}
    (hu : ‖u x - z‖ < R) (hg : ContDiffAt ℝ ∞ g x)
    (hq : ContDiffAt ℝ ∞ q x) (h₀ : q x = 0)
    (he : ∀ᶠ y in 𝓝 x, u y ∈ closedBall z R ∧
      Contraction.residual F z W (u y) - q y (F (u y)) = g y) : ContDiffAt ℝ ∞ u x := by
  let G := fun a : X × E => Contraction.residual F z W a.2 - q a.1 (F a.2) - g a.1
  let a := (x,u x)
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  have hs : ContDiff ℝ ∞ (Contraction.residual F z W) :=
    contDiff_id.sub (W.contDiff.comp (h.smooth.sub (fderiv ℝ F z).contDiff))
  have hd : ContDiffAt ℝ ∞ G a :=
    ((hs.contDiffAt.comp a contDiffAt_snd).sub ((hq.comp a contDiffAt_fst).clm_apply
      (h.smooth.contDiffAt.comp a contDiffAt_snd))).sub (hg.comp a contDiffAt_fst)
  let Q := W.comp (fderiv ℝ F (u x) - fderiv ℝ F z)
  have hQ : ‖Q‖ < 1 := (h.error_small hr he.self_of_nhds.1).trans_lt (by norm_num)
  let B := ContinuousLinearEquiv.ofUnit (Units.oneSub Q hQ)
  have hi : ((fderiv ℝ G a).comp (.inr ℝ X E)).IsInvertible := by
    have hc : HasFDerivAt (fun v => (x,v)) (ContinuousLinearMap.inr ℝ X E) (u x) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h₁ := (hd.differentiableAt hn).hasFDerivAt.comp (u x) hc
    have h₂ : HasFDerivAt (G ∘ (fun v => (x,v))) (B : E →L[ℝ] E) (u x) := by
      simp only [Function.comp_def,G,h₀,zero_apply,sub_zero]
      exact ((hasFDerivAt_id (u x)).sub (h.error_derivative _)).sub_const (g x)
    exact ⟨B,(h₁.unique h₂).symm⟩
  let v := hd.implicitFunction hn hi
  have hv : ContDiffAt ℝ ∞ v x := hd.contDiffAt_implicitFunction hn hi
  have hmem : v x ∈ ball z R := by
    rw [show v x = u x from hd.implicitFunction_apply_self hn hi,mem_ball,dist_eq_norm]
    exact hu
  have hsmall : ∀ᶠ y in 𝓝 x, ‖q y‖ * (L*R+L) < 1/2 :=
    (hq.continuousAt.norm.mul continuousAt_const).eventually
      (gt_mem_nhds (by rw [Pi.mul_apply,h₀,norm_zero,zero_mul]; norm_num))
  apply hv.congr_of_eventuallyEq
  filter_upwards [he,hsmall,hv.continuousAt.eventually (isOpen_ball.mem_nhds hmem),
    show ∀ᶠ y in 𝓝 x, G (y,v y) = G a from hd.eventually_apply_implicitFunction hn hi]
      with y hy hyq hym hy'
  apply perturbed_unique h hr hy.1 (ball_subset_closedBall hym) hyq
  have hzero : G a = 0 := sub_eq_zero.mpr he.self_of_nhds.2
  exact hy.2.trans (sub_eq_zero.mp (hy'.trans hzero)).symm

end Local
end RadiiFlow
