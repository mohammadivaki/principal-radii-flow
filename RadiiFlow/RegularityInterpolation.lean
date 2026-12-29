module

public import RadiiFlow.RegularitySpatial

/-! # Time estimates for the first two spatial derivatives

Take a first difference of the solution on a segment of length proportional
to the parabolic distance. For its gradient use a segment of length
proportional to the square root of that distance.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation

namespace RadiiFlow.Regularity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {x : X} {d r A B D : ℝ}

theorem secant_bound (hr : 0 < r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℝ f y)
    (hg : ∀ y ∈ closedBall x r, DifferentiableAt ℝ g y)
    (hval : ∀ y ∈ closedBall x r, ‖f y - g y‖ ≤ A)
    (hf' : ∀ y ∈ closedBall x r, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B)
    (hg' : ∀ y ∈ closedBall x r, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ B) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ 2*B + 2*A / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + r • v
  have he : y - x = r • v := add_sub_cancel_left x _
  have hn : ‖y - x‖ = r := by rw [he,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  have hy : y ∈ closedBall x r := mem_closedBall.mpr (by rw [dist_eq_norm,hn])
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have h₁ := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le' hf hf' hx hy
  have h₂ := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le' hg hg' hx hy
  have h₃ : ‖(fderiv ℝ f x - fderiv ℝ g x) (y-x)‖ ≤ 2*A + 2*(B*r) := by
    have eq : (fderiv ℝ f x - fderiv ℝ g x) (y-x) = ((f y - g y) - (f x - g x)) -
        ((f y - f x - fderiv ℝ f x (y-x)) - (g y - g x - fderiv ℝ g x (y-x))) := by
      change fderiv ℝ f x (y-x) - fderiv ℝ g x (y-x) = _
      abel
    rw [eq, two_mul,two_mul]
    rw [hn] at h₁ h₂
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hval y hy) (hval x hx)))
      ((norm_sub_le _ _).trans (add_le_add h₁ h₂)))
  rw [he,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h₃
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [mul_add,mul_div_cancel₀ _ hr.ne']
  linarith

variable {n : ℕ} {a b C α : ℝ} {w : Ambient n}

def middle (n : ℕ) := {x : Ambient n | ‖x‖ ∈ Icc (15/16 : ℝ) (17/16)}
def neighborhood (n : ℕ) := {x : Ambient n | ‖x‖ ∈ Ioo (31/32 : ℝ) (33/32)}

theorem neighborhood_open (n : ℕ) : IsOpen (neighborhood n) := isOpen_Ioo.preimage continuous_norm

theorem sphere_sub (n : ℕ) : sphere (0 : Ambient n) 1 ⊆ neighborhood n := by
  intro x hx
  have hn : ‖x‖ = 1 := by simpa using hx
  simp only [neighborhood,mem_ofPred,mem_Ioo,hn]
  norm_num

theorem to_middle (hw : w ∈ neighborhood n) : closedBall w (1/32) ⊆ middle n := by
  intro y hy
  have he : |‖y‖ - ‖w‖| ≤ 1/32 := (abs_norm_sub_norm_le y w).trans
    (by rw [← dist_eq_norm]; exact mem_closedBall.mp hy)
  have hw' : ‖w‖ ∈ Ioo (31/32:ℝ) (33/32) := hw
  exact ⟨by linarith [(abs_le.mp he).1,hw'.1],by linarith [(abs_le.mp he).2,hw'.2]⟩

theorem to_collar (hw : w ∈ middle n) : closedBall w (1/32) ⊆ collar n := by
  intro y hy
  have he : |‖y‖ - ‖w‖| ≤ 1/32 := (abs_norm_sub_norm_le y w).trans
    (by rw [← dist_eq_norm]; exact mem_closedBall.mp hy)
  have hw' : ‖w‖ ∈ Icc (15/16:ℝ) (17/16) := hw
  exact ⟨by linarith [(abs_le.mp he).1,hw'.1],by linarith [(abs_le.mp he).2,hw'.2]⟩

theorem middle_sub (n : ℕ) : middle n ⊆ collar n :=
  fun _ h => to_collar h (mem_closedBall_self (by norm_num))

theorem neighborhood_sub (n : ℕ) : neighborhood n ⊆ middle n :=
  fun _ h => to_middle h (mem_closedBall_self (by norm_num))

theorem collar_tube (n : ℕ) : collar n ⊆ tube n := (collar_sub n).trans (strip_sub n)

variable {v q : Ambient n → ℝ}

def twice (f : X → Y) := fderiv ℝ (fderiv ℝ f)

theorem local_lip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Ambient n → Y} (hw : w ∈ middle n)
    (hf : ∀ x ∈ collar n, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ collar n, ‖fderiv ℝ f x‖ ≤ B) {x : Ambient n}
    (hx : x ∈ closedBall w (1/32)) : ‖f x - f w‖ ≤ B * dist x w := by
  rw [dist_eq_norm]
  exact (convex_closedBall w (1/32)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => hf y (to_collar hw hy)) (fun y hy => hb y (to_collar hw hy))
    (mem_closedBall_self (by norm_num)) hx

theorem diff_gradient (hw : w ∈ middle n) (hd : d ∈ Ioc (0:ℝ) 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hv : ∀ x ∈ collar n, ContDiffAt ℝ ∞ v x) (hq : ∀ x ∈ collar n, ContDiffAt ℝ ∞ q x)
    (hv' : ∀ x ∈ collar n, ‖twice v x‖ ≤ B) (hq' : ∀ x ∈ collar n, ‖twice q x‖ ≤ B)
    (he : ∀ x ∈ collar n, ‖v x - q x‖ ≤ A * d^2) :
    ‖fderiv ℝ v w - fderiv ℝ q w‖ ≤ (2*B+64*A) * d := by
  have hd' := hd.1
  have hi := closedBall_subset_closedBall (x := w) (show d/32 ≤ 1/32 by linarith [hd.2])
  have hs := hi.trans (to_collar hw)
  have hl {f : Ambient n → ℝ} (hf : ∀ x ∈ collar n, ContDiffAt ℝ ∞ f x)
      (hm : ∀ x ∈ collar n, ‖twice f x‖ ≤ B) (y) (hy : y ∈ closedBall w (d/32)) :
      ‖fderiv ℝ f y - fderiv ℝ f w‖ ≤ B * d :=
    (local_lip (f := fderiv ℝ f) hw (fun x hx =>
      ((hf x hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) hm (hi hy)).trans
        (mul_le_mul_of_nonneg_left ((mem_closedBall.mp hy).trans (by linarith)) hb)
  refine (secant_bound (r := d/32) (by positivity) (by positivity) (by positivity)
    (fun x hx => (hv _ (hs hx)).differentiableAt (by simp))
    (fun x hx => (hq _ (hs hx)).differentiableAt (by simp))
    (fun x hx => he _ (hs hx)) (hl hv hv') (hl hq hq')).trans ?_
  field_simp
  nlinarith

theorem diff_twice (hw : w ∈ neighborhood n) (hd : d ∈ Ioc (0:ℝ) 1) (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : 0 ≤ A) (hD : 0 ≤ D)
    (hv : ∀ x ∈ collar n, ContDiffAt ℝ ∞ v x) (hq : ∀ x ∈ collar n, ContDiffAt ℝ ∞ q x)
    (hv' : ∀ x ∈ collar n, ∀ y ∈ collar n, ‖twice v x - twice v y‖ ≤ D * dist x y ^ α)
    (hq' : ∀ x ∈ collar n, ∀ y ∈ collar n, ‖twice q x - twice q y‖ ≤ D * dist x y ^ α)
    (he : ∀ x ∈ middle n, ‖fderiv ℝ v x - fderiv ℝ q x‖ ≤ A * d) :
    ‖twice v w - twice q w‖ ≤ (2*D+64*A) * d ^ (α/2) := by
  have hd' := hd.1
  have ht := Real.sqrt_pos.mpr hd'
  have ht' := Real.sqrt_le_one.mpr hd.2
  have hi := closedBall_subset_closedBall (x := w) (show √d/32 ≤ 1/32 by linarith)
  have hs := hi.trans (to_middle hw)
  have hw' := middle_sub n (neighborhood_sub n hw)
  have hpow : √d ^ α = d ^ (α/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hd'.le]
    congr 1
    ring
  have hl {f : Ambient n → ℝ}
      (hm : ∀ x ∈ collar n, ∀ y ∈ collar n, ‖twice f x - twice f y‖ ≤ D * dist x y ^ α)
      (y) (hy : y ∈ closedBall w (√d/32)) : ‖twice f y - twice f w‖ ≤ D * d ^ (α/2) := by
    rw [← hpow]
    exact (hm _ (middle_sub n (hs hy)) _ hw').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg ((mem_closedBall.mp hy).trans (by linarith)) hα.1.le) hD)
  have hdif {f : Ambient n → ℝ} (hf : ∀ x ∈ collar n, ContDiffAt ℝ ∞ f x)
      (y) (hy : y ∈ closedBall w (√d/32)) : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf _ (middle_sub n (hs hy))).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  refine (secant_bound (r := √d/32) (by positivity) (by positivity) (by positivity)
    (hdif hv) (hdif hq) (fun x hx => he _ (hs hx)) (hl hv') (hl hq')).trans ?_
  have hle : √d ≤ d ^ (α/2) := by
    rw [← hpow]
    exact Real.self_le_rpow_of_le_one ht.le ht' hα.2.le
  have heq : 2 * (A*d) / (√d/32) = 64*A*√d := by
    rw [div_eq_iff (by positivity)]
    nlinarith [congrArg (fun z : ℝ => A*z) (Real.sq_sqrt hd'.le)]
  rw [heq,add_mul,mul_assoc]
  linarith [mul_le_mul_of_nonneg_left hle ha]

end RadiiFlow.Regularity
