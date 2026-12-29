module

public import RadiiFlow.EstimatesAlignment

/-! # The spatial input for the gradient test -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Spatial

open Spherical.Newton Homotopy
variable {n : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (e : Basis u) (i j : Fin n) {z : ℝ → Spherical.Space n} {t : ℝ}

theorem flip : tensorPath B u e j i j = tensorPath B u e i j j := by
  have he : (fun s => matrixPath B u e j s i j) = fun s => matrixPath B u e j s j i := by
    funext s
    unfold matrixPath form
    rw [real_inner_comm (vector u e j i s),
      (B.smooth (point u e j s)).isSymmSndFDerivAt (by simp)]
  have h := (entry_deriv u e j i B j).deriv.symm
  rw [he,(entry_deriv u e j j B i).deriv] at h
  exact h.trans (codazzi (B.smooth u) _ _).symm

def normalized (l : Fin n) := B.radii u l / B.s u.val

def distanceHessian (m : ℝ) (l : Fin n) :=
  B.radii u l * (B.radii u l - B.s u.val) +
    B.s u.val * m * tensorPath B u e i l l

theorem support_jet (hb : B.s = extSupport (z t)) (hp : Principal u e B)
    (ha : ∀ l, component B.s u e l = Estimates.axis i (Parabolic.supp z t u * gradients z (t,u)) l) :
    DirectionsAt (point u e) u (Parabolic.supp z t)
      (Estimates.axis i (Parabolic.supp z t u * gradients z (t,u)))
      (fun l => Parabolic.supp z t u * (normalized u B l - 1)) := by
  intro l
  have he (v : Directions n) : B.s v.val = Parabolic.supp z t v := by rw [hb]; exact extend_dir _ _
  refine ⟨point_zero u e l,slopeAt u e l l B,(slope_zero u e l l B).trans (ha l),?_,?_⟩
  · filter_upwards with s
    simp_rw [← he]
    exact support_first u e l s B
  · apply (slope_derivative u e l l 0 B).congr_deriv
    simp only [matrix_initial u e l B hp,diag,ite_true,point_zero,← he u,normalized,mul_sub,
      mul_div_cancel₀ _ (B.positive u).ne',mul_one]

theorem distance_jet (hb : B.s = extSupport (z t)) (hh : ∀ v, 0 < Parabolic.supp z t v)
    (hp : Principal u e B)
    (ha : ∀ l, component B.s u e l = Estimates.axis i (Parabolic.supp z t u * gradients z (t,u)) l) :
    DirectionsAt (point u e) u (fun x => halfSquare (Parabolic.supp z) (gradients z) (t,x))
      (Estimates.axis i (Parabolic.supp z t u ^ 2 * normalized u B i * gradients z (t,u)))
      (distanceHessian u B e i (gradients z (t,u))) := by
  intro l
  have he : B.s u.val = Parabolic.supp z t u := by rw [hb]; exact extend_dir _ _
  refine ⟨point_zero u e l,distanceSlope u e l B,?_,?_,?_⟩
  · rw [distance_slope_zero u e l B hp,ha]
    by_cases h : l = i
    · simp [Estimates.axis,h,normalized,he]
      have h₀ := hh u
      field_simp
    · simp [Estimates.axis,h]
  · filter_upwards with s
    rw [distance_path u B e l hb hh]
    exact distance_first u e l s B
  · apply (distance_second u e l B hp).congr_deriv
    simp only [distanceHessian,ha,Estimates.axis]
    rw [Finset.sum_eq_single i,Pi.single_eq_same,flip,he]
    · intro a _ hne
      simp [hne]
    · simp

theorem density_prime (k : ℕ) (hp : Principal u e B) :
    HasDerivAt (fun s => sigma (k+1) (B.radii (point u e i s)))
      (fderiv ℝ (pk (k+1)) (B.radii u) (Newton.diagonal (tensorPath B u e i)) /
        (n.choose (k+1) : ℝ)) 0 := by
  have hm := matrix_initial u e i B hp
  have hd (a b) := entry_deriv u e i a B b
  have h := Newton.scalar_deriv hm hd k (Newton.tensor_deriv hm hd k)
  apply (h.div_const (n.choose (k+1):ℝ)).congr_of_eventuallyEq
  filter_upwards with s
  rw [sigma,← (matrix_principal u e i B s).matrixPk_eq]
  rfl

theorem ratio_scale (k : ℕ) {h : ℝ} (hh : 0 < h) (r v : Fin n → ℝ) :
    linearRatio k r v = h * linearRatio k (fun l => h*r l) v := by
  let R (l) := h * r l
  have hd : HasDerivAt (fun s : ℝ => pk k (r + s • v)) (fderiv ℝ (pk k) r v) 0 :=
    (differentiable_pk _ r).hasFDerivAt.hasLineDerivAt _
  have he : HasDerivAt (fun s : ℝ => pk k (R + s • (h • v)))
      (fderiv ℝ (pk k) R (h • v)) 0 :=
    (differentiable_pk _ R).hasFDerivAt.hasLineDerivAt _
  have heq : (fun s : ℝ => h^k * pk k (r + s • v)) =
      (fun s : ℝ => pk k (R + s • (h • v))) := by
    funext s
    rw [← pk_scale]
    congr 1
    funext l
    simp [R]
    ring
  have hh' := hd.const_mul (h^k)
  rw [heq] at hh'
  have he' := hh'.unique he
  rw [map_smul,smul_eq_mul] at he'
  unfold linearRatio
  rw [pk_scale,← mul_div_assoc,← he',mul_div_mul_left _ _ (pow_ne_zero _ hh.ne')]

theorem normalized_mul (i : Fin n) : B.s u.val * normalized u B i = B.radii u i :=
  mul_div_cancel₀ _ (B.positive u).ne'

theorem positive_normalized (hs : B.Strict) (i : Fin n) : 0 < normalized u B i :=
  div_pos (hs u i) (B.positive u)

theorem contract_distance {k : ℕ} (hk : k+1 ≤ n) (hs : B.Strict) (m : ℝ) :
    linearRatio (k+1) (normalized u B) (distanceHessian u B e i m) =
      B.s u.val ^ 2 * (linearRatio (k+1) (normalized u B) (fun l => normalized u B l ^ 2) -
        ((k+1:ℕ):ℝ) + m * linearRatio (k+1) (B.radii u) (Newton.diagonal (tensorPath B u e i))) := by
  let h := B.s u.val
  let r := normalized u B
  let U := Newton.diagonal (tensorPath B u e i)
  have he : (fun l => h*r l) = B.radii u := funext (normalized_mul u B)
  have ha := ratio_scale (k+1) (B.positive u) (normalized u B) U
  rw [he] at ha
  have hw : distanceHessian u B e i m =
      h^2 • ((fun l => r l ^ 2) - r) + (h*m) • U := by
    funext l
    simp only [distanceHessian,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,U,
      Newton.diagonal]
    change B.radii u l * (B.radii u l-h) + h*m*_ = _
    rw [← congrFun he l]
    ring
  have hb : linearRatio (k+1) r r = ((k+1:ℕ):ℝ) :=
    normalized_euler hk (positive_normalized u B hs)
  rw [hw,← hb]
  change linearRatio (k+1) r _ = h^2 * (_ - _ + m * linearRatio (k+1) (B.radii u) U)
  have hlin (v w : Fin n → ℝ) :
      linearRatio (k+1) r (v+w) = linearRatio (k+1) r v + linearRatio (k+1) r w := by
    simp only [linearRatio,map_add,add_div]
  have hsub (v w : Fin n → ℝ) :
      linearRatio (k+1) r (v-w) = linearRatio (k+1) r v - linearRatio (k+1) r w := by
    simp only [linearRatio,map_sub,sub_div]
  rw [hlin,linearRatio_mul,linearRatio_mul,hsub,ha]
  unfold h r
  ring

end RadiiFlow.Estimates.Spatial
