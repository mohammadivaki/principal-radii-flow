module

public import RadiiFlow.EstimatesParallel

/-! # The spatial derivatives of ρ²/2 in Lemma 2.3 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Spatial

open Spherical.Newton Homotopy
variable {n : ℕ} (u : Directions n) (e : Basis u) (j i : Fin n) (t : ℝ)
  (B : WeakLimit.Support (Ambient n) n)

def transported (B : WeakLimit.Support (Ambient n) n) : Basis (point u e j t) :=
  let _ : Nonempty (Fin n) := ⟨j⟩
  OrthonormalBasis.mk (orthonormal u e j t)
    ((orthonormal u e j t).linearIndependent.span_eq_top_of_card_eq_finrank
      (Module.finrank_eq_card_basis (basis B (point u e j t)).toBasis).symm).ge

theorem velocity : HasDerivAt (fun s => (point u e j s).val) (vector u e j j t) t := by
  simpa only [point,circle,axis,vector,ite_true] using!
    (((hasDerivAt_cos t).smul_const u.val).add ((hasDerivAt_sin t).smul_const (dir u e j)))

theorem parallel : HasDerivAt (vector u e j i)
    (if i = j then -(point u e j t).val else 0) t := by
  unfold vector
  by_cases h : i = j
  · subst i
    simp only [ite_true]
    apply (((hasDerivAt_sin t).neg.smul_const u.val).add
      ((hasDerivAt_cos t).smul_const (dir u e j))).congr_deriv
    simp [point,circle,axis,add_comm]
  · simpa [h] using! (hasDerivAt_const t (dir u e i))

def slopeAt (s : ℝ) :=
  fderiv ℝ B.s (point u e j s).val (vector u e j i s)

theorem slope_zero : slopeAt u e j i B 0 = component B.s u e i := by
  simp [slopeAt,component,dir]

theorem support_first :
    HasDerivAt (fun s => B.s (point u e j s).val) (slopeAt u e j j B t) t :=
  ((B.smooth _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (velocity u e j t)

set_option maxHeartbeats 900000 in
theorem slope_derivative :
    HasDerivAt (slopeAt u e j i B)
      (matrixPath B u e j t i j - (if i=j then B.s (point u e j t).val else 0)) t := by
  have hd := (B.smooth (point u e j t)).fderiv_right (m:=∞) (by simp)
  have he := ((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (velocity u e j t)).clm_apply (parallel u e j i t)
  have hdot : ⟪vector u e j i t,vector u e j j t⟫ = if i=j then 1 else 0 :=
    (orthonormal_iff_ite.mp (orthonormal u e j t)) i j
  apply he.congr_deriv
  simp only [Function.comp_apply,matrixPath,form,hdot]
  by_cases h : i = j <;> simp [h]
  ring

def distancePath (s : ℝ) :=
  (B.s (point u e j s).val ^ 2 + ∑ i, slopeAt u e j i B s ^ 2) / 2

def distanceSlope (s : ℝ) :=
  ∑ i, slopeAt u e j i B s * matrixPath B u e j s i j

theorem distance_first : HasDerivAt (distancePath u e j B) (distanceSlope u e j B t) t := by
  have hh := (support_first u e j t B).pow 2
  have hs := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (slope_derivative u e j i t B).pow 2
  apply ((hh.add hs).div_const 2).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_sub,mul_ite,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,distanceSlope,
    mul_assoc,← Finset.mul_sum]
  ring

def Principal : Prop := ∀ i j, form B.s u.val (dir u e i) (dir u e j) = diag (B.radii u) i j

theorem matrix_initial (hp : Principal u e B) :
    matrixPath B u e j 0 = diag (B.radii u) := by
  funext a b
  simp only [matrixPath,point_zero,vector_zero,hp a b]

theorem distance_slope_zero (hp : Principal u e B) :
    distanceSlope u e j B 0 = component B.s u e j * B.radii u j := by
  simp [distanceSlope,slope_zero,matrix_initial u e j B hp,diag,mul_ite]

theorem distance_second (hp : Principal u e B) :
    HasDerivAt (distanceSlope u e j B)
      (B.radii u j * (B.radii u j - B.s u.val) +
        ∑ i, component B.s u e i * tensorPath B u e j i j) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (slope_derivative u e j i 0 B).mul (entry_deriv u e j i B j)
  apply h.congr_deriv
  simp only [point_zero,slope_zero,matrix_initial u e j B hp,Finset.sum_add_distrib]
  congr 1
  simp [diag,mul_comm]

end RadiiFlow.Estimates.Spatial
