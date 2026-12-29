module

public import RadiiFlow.Basic
public import RadiiFlow.Estimates
public import ChristoffelMinkowski.NewtonInequality
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The trace estimate in Lemma 2.5 and the contraction bound (2.5) -/

@[expose] public section
noncomputable section

open Finset ChristoffelMinkowski ChristoffelMinkowski.NewtonInequality

namespace RadiiFlow.Estimates

variable {n j : ℕ} {r : Fin n → ℝ}

/-- The quotient of the derivative of σⱼ in direction v by σⱼ. -/
def linearRatio (j : ℕ) (r v : Fin n → ℝ) :=
  fderiv ℝ (pk j) r v / pk j r

/-- Concavity at the constant vector with the same σⱼ. -/
theorem trace_bound (hj : 0 < j) (hjn : j ≤ n) (hr : ∀ i, 0 < r i) :
    (j : ℝ) ≤ linearRatio j r 1 * sigma j r ^ (1 / (j:ℝ)) := by
  let a := sigma j r ^ (1 / (j:ℝ))
  have hs := sigma_pos hjn hr
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  have hp := pk_pos hjn hr
  have hC : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have he : pk j r = pk j (a • (1 : Fin n → ℝ)) := by
    change pk j r = pk j (fun _ : Fin n => a * 1)
    simp only [mul_one, pk_const, a, one_div, Real.rpow_inv_natCast_pow hs.le hj.ne']
    rw [sigma,mul_div_cancel₀ _ hC.ne']
  have hv (i : Fin n) : 0 < (a • (1 : Fin n → ℝ)) i := by simpa using ha
  have h := supporting hj hjn hr hv he
  have hg := (gap_nonneg (hj.trans_le hjn) hr hv).1
  rw [map_smul,smul_eq_mul] at h
  change (j : ℝ) ≤ fderiv ℝ (pk j) r 1 / pk j r * a
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [h,mul_nonneg hg hp.le]

theorem square_derivative (j : ℕ) (r : Fin n → ℝ) :
    fderiv ℝ (pk j) r (fun i => (r i)^2) =
      ∑ S ∈ univ.powersetCard j, (∏ i ∈ S, r i) * (∑ i ∈ S, r i) := by
  let v : Fin n → ℝ := fun i => (r i)^2
  have h (S : Finset (Fin n)) :
      HasDerivAt (fun t : ℝ => ∏ i ∈ S, (r + t • v) i)
        ((∏ i ∈ S, r i) * (∑ i ∈ S, r i)) 0 := by
    have h' (i) : HasDerivAt (fun t : ℝ => (r + t • v) i) (v i) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (r i)
    apply (HasDerivAt.fun_finsetProd (u:=S) (f:=fun i (t : ℝ) => (r + t • v) i)
      (f':=v) (fun i _ => h' i)).congr_deriv
    simp only [zero_smul, add_zero, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    conv_rhs => rw [← mul_prod_erase _ r hi]
    unfold v
    ring
  have hd : HasDerivAt (fun t : ℝ => pk j (r + t • v)) (fderiv ℝ (pk j) r v) 0 :=
    (differentiable_pk j r).hasFDerivAt.hasLineDerivAt v
  exact hd.unique (HasDerivAt.fun_sum (u:=univ.powersetCard j) fun S _ => h S)

/-- Equation (2.5), with the derivative evaluated in direction diag(λᵢ²).
Apply the arithmetic-geometric mean inequality to each monomial and then
Jensen's inequality to the normalized sum. -/
theorem eq_2_5 (hj : 0 < j) (hjn : j ≤ n) (hr : ∀ i, 0 < r i) :
    (j:ℝ) * sigma j r ^ (1 + 1/(j:ℝ)) ≤
      fderiv ℝ (pk j) r (fun i => (r i)^2) / (n.choose j : ℝ) := by
  let A := (univ : Finset (Fin n)).powersetCard j
  let P (S : Finset (Fin n)) := ∏ i ∈ S, r i
  let q := 1 + 1/(j:ℝ)
  let N := (n.choose j : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hP (S) : 0 < P S := prod_pos fun i _ => hr i
  have hcard : (A.card : ℝ) = N := by simp [A,N]
  have hw : ∑ _S ∈ A, N⁻¹ = 1 := by rw [sum_const,nsmul_eq_mul,hcard,mul_inv_cancel₀ hN.ne']
  have hJ := (convexOn_rpow (show 1 ≤ q by unfold q; exact le_add_of_nonneg_right (by positivity))).map_sum_le
    (fun _ _ => inv_nonneg.mpr hN.le) hw
    (fun S _ => show P S ∈ Set.Ici 0 from (hP S).le)
  simp only [smul_eq_mul,← mul_sum] at hJ
  have hsm (S : Finset (Fin n)) (hS : S ∈ A) :
      (j:ℝ) * P S ^ q ≤ P S * (∑ i ∈ S, r i) := by
    have hcard' := (mem_powersetCard.mp hS).2
    have hgm := Real.geom_mean_le_arith_mean S (fun _ => 1) r (fun _ _ => zero_le_one)
      (by simpa [hcard'] using hj') (fun i _ => (hr i).le)
    simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, hcard'] at hgm
    unfold q
    rw [Real.rpow_add (hP S),Real.rpow_one,one_div]
    have hineq : P S ^ (j:ℝ)⁻¹ * j ≤ ∑ i ∈ S, r i := (le_div_iff₀ hj').mp hgm
    linarith only [mul_le_mul_of_nonneg_left hineq (hP S).le]
  rw [square_derivative]
  change (j:ℝ) * ((∑ S ∈ A, P S) / N) ^ q ≤
    (∑ S ∈ A, P S * (∑ i ∈ S, r i)) / N
  rw [div_eq_inv_mul,div_eq_inv_mul]
  refine (mul_le_mul_of_nonneg_left hJ hj'.le).trans ?_
  rw [mul_left_comm _ N⁻¹, mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum hsm) (inv_nonneg.mpr hN.le)

theorem eq_2_5_ratio (hj : 0 < j) (hjn : j ≤ n) (hr : ∀ i, 0 < r i) :
    (j:ℝ) * sigma j r ^ (1 / (j:ℝ)) ≤ linearRatio j r (fun i => (r i)^2) := by
  have he := eq_2_5 hj hjn hr
  rw [Real.rpow_add (sigma_pos hjn hr),Real.rpow_one] at he
  have hN : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  rw [le_div_iff₀ hN] at he
  unfold linearRatio
  rw [le_div_iff₀ (pk_pos hjn hr)]
  have hid : sigma j r * (n.choose j : ℝ) = pk j r := div_mul_cancel₀ _ hN.ne'
  rw [← hid]
  linarith only [he]

end RadiiFlow.Estimates
