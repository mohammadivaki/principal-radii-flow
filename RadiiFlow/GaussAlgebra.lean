module

public import RadiiFlow.EstimatesComplete

/-! # The second variation of the product of the principal radii -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Gauss

open Estimates Estimates.Least Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic

open Pinching
variable {n : ℕ} {r : Fin n → ℝ} {M : Newton.Mat n}

private theorem spectral_det {A R U : Square n} (hu : R * U = 1)
    (hm : A * R = R * Matrix.diagonal r) :
    A.det = ∏ i, r i := by
  calc
    _ = (A * R * U).det := by rw [mul_assoc,hu,mul_one]
    _ = _ := by
      rw [hm,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm R.det,
        mul_assoc,← Matrix.det_mul,hu,Matrix.det_one,mul_one]

private theorem spectral_trace {A R U : Square n} (hu : R * U = 1)
    (hm : A * R = R * Matrix.diagonal r) :
    A.trace = ∑ i, r i := by
  calc
    _ = (A * R * U).trace := by rw [mul_assoc,hu,mul_one]
    _ = _ := by
      rw [hm,Matrix.trace_mul_cycle,mul_eq_one_comm.mp hu,one_mul,Matrix.trace_diagonal]

private theorem top_det (hs : ∀ i j, M i j = M j i) :
    matrixPk n M = (Matrix.of M).det := by
  obtain ⟨P,hP⟩ := Spectral.of_symmetric (principalFrame n 0 0 0 0 0) hs
  rw [hP.principal.matrixPk_eq,pk_top]
  obtain ⟨R,U,hU,hM⟩ := hP.principal
  exact (spectral_det hU hM).symm

private theorem product_jet (c : ℝ) (x : Fin n → ℝ) (s : Finset (Fin n)) :
    CircleJet (fun t => c * ∏ i ∈ s, (1+t*x i)) 0 (∑ i ∈ s, x i)
      ((∑ i ∈ s, x i)^2 - ∑ i ∈ s, x i ^ 2) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,mul_one,Finset.sum_empty,zero_pow (by decide : 2 ≠ 0),
      sub_zero]
    refine ⟨Eventually.of_forall fun _ => differentiableAt_const _,?_,?_⟩
    · simpa using hasDerivAt_const (0:ℝ) c
    · simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  | @insert i s hi ih =>
    have he (t : ℝ) : HasDerivAt (fun u => 1+u*x i) (x i) t := by
      simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (x i)).const_add 1)
    have hj : CircleJet (fun u => 1+u*x i) 0 (x i) 0 := by
      refine ⟨Eventually.of_forall fun _ => (he _).differentiableAt,?_,?_⟩
      · simpa using he 0
      · rw [show deriv (fun u => 1+u*x i) = fun _ => x i from funext fun _ => (he _).deriv,
          mul_zero]
        exact hasDerivAt_const _ _
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    convert hj.mul ih using 1
    · funext t
      rw [Finset.prod_insert hi,Pi.mul_apply]
      ring
    · ring

private def rescaled (r : Fin n → ℝ) (M : Newton.Mat n) : Newton.Mat n :=
  fun i j => M i j / (Real.sqrt (r i) * Real.sqrt (r j))

private theorem det_line (hr : ∀ i, 0 < r i) (hs : ∀ i j, M i j = M j i) (t : ℝ) :
    densityLine n r M t = pk n r * (1 + t • Matrix.of (rescaled r M)).det := by
  have ha (a b) : (diag r + t • M) a b = (diag r + t • M) b a := by
    simp only [Pi.add_apply,Pi.smul_apply,diag,smul_eq_mul,hs a b]
    by_cases h : a = b
    · simp [h]
    · simp [h,Ne.symm h]
  let D : Square n := Matrix.diagonal fun i => Real.sqrt (r i)
  have he : Matrix.of (diag r + t • M) = D * (1 + t • Matrix.of (rescaled r M)) * D := by
    rw [mul_add,mul_one,add_mul,mul_smul_comm,smul_mul_assoc]
    ext i j
    have hi := Real.sqrt_pos.mpr (hr i)
    have hj := Real.sqrt_pos.mpr (hr j)
    simp only [Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,D,Matrix.add_apply,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,rescaled,
      Matrix.diagonal_apply,diag]
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl,Real.mul_self_sqrt (hr i).le]
      simp only [ite_true]
      field_simp
      rw [Real.sq_sqrt (hr i).le,mul_add,mul_one,mul_div_cancel₀ _ (hr i).ne']
    · simp only [e,ite_false,zero_mul,zero_add]
      field_simp
  have hd : D.det * D.det = pk n r := by
    rw [← Matrix.det_mul]
    unfold D
    rw [Matrix.diagonal_mul_diagonal,Matrix.det_diagonal,pk_top]
    exact Finset.prod_congr rfl fun i _ => Real.mul_self_sqrt (hr i).le
  rw [densityLine,top_det ha,he,Matrix.det_mul,Matrix.det_mul,← hd]
  ring


private theorem relative_jet (hr : ∀ i, 0 < r i) (hs : ∀ i j, M i j = M j i) :
    CircleJet (densityLine n r M) 0 (∑ i, M i i / r i)
      ((∑ i, M i i / r i)^2 - ∑ i, (∑ j, (M i j)^2 / r j) / r i) := by
  let N := rescaled r M
  have hn (i j) : N i j = N j i := by
    simp only [N,rescaled,hs i j,mul_comm (Real.sqrt (r i))]
  obtain ⟨P,hP⟩ := Spectral.of_symmetric (principalFrame n 0 0 0 0 0) hn
  obtain ⟨R,U,hU,hM⟩ := hP.principal
  have he : densityLine n r M = fun t => pk n r * ∏ i, (1+t*P.κ i) := by
    funext t
    rw [det_line hr hs]
    congr 1
    apply spectral_det hU
    change (1 + t • Matrix.of N) * R = _
    rw [add_mul,one_mul,smul_mul_assoc,hM,← mul_smul_comm,
      ← Matrix.diagonal_smul]
    conv_lhs => lhs; rw [← mul_one R]
    rw [← mul_add]
    conv_lhs => rhs; lhs; rw [Matrix.diagonal_one.symm]
    rw [Matrix.diagonal_add]
    rfl
  have h₁ : ∑ i, M i i / r i = ∑ i, P.κ i := by
    rw [← spectral_trace hU hM,Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    change M i i / r i = N i i
    rw [show N i i = M i i / (Real.sqrt (r i) * Real.sqrt (r i)) from rfl,
      Real.mul_self_sqrt (hr i).le]
  have h₂ : ∑ i, (∑ j, (M i j)^2 / r j) / r i = ∑ i, (P.κ i)^2 := by
    have hh : Matrix.of N * Matrix.of N * R = R * Matrix.diagonal (fun i => (P.κ i)^2) := by
      rw [mul_assoc,hM,← mul_assoc,hM,mul_assoc,Matrix.diagonal_mul_diagonal]
      simp only [sq]
    rw [← spectral_trace hU hh,Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (Matrix.of N * Matrix.of N) i i
    rw [Matrix.mul_apply,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = N i j * N j i
    rw [← hn i j,← sq,show N i j = M i j / (Real.sqrt (r i) * Real.sqrt (r j)) from rfl,
      div_pow,mul_pow,Real.sq_sqrt (hr i).le,Real.sq_sqrt (hr j).le,div_div,
      mul_comm (r i)]
  rw [he,h₁,h₂]
  exact product_jet _ _ _

theorem top_second (hr : ∀ i, 0 < r i) (hs : ∀ i j, M i j = M j i) :
    densitySecond n r M = densityFirst n r M ^ 2 - ∑ i, (∑ j, (M i j)^2 / r j) / r i := by
  have hp := pk_pos (le_refl n) hr
  have hj := relative_jet hr hs
  have ht := densityLine_jet hp M
  have hn : densityLine n r M 0 ≠ 0 := by rw [densityLine_zero]; exact hp.ne'
  rw [mul_left_cancel₀ hn (ht.first.unique hj.first)]
  exact mul_left_cancel₀ hn (ht.second.unique hj.second)

theorem top_first (hr : ∀ i, 0 < r i) (v : Fin n → ℝ) :
    linearRatio n r v = ∑ i, v i / r i := by
  have hp := pk_pos (le_refl n) hr
  have hs (i j) : diag v i j = diag v j i := by
    by_cases h : i = j
    · simp [h]
    · simp [diag,h,Ne.symm h]
  have hj := relative_jet hr hs
  have ht := densityLine_jet hp (diag v)
  have hn : densityLine n r (diag v) 0 ≠ 0 := by rw [densityLine_zero]; exact hp.ne'
  have hd : Newton.diagonal (diag v) = v := by ext i; simp [Newton.diagonal,diag]
  simpa only [linearRatio,densityFirst,hd,diag,ite_true] using
    mul_left_cancel₀ hn (ht.first.unique hj.first)

end RadiiFlow.Gauss

