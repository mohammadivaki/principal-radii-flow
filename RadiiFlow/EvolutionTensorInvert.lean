module

public import RadiiFlow.EvolutionTensorSpeed

/-! # The derivative of the inverse at a positive diagonal matrix -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}


section Summation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (v w : E) {f : E → Fin n → ℝ}

def sumAll (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, ContinuousLinearMap.proj i

@[simp] theorem sumAll_apply (a : Fin n → ℝ) : sumAll n a = ∑ i, a i := by
  simp [sumAll]

theorem d_sum (hf : ContDiffAt ℝ ∞ f x) :
    d (fun y => ∑ i, f y i) x v = ∑ i, d (fun y => f y i) x v := by
  have he := d_proj v (hf.differentiableAt (by simp)) (sumAll n)
  simp only [sumAll_apply] at he
  rw [he]
  exact Finset.sum_congr rfl fun i _ =>
    (d_proj v (hf.differentiableAt (by simp)) (ContinuousLinearMap.proj i :
      (Fin n → ℝ) →L[ℝ] ℝ)).symm

theorem dd_sum (hf : ContDiffAt ℝ ∞ f x) :
    dd (fun y => ∑ i, f y i) x v w = ∑ i, dd (fun y => f y i) x v w := by
  have he := dd_proj v w hf (sumAll n)
  simp only [sumAll_apply] at he
  rw [he]
  exact Finset.sum_congr rfl fun i _ =>
    (dd_proj v w hf (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).symm

end Summation

open Matrix

def inverse (A : Newton.Mat n) : Newton.Mat n := fun i j => ((Matrix.of A)⁻¹ : GuanMa.Inverse.Sq n) i j

variable {r : Fin n → ℝ} {M : Newton.Mat n}

theorem det_c {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → GuanMa.Inverse.Sq n} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

theorem det_nonzero (hr : ∀ i, 0 < r i) : (Matrix.of (Newton.diag r)).det ≠ 0 := by
  have he : Matrix.of (Newton.diag r) = Matrix.diagonal r := by
    ext i j
    rw [Matrix.of_apply,Matrix.diagonal_apply]
    rfl
  rw [he,det_diagonal]
  exact (Finset.prod_pos fun i _ => hr i).ne'

theorem inverse_initial (hr : ∀ i, 0 < r i) :
    inverse (Newton.diag r) = Newton.diag r⁻¹ := by
  have he (v : Fin n → ℝ) : Matrix.of (Newton.diag v) = Matrix.diagonal v := by
    ext i j
    rw [Matrix.of_apply,Matrix.diagonal_apply]
    rfl
  suffices hh : (Matrix.of (Newton.diag r))⁻¹ = Matrix.of (Newton.diag r⁻¹) by
    funext a b
    rw [inverse,hh,Matrix.of_apply]
  rw [he,he]
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simpa only [Pi.inv_apply, mul_inv_cancel₀ (hr _).ne'] using
    (diagonal_one (n := Fin n) (α := ℝ))

theorem inverse_c (hr : ∀ i, 0 < r i) : ContDiffAt ℝ ∞ inverse (Newton.diag r) := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  have hd : ContDiffAt ℝ ∞ (fun y : Newton.Mat n => (Matrix.of y).det) (Newton.diag r) :=
    det_c (A:=fun y => Matrix.of y) fun a b => (entry a b).contDiff.contDiffAt
  simp only [inverse,Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (hd.inv (det_nonzero hr)).mul (det_c ?_)
  intro p q
  simp only [Matrix.updateRow_apply]
  by_cases hp : p = j
  · simp only [hp,ite_true]; exact contDiffAt_const
  · simp only [ite_eq_right hp]; exact (entry p q).contDiff.contDiffAt

section MatrixFunction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {A : E → Newton.Mat n} (v : E) (i j : Fin n)

theorem inverse_comp (ha : ContDiffAt ℝ ∞ A x) (hr : ∀ i, 0 < r i) (h₀ : A x = Newton.diag r) :
    ContDiffAt ℝ ∞ (inverse ∘ A) x := by
  have hc : ContDiffAt ℝ ∞ inverse (A x) := h₀.symm ▸ inverse_c hr
  exact hc.comp x ha

theorem product_c (ha : ContDiffAt ℝ ∞ A x) (hr : ∀ i, 0 < r i) (h₀ : A x = Newton.diag r) :
    ContDiffAt ℝ ∞ (fun y a => A y i a * (inverse ∘ A) y a j) x :=
  contDiffAt_pi.mpr fun a => ((entry i a).contDiff.contDiffAt.comp _ ha).mul
    ((entry a j).contDiff.contDiffAt.comp _ (inverse_comp ha hr h₀))

theorem product_eq (ha : ContDiffAt ℝ ∞ A x) (hr : ∀ i, 0 < r i) (h₀ : A x = Newton.diag r) :
    (fun y => ∑ a, A y i a * (inverse ∘ A) y a j) =ᶠ[𝓝 x]
      fun _ => (1 : GuanMa.Inverse.Sq n) i j := by
  have hn : (Matrix.of (A x)).det ≠ 0 := h₀.symm ▸ det_nonzero hr
  have hd : ContDiffAt ℝ ∞ (fun y => (Matrix.of (A y)).det) x :=
    det_c (A:=fun y => Matrix.of (A y)) fun a b =>
      (entry a b).contDiff.contDiffAt.comp _ ha
  filter_upwards [hd.continuousAt.eventually_ne hn] with y hy
  have h := Matrix.mul_nonsing_inv (Matrix.of (A y)) (isUnit_iff_ne_zero.mpr hy)
  have he := congrArg (fun U : GuanMa.Inverse.Sq n => U i j) h
  rw [Matrix.mul_apply] at he
  exact he

theorem d_inverse (ha : ContDiffAt ℝ ∞ A x) (hr : ∀ i, 0 < r i) (h₀ : A x = Newton.diag r) :
    d (inverse ∘ A) x v i j = -d A x v i j / (r i * r j) := by
  have hu := inverse_comp ha hr h₀
  have he (a) : d (fun y => A y i a * (inverse ∘ A) y a j) x v =
      d A x v i a * (inverse ∘ A) x a j + A x i a * d (inverse ∘ A) x v a j := by
    rw [d_mul v ((contDiffAt_pi.mp (contDiffAt_pi.mp ha i) a).differentiableAt (by simp))
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hu a) j).differentiableAt (by simp)),
      d_entry _ (ha.differentiableAt (by simp)),d_entry _ (hu.differentiableAt (by simp))]
  have hh := d_sum v (product_c i j ha hr h₀)
  rw [d,(product_eq i j ha hr h₀).fderiv_eq] at hh
  rw [show (fderiv ℝ (fun _ : E => (1 : GuanMa.Inverse.Sq n) i j) x) v = 0 from d_const _ _ _] at hh
  simp only [he] at hh
  simp only [Function.comp_apply,h₀,inverse_initial hr,Newton.diag,
    Pi.inv_apply,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  have hi := hr i
  have hj := hr j
  field_simp at hh ⊢
  linarith


theorem dd_inverse (ha : ContDiffAt ℝ ∞ A x) (hr : ∀ i, 0 < r i) (h₀ : A x = Newton.diag r)
    (hs : ∀ a b, d A x v a b = d A x v b a) :
    dd (inverse ∘ A) x v v i j =
      (2 * ∑ a, d A x v i a * d A x v j a / r a - dd A x v v i j) / (r i * r j) := by
  have hu := inverse_comp ha hr h₀
  have he (a) : dd (fun y => A y i a * (inverse ∘ A) y a j) x v v =
      dd A x v v i a * (inverse ∘ A) x a j +
        2 * d A x v i a * d (inverse ∘ A) x v a j + A x i a * dd (inverse ∘ A) x v v a j := by
    rw [dd_mul v v (contDiffAt_pi.mp (contDiffAt_pi.mp ha i) a)
      (contDiffAt_pi.mp (contDiffAt_pi.mp hu a) j),
      d_entry _ (ha.differentiableAt (by simp)),d_entry _ (hu.differentiableAt (by simp)),
      dd_entry _ _ ha,dd_entry _ _ hu]
    ring
  have hh := dd_sum v v (product_c i j ha hr h₀)
  rw [dd_congr _ _ (product_eq i j ha hr h₀),dd_const] at hh
  simp only [he] at hh
  simp only [Function.comp_apply,h₀,inverse_initial hr,Newton.diag,
    Pi.inv_apply,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  have h : (∑ a, 2 * d A x v i a * d (inverse ∘ A) x v a j) =
      -(2 * ∑ a, d A x v i a * d A x v j a / r a) / r j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [d_inverse v a j ha hr h₀,hs a j]
    ring
  rw [h] at hh
  have hi := hr i
  have hj := hr j
  field_simp at hh ⊢
  linarith

end MatrixFunction

theorem inverse_time {t : ℝ} {Y : ℝ → Newton.Mat n} {V : Newton.Mat n}
    (hy : HasDerivAt Y V t) (hr : ∀ a, 0 < r a) (h₀ : Y t = Newton.diag r)
    (i j : Fin n) :
    HasDerivAt (fun s => inverse (Y s) i j) (-(V i j) / (r i * r j)) t := by
  have hc : ContDiffAt ℝ ∞ inverse (Y t) := h₀.symm ▸ inverse_c hr
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hy
  refine (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).congr_deriv ?_
  have h := d_inverse V i j (x:=Y t) (A:=id) contDiffAt_id hr h₀
  simpa [d] using h


end RadiiFlow.EvolutionTensor
