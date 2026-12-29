module

public import RadiiFlow.EvolutionTensorShape

/-! # The mixed second derivatives of the normalized density -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}


open Pinching
variable (B u) (k : ℕ) (i j : Fin n)

/-- Contraction with the derivative of the normalized elementary symmetric polynomial. -/
def linear (v : Fin n → ℝ) :=
  fderiv ℝ (pk k) (B.radii u) v / (n.choose k : ℝ)

def σ (x : Ambient n) := matrixPk k (shape B u x) / (n.choose k : ℝ)

def quadratic :=
  dd (matrixPk k) (diag (B.radii u)) (d (shape B u) u.val (direction B u i))
    (d (shape B u) u.val (direction B u j)) / (n.choose k : ℝ)

def skew := linear B u k (fun a => δ a i * R B u a j - δ a j * R B u a i)

theorem skew_zero : skew B u k i j = 0 := by
  have he : (fun a => δ a i * R B u a j - δ a j * R B u a i) = (0 : Fin n → ℝ) := by
    funext a
    simp only [δ,R,diag]
    split_ifs with h he <;> simp_all
  rw [skew,he,linear,map_zero,zero_div]

def lap (A : Ambient n → Newton.Mat n) := linear B u k
  (fun a => dd A u.val (direction B u a) (direction B u a) i j)

theorem σ_c : ContDiffAt ℝ ∞ (σ B u k) u.val :=
  ((matrixPk_smooth k).contDiffAt.comp _ (shape_c B u)).div_const _

theorem σ_initial (h : Hom B.s) : σ B u k u.val = sigma k (B.radii u) := by
  rw [σ,shape_initial B u h,matrixPk_diag,sigma]

theorem d_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) (c : ℝ) :
    d (fun _ => c) x v = 0 := by simp [d]

theorem dd_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v w : E) (c : ℝ) :
    dd (fun _ => c) x v w = 0 := by
  rw [dd_eq v w contDiffAt_const]
  simp [d]

theorem dd_σ_chain (h : Hom B.s) :
    dd (σ B u k) u.val (direction B u i) (direction B u j) =
      quadratic B u k i j + linear B u k (Newton.diagonal
        (dd (shape B u) u.val (direction B u i) (direction B u j))) := by
  have hσ := (matrixPk_smooth k).contDiffAt.comp _ (shape_c B u)
  have hc : ContDiffAt ℝ ∞ (fun _ : Ambient n => (n.choose k : ℝ)⁻¹) u.val := contDiffAt_const
  have he : σ B u k = fun y => (matrixPk k ∘ shape B u) y * (n.choose k : ℝ)⁻¹ := by
    funext y
    rw [σ,div_eq_mul_inv]
    rfl
  rw [he,dd_mul _ _ hσ hc,dd_const,d_const,d_const,dd_comp _ _ (shape_c B u)
    (matrixPk_smooth k).contDiffAt,shape_initial B u h]
  simp only [quadratic,linear,d,Least.density_differential]
  ring

theorem dd_σ (h : Hom B.s) :
    dd (σ B u (k+1)) u.val (direction B u i) (direction B u j) =
      quadratic B u (k+1) i j + lap B u (k+1) i j (shape B u)
      + δ i j * ((k:ℝ)+1) * σ B u (k+1) u.val
      - R B u i j * linear B u (k+1) 1 + skew B u (k+1) i j := by
  let v : Fin n → ℝ := fun a => dd (shape B u) u.val (direction B u a) (direction B u a) i j
  have he : Newton.diagonal (dd (shape B u) u.val (direction B u i) (direction B u j)) =
      v + δ i j • B.radii u - R B u i j • (1 : Fin n → ℝ) := by
    funext a
    simpa only [Newton.diagonal,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
      mul_one] using! commute B u i j a h
  rw [dd_σ_chain B u (k+1) i j h,he,skew_zero,σ_initial B u (k+1) h]
  unfold lap linear
  rw [map_sub,map_add,sub_div,add_div,radial_derivative,map_smul,smul_eq_mul]
  simp only [v]
  ring

end RadiiFlow.EvolutionTensor
