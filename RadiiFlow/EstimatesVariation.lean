module

public import RadiiFlow.EstimatesBarrier

/-! # Twice differentiating the density along a principal great circle -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Least

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Pinching
variable {n k : ℕ} (B : WeakLimit.Support (Ambient n) n)
    (u : Directions n) (i : Fin n) {p : ℝ}

theorem density_hessian (r : Fin n → ℝ) (M : Newton.Mat n) (j : ℕ) :
    deriv (deriv (densityLine j r M)) 0 =
      fderiv ℝ (fderiv ℝ (matrixPk j)) (Newton.diag r) M M := by
  let A := fun s : ℝ => Newton.diag r + s • M
  have ha : ContDiffAt ℝ ∞ A 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have he : A 0 = Newton.diag r := by simp [A]
  have had : deriv A = fun _ => M := by
    funext s
    have h : HasDerivAt A M s := by
      simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const M).const_add (Newton.diag r))
    exact h.deriv
  change twice (fun s => matrixPk j (A s)) = _
  rw [twice_comp (matrixPk_smooth j).contDiffAt ha,he,had,deriv_const,map_zero,add_zero]

theorem density_differential (r : Fin n → ℝ) (M : Newton.Mat n) (j : ℕ) :
    fderiv ℝ (matrixPk j) (Newton.diag r) M =
      fderiv ℝ (pk j) r (Newton.diagonal M) :=
  (((matrixPk_smooth j).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt M).unique
    (pk_prime r M j)

def sigmaLine (j : ℕ) (s : ℝ) := sigma j (B.radii (point B u i s))

@[simp] theorem sigma_zero (j : ℕ) : sigmaLine B u i j 0 = sigma j (B.radii u) := by
  simp [sigmaLine]

theorem sigma_jet (hk : k ≤ n) (hs : B.Strict) :
    CircleJet (sigmaLine B u i k) 0 (densityFirst k (B.radii u) (covariant B u i))
      (densitySecond k (B.radii u) (covariant B u i) + linearRatio k (B.radii u) (second B u i)) := by
  let A := pathMatrix B u i
  have hp := pk_pos hk (hs u)
  have hC : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have ha : ContDiffAt ℝ ∞ A 0 := path_smooth B u i
  have ha₀ : A 0 = Newton.diag (B.radii u) := path_initial B u i
  have ha₁ : deriv A 0 = covariant B u i := (path_differential B u i).deriv
  have ha₂ : Newton.diagonal (deriv (deriv A) 0) = second B u i := by
    funext j
    exact twice_entry ha j j
  let F (s) := matrixPk k (A s)
  have hc : ContDiffAt ℝ ∞ F 0 := (matrixPk_smooth k).contDiffAt.comp 0 ha
  have he : sigmaLine B u i k = fun s => F s / (n.choose k : ℝ) := by
    funext s
    rw [sigmaLine,sigma,← (principal B u i s).matrixPk_eq]
  have hd : HasDerivAt F (fderiv ℝ (pk k) (B.radii u) (Newton.diagonal (covariant B u i))) 0 := by
    apply (((matrixPk_smooth k).differentiable (by simp) (A 0)).hasFDerivAt.comp_hasDerivAt
      0 (path_differential B u i)).congr_deriv
    rw [ha₀,density_differential]
  have hd₂ := twice_comp (matrixPk_smooth k).contDiffAt ha
  rw [ha₀,ha₁,density_differential,ha₂,← density_hessian] at hd₂
  refine ⟨?_,?_,?_⟩
  · rw [he]
    filter_upwards [(hc.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually
      (by simp)] with s hst
    exact (hst.differentiableAt one_ne_zero).div_const _
  · rw [sigma_zero,he]
    apply (hd.div_const _).congr_deriv
    rw [sigma,densityFirst]
    field_simp
  · rw [sigma_zero,he,show deriv (fun s => F s / (n.choose k : ℝ)) =
        fun s => deriv F s / (n.choose k : ℝ) from funext fun _ => deriv_div_const _]
    apply (((hc.derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).hasDerivAt.div_const
      (n.choose k : ℝ)).congr_deriv
    change twice (fun s => matrixPk k (A s)) / _ = _
    rw [hd₂,sigma,densitySecond,linearRatio]
    field_simp

end RadiiFlow.Estimates.Least
