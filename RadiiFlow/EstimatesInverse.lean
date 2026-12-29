module

public import RadiiFlow.EstimatesSquare
public import RadiiFlow.Basic
public import ChristoffelMinkowski.GuanMaInverse

/-! # Inverse concavity in (2.2) -/

@[expose] public section
noncomputable section

open Set Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Pinching ChristoffelMinkowski.GuanMa
open scoped ContDiff

namespace RadiiFlow.Estimates

variable {n k : ℕ} {r : Fin n → ℝ} {M : Newton.Mat n}

/-- Variation of the radii matrix in the principal frame. -/
def densityLine (k : ℕ) (r : Fin n → ℝ) (M : Newton.Mat n) (s : ℝ) :=
  matrixPk k (Newton.diag r + s • M)

/-- Diagonal part of the second derivative of the inverse form, after
multiplication on either side by the original matrix of radii. -/
def correction (r : Fin n → ℝ) (M : Newton.Mat n) :=
  Newton.diag (fun i => 2 * ∑ j, (M i j)^2 / r j)

def densityFirst (k : ℕ) (r : Fin n → ℝ) (M : Newton.Mat n) :=
  fderiv ℝ (pk k) r (Newton.diagonal M) / pk k r

def densitySecond (k : ℕ) (r : Fin n → ℝ) (M : Newton.Mat n) :=
  deriv (deriv (densityLine k r M)) 0 / pk k r

def densityQuadratic (k : ℕ) (r : Fin n → ℝ) (M : Newton.Mat n) :=
  densitySecond k r M + densityFirst k r (correction r M)

theorem densityLine_zero (k : ℕ) (r : Fin n → ℝ) (M : Newton.Mat n) :
    densityLine k r M 0 = pk k r := by simp [densityLine,matrixPk_diag]

theorem densityLine_jet (hx : 0 < pk k r) (M : Newton.Mat n) :
    CircleJet (densityLine k r M) 0 (densityFirst k r M) (densitySecond k r M) := by
  have hc : ContDiff ℝ ∞ (densityLine k r M) :=
    (matrixPk_smooth k).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  refine ⟨Eventually.of_forall (hc.differentiable (by simp)),?_,?_⟩
  · rw [densityLine_zero,densityFirst,mul_div_cancel₀ _ hx.ne']
    exact pk_prime r M k
  · rw [densityLine_zero,densitySecond,mul_div_cancel₀ _ hx.ne']
    exact ((hc.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).differentiable_deriv_two _).hasDerivAt

theorem inverse_contraction (hk : 0 < k) (hkn : k ≤ n) (hr : ∀ i, 0 < r i)
    (hs : ∀ i j, M i j = M j i) :
    deriv (deriv (fun s => densityLine k r M s ^ (-(1 : ℝ) / k))) 0 ≤
      scale k r * fderiv ℝ (pk k) r (Newton.diagonal (correction r M)) := by
  let A := fun s : ℝ => Newton.diag r + s • M
  have ha : ContDiffAt ℝ ∞ A 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have he : A 0 = Newton.diag r := by simp [A]
  have had : deriv A = fun _ => M := by
    funext s
    have h : HasDerivAt A M s := by
      simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const M).const_add (Newton.diag r))
    exact h.deriv
  have hg : ContDiffAt ℝ ∞ (reciprocal k) (A 0) := by
    rw [he]
    exact reciprocal_smooth (pk_pos hkn hr)
  change twice (fun s => reciprocal k (A s)) ≤ _
  rw [twice_comp hg ha, he, had, deriv_const, map_zero, add_zero, derivative_sum]
  simpa only [Newton.diagonal,correction,Newton.diag,ite_true] using inverse_test hk hkn hr hs

/-- The inequality below (2.2), divided by σₖ. The constant normalizing
the elementary symmetric polynomial cancels in each quotient. -/
theorem eq_2_2_sigma (hk : 0 < k) (hkn : k ≤ n) (hr : ∀ i, 0 < r i)
    (hs : ∀ i j, M i j = M j i) :
    ((k:ℝ)+1)/k * densityFirst k r M ^ 2 ≤ densityQuadratic k r M := by
  have hp := pk_pos hkn hr
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := inverse_contraction hk hkn hr hs
  have hp' : 0 < densityLine k r M 0 := (densityLine_zero k r M).symm ▸ hp
  rw [((densityLine_jet hp M).power hp' (-(1 : ℝ) / k)).second.deriv,
    densityLine_zero,scale] at h
  have hpow := Real.rpow_pos_of_pos hp (-(1 : ℝ) / k)
  conv_rhs at h => rw [div_mul_eq_mul_div, mul_div_assoc]
  have hi := le_of_mul_le_mul_left h hpow
  unfold densityQuadratic
  generalize densityFirst k r M = D at hi ⊢
  generalize densitySecond k r M = J at hi ⊢
  unfold densityFirst
  field_simp at hi ⊢
  linarith only [hi]

/-- The normalized speed f = σₖ^(1/k) on an affine variation through diag r. -/
def rootLine (k : ℕ) (r : Fin n → ℝ) (M : Newton.Mat n) (s : ℝ) :=
  (densityLine k r M s / (n.choose k : ℝ)) ^ (1 / (k:ℝ))

theorem rootLine_zero (k : ℕ) (r : Fin n → ℝ) (M : Newton.Mat n) :
    rootLine k r M 0 = sigma k r ^ (1 / (k:ℝ)) := by
  rw [rootLine,densityLine_zero,sigma]

theorem rootLine_jet (hkn : k ≤ n) (hr : ∀ i, 0 < r i) (M : Newton.Mat n) :
    CircleJet (rootLine k r M) 0 (1 / (k:ℝ) * densityFirst k r M)
      (1 / (k:ℝ) * densitySecond k r M +
       1 / (k:ℝ) * (1 / (k:ℝ) - 1) * densityFirst k r M ^ 2) := by
  let c := (n.choose k : ℝ)
  let F := densityLine k r M
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have he := densityLine_jet (pk_pos hkn hr) M
  have hd : CircleJet (fun t => F t / c) 0 (densityFirst k r M) (densitySecond k r M) := by
    refine ⟨?_,?_,?_⟩
    · filter_upwards [he.diff] with t ht
      exact ht.div_const c
    · apply (he.first.div_const c).congr_deriv
      rw [div_mul_eq_mul_div]
    · have h := he.second.div_const c
      rw [show deriv (fun t => F t / c) = fun t => deriv F t / c from
        funext fun _ => deriv_div_const c]
      apply h.congr_deriv
      rw [div_mul_eq_mul_div]
  exact hd.power (div_pos (by simp [F,densityLine_zero,pk_pos hkn hr]) hc) _

/-- Equation (2.2). The correction term is the first variation in direction
diag(2∑ⱼ Mᵢⱼ²/rⱼ). In the principal frame the off-diagonal entries of the
differential of f vanish. -/
theorem eq_2_2 (hk : 0 < k) (hkn : k ≤ n) (hr : ∀ i, 0 < r i)
    (hs : ∀ i j, M i j = M j i) :
    2 * deriv (rootLine k r M) 0 ^ 2 / rootLine k r M 0 ≤
      deriv (deriv (rootLine k r M)) 0 + deriv (rootLine k r (correction r M)) 0 := by
  have h := eq_2_2_sigma hk hkn hr hs
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp := Real.rpow_pos_of_pos (sigma_pos hkn hr) (1 / (k:ℝ))
  have h₁ := rootLine_jet hkn hr M
  have h₂ := rootLine_jet hkn hr (correction r M)
  rw [h₁.first.deriv,h₁.second.deriv,h₂.first.deriv,rootLine_zero,rootLine_zero]
  unfold densityQuadratic at h
  field_simp at h ⊢
  linarith only [h]

/-- Components entering the great-circle estimate in Lemma 2.7. -/
def PrincipalContraction (K D J : ℝ) : Prop :=
  ∃ (n k : ℕ) (r : Fin n → ℝ) (M : Newton.Mat n),
    0 < k ∧ k ≤ n ∧ (∀ i, 0 < r i) ∧ (∀ i j, M i j = M j i) ∧
    K = k ∧ D = densityFirst k r M ∧ J = densityQuadratic k r M

theorem PrincipalContraction.bound {K D J : ℝ} (h : PrincipalContraction K D J) :
    (K+1)/K * D^2 ≤ J := by
  obtain ⟨n,k,r,M,hk,hkn,hr,hs,rfl,rfl,rfl⟩ := h
  exact eq_2_2_sigma hk hkn hr hs

end RadiiFlow.Estimates
