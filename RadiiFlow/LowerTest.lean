module

public import RadiiFlow.EstimatesComplete

/-! # Nonconstant lower supports in (2.4) -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Least

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel
variable {n : ℕ} (B : WeakLimit.Support (Ambient n) n)
    (u : Directions n) (i a : Fin n) (ξ : Profile n)


def testLine (s : ℝ) := ξ (point B u a s)

def quotientLine := testLine B u a ξ / supportLine B u a

/-- The diagonal entries of ∇²ξ − 2∇ξ ⊗ ∇log(ξ/h) in the principal frame. -/
def testHessian (a : Fin n) :=
  twice (testLine B u a ξ) - 2 * deriv (testLine B u a ξ) 0 *
    (deriv (quotientLine B u a ξ) 0 / quotientLine B u a ξ 0)

theorem quotient_smooth (hξ : ContDiffAt ℝ ∞ (testLine B u a ξ) 0) :
    ContDiffAt ℝ ∞ (quotientLine B u a ξ) 0 :=
  hξ.div (support_smooth B u a) (by rw [support_zero]; exact (B.positive u).ne')

theorem quotient_zero (hx : ξ u = B.s u.val * B.radii u i) :
    quotientLine B u a ξ 0 = B.radii u i := by
  rw [quotientLine,Pi.div_apply,testLine,point_zero,support_zero,hx,mul_div_cancel_left₀ _
    (B.positive u).ne']

private theorem jet_of_smooth {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hp : 0 < f 0) :
    CircleJet f 0 (deriv f 0 / f 0) (twice f / f 0) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [(hf.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually
        (by simp)] with s hs
    exact hs.differentiableAt one_ne_zero
  · rw [mul_div_cancel₀ _ hp.ne']
    exact (hf.differentiableAt (by simp)).hasDerivAt
  · rw [mul_div_cancel₀ _ hp.ne']
    exact ((hf.derivWithin (m:=1) (by simp)).differentiableAt one_ne_zero).hasDerivAt

theorem test_row_bound (hs : B.Strict) (hx : ξ u = B.s u.val * B.radii u i)
    (hξ : ContDiffAt ℝ ∞ (testLine B u a ξ) 0)
    (hm : ∀ t j, quotientLine B u a ξ t ≤ B.radii (point B u a t) j) :
    2 * row B u i a + (1 - B.radii u i / B.s u.val) * B.radii u a +
      (B.s u.val)⁻¹ * testHessian B u ξ a ≤ second B u i a := by
  have hf := quotient_zero B u i a ξ hx
  have hh := B.positive u
  have hr := hs u i
  have hq := quotient_smooth B u a ξ hξ
  have he := null_gradient B u i a hq hf hm i ((mem_cluster B u i i).mpr rfl)
  rw [ite_eq_left rfl] at he
  have h := gap_inequality B u i a hq hf hm
  have hc := commutator B u i a
  change second B u i a - second B u a i = _ at hc
  have hj := (jet_of_smooth hq (hf.symm ▸ hr)).mul (support_jet B u a)
  have hid : quotientLine B u a ξ * supportLine B u a = testLine B u a ξ := by
    funext s
    exact div_mul_cancel₀ _ (B.positive _).ne'
  have h₁ := hj.first.deriv
  have h₂ := hj.second.deriv
  rw [hid,show testLine B u a ξ 0 = ξ u by simp [testLine],hx,hf] at h₁ h₂
  have hv : (B.s u.val)⁻¹ * testHessian B u ξ a =
      twice (quotientLine B u a ξ) + B.radii u i * (B.radii u a / B.s u.val - 1) -
      2 * (gradientLoss B u i a)^2 / (B.radii u i * B.s u.val^2) := by
    rw [testHessian,twice,h₁,h₂,hf,gradientLoss,he]
    field_simp
    ring
  rw [row,hv]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [hc,h]
theorem test_contraction {k : ℕ} (hk : k+1 ≤ n) (hs : B.Strict)
    (hξ : ∀ a, ContDiffAt ℝ ∞ (testLine B u a ξ) 0)
    (hx : ξ u = B.s u.val * B.radii u i)
    (hm : ∀ a t j, quotientLine B u a ξ t ≤ B.radii (point B u a t) j) :
    2 * lowerSupportTerms (cluster B u i) i (B.radii u) (gradientLoss B u i)
      (weights (k+1) (B.radii u)) (covariant B u i) (B.s u.val) +
      (1-B.radii u i/B.s u.val) * ((k+1:ℕ):ℝ) +
      (B.s u.val)⁻¹ * linearRatio (k+1) (B.radii u) (testHessian B u ξ) ≤
      linearRatio (k+1) (B.radii u) (second B u i) := by
  let r := B.radii u
  let c := 1-r i/B.s u.val
  have h := linearRatio_mono hk (hs u)
    (show (2:ℝ) • row B u i + c • r + (B.s u.val)⁻¹ • testHessian B u ξ ≤ second B u i from
      fun a => test_row_bound B u i a ξ hs hx (hξ a) (hm a))
  have hlin (v w : Fin n → ℝ) :
      linearRatio (k+1) r (v+w) = linearRatio (k+1) r v + linearRatio (k+1) r w := by
    simp only [linearRatio,map_add,add_div]
  rw [hlin,hlin,linearRatio_mul,linearRatio_mul,linearRatio_mul,normalized_euler hk (hs u)] at h
  have he : linearRatio (k+1) (B.radii u) (row B u i) =
      lowerSupportTerms (cluster B u i) i (B.radii u) (gradientLoss B u i)
        (weights (k+1) (B.radii u)) (covariant B u i) (B.s u.val) := by
    rw [linearRatio,derivative_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weights,linearRatio,div_mul_eq_mul_div]
    rfl
  rw [he] at h
  exact h

end RadiiFlow.Estimates.Least

