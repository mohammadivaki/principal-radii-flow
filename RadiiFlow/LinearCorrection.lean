module

public import ChristoffelMinkowski.ShortProjection
public import TauCeti.Analysis.Holder.Algebra
public import Mathlib.Analysis.Normed.Operator.Mul

/-! # Absorbing a zeroth-order potential in the forcing

Apply the small-time estimate of Christoffel–Minkowski flows to the value
of the solution. Its weighted radial average, multiplied by V, has norm
less than one as an operator on the space of Hölder forcing terms.
This is the forcing correction of Short.correct_forcing with the weight
itself and the additional multiplier V. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace RadiiFlow.Local

open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace

variable {α : ℝ≥0} {M K : ℝ}

attribute [local semireducible] TauCeti.ParabolicC2HolderSpace

set_option maxHeartbeats 600000 in
theorem correct_potential (n : ℕ) (hα : 0 < α) (hα₁ : α < 1)
    (hK : 0 < K) (hM : 0 ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {T} {hT : 0 < T}, T ≤ τ → ∀ S : Source n α hT,
      ‖S‖ ≤ K → (∀ f, ZeroInitial (S f)) → ∀ v : Round n α T, ‖v‖ ≤ M →
      ∃ L : Round n α T →L[ℝ] Round n α T, ‖L‖ ≤ 2 ∧
        ∀ f (x : Directions n) t, L f (slabMk x t) =
          v (slabMk x t) * solution (S (L f)) t x.val + f (slabMk x t) := by
  obtain ⟨B,hB,hJ⟩ := mean_operator ℝ n hα weight weight_cont
  let C := (M+1) * B
  have hC : 0 < C := by unfold C; positivity
  have hpos : 0 < 1 / 2 / C / K := by positivity
  obtain ⟨τ,hτ,hs⟩ := lower_small n hα₁ hpos
  refine ⟨τ,hτ,?_⟩
  intro T hT ht S hS h₀ v hv
  obtain ⟨J,hj,he⟩ := hJ T
  let Q : Euclidean n α T →L[ℝ] Round n α T :=
    (ContinuousLinearMap.mul ℝ (Round n α T) v).comp J
  have hQ : ‖Q‖ ≤ C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((ContinuousLinearMap.opNorm_mul_apply_le ℝ _ v).trans
      (hv.trans (le_add_of_nonneg_right zero_le_one))) hj (norm_nonneg _) (by positivity)
  let R := Q.comp ((valueHolderL hα₁.le).comp S)
  have hR : ‖R‖ ≤ 1 / 2 := by
    refine R.opNorm_le_bound (by norm_num) (fun f => ?_)
    have hl : ‖valueHolderL hα₁.le (S f)‖ ≤ 1 / 2 / C / K * ‖S f‖ :=
      (le_add_of_nonneg_right (norm_nonneg (spatialFDerivHolderL hα₁.le (S f)))).trans
        (hs ht (S f) (h₀ f))
    calc
      _ ≤ C * ‖valueHolderL hα₁.le (S f)‖ := Q.le_of_opNorm_le hQ _
      _ ≤ C * (1 / 2 / C / K * (K * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (hl.trans
          (mul_le_mul_of_nonneg_left (S.le_of_opNorm_le hS f) hpos.le)) hC.le
      _ = _ := by field_simp
  obtain ⟨L,hl,hL⟩ := invert_error (-R) (by rwa [norm_neg])
  refine ⟨L,hl,fun f x t => ?_⟩
  have h := congrArg (fun g : Round n α T => g (slabMk x t)) (hL f)
  change L f (slabMk x t) + -(R (L f) (slabMk x t)) = f (slabMk x t) at h
  have heq : R (L f) (slabMk x t) = v (slabMk x t) * solution (S (L f)) t x.val := by
    rw [solution_slice]
    simp only [R,Q,ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply',
      HolderSpace.mul_apply,he,mean,ray,space_slabMk,slabTime_slabMk,valueHolderL_apply,
      Short.average,smul_eq_mul,slice]
  rw [← heq,← h]
  abel

end RadiiFlow.Local
