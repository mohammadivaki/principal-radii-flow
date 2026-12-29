module

public import RadiiFlow.GaussBarrier

/-! # The weight in the curvature estimate for the Gauss curvature flow -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Gauss

open Estimates Estimates.Least Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic

variable {n : ℕ} (f : Spherical.Space n) {p α ξ : ℝ}

/-- The Hessian of log φ is bounded below in all unit tangent directions. -/
theorem exponent (hf : ∀ u, 0 < Spherical.Space.S n f u) :
    ∃ α, 1 ≤ α ∧ ∀ x, 1 + (relativeFirst f x)^2 - relativeSecond f x ≤ α := by
  have hu : Continuous (fun x : UnitTangent n => x.val.1) :=
    continuous_fst.comp continuous_subtypeVal
  have hv : Continuous (fun x : UnitTangent n => x.val.2.val) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)
  have hc := (Spherical.Space.S n f).continuous.comp hu
  have h₁ : Continuous (relativeFirst f) :=
    (((Spherical.Space.first n f).continuous.comp hu).clm_apply hv).div hc
      (fun x => (hf _).ne')
  have h₂ : Continuous (relativeSecond f) :=
    ((directionalRadius_continuous.comp (continuous_const.prodMk continuous_id)).div hc
      (fun x => (hf _).ne')).sub continuous_const
  have h : Continuous (fun x => 1 + (relativeFirst f x)^2 - relativeSecond f x) :=
    (continuous_const.add (h₁.pow 2)).sub h₂
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image h.continuousOn
  exact ⟨max 1 C,le_max_left _ _,fun x =>
    le_trans (hC ⟨x,mem_univ _,rfl⟩) (le_max_right _ _)⟩

private theorem theta_bound (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (ha : ∀ x, 1 + (relativeFirst f x)^2 - relativeSecond f x ≤ α) (hp : 2 ≤ p) :
    1 - α - (p-2) * B.radii u i / B.s u.val ≤
      twice (thetaLine u B i p f) / thetaLine u B i p f 0 -
      (deriv (thetaLine u B i p f) 0 / thetaLine u B i p f 0)^2 := by
  have hg : 0 < supportLine B u i 0 := by rw [support_zero]; exact B.positive u
  have ht := (restriction_jet f (principalAxis u B i) hφ).mul ((support_jet B u i).power hg (2-p))
  have ht₀ : 0 < thetaLine u B i p f 0 := mul_pos (hφ _) (Real.rpow_pos_of_pos hg _)
  have h₁ := ht.first.deriv
  have h₂ := ht.second.deriv
  change deriv (thetaLine u B i p f) 0 = thetaLine u B i p f 0 * _ at h₁
  change twice (thetaLine u B i p f) = thetaLine u B i p f 0 * _ at h₂
  rw [h₁,h₂,mul_div_cancel_left₀ _ ht₀.ne',mul_div_cancel_left₀ _ ht₀.ne']
  have hh := mul_nonneg (sub_nonneg.mpr hp)
    (sq_nonneg (deriv (supportLine B u i) 0 / B.s u.val))
  rw [mul_div_assoc]
  linarith only [ha (principalAxis u B i),hh,hp]

/-- At the contact, the square in the first derivatives of θ and σₙ
can be discarded. No convexity assumption on a power of φ is needed. -/
theorem reaction_lower (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (ha : ∀ x, 1 + (relativeFirst f x)^2 - relativeSecond f x ≤ α)
    (hp : 2 ≤ p) (hα : 1 ≤ α) (hs : B.Strict)
    (hx : ξ = B.s u.val ^ α * B.radii u i)
    (hl : ∀ v j, ξ ≤ B.s v.val ^ α * B.radii v j) :
    - (p-2+α*n) * B.radii u i / B.s u.val ≤
      twice (thetaLine u B i p f) / thetaLine u B i p f 0 +
        2 * (deriv (thetaLine u B i p f) 0 / thetaLine u B i p f 0) *
          densityFirst n (B.radii u) (covariant B u i) +
        (densitySecond n (B.radii u) (covariant B u i) +
          linearRatio n (B.radii u) (second B u i)) := by
  have ht := theta_bound f u B i hφ ha hp
  have hc := contact_lower B u i hs hα hx hl
  have hq := sq_nonneg (deriv (thetaLine u B i p f) 0 / thetaLine u B i p f 0 +
    densityFirst n (B.radii u) (covariant B u i))
  simp only [div_eq_mul_inv] at ht hc hq ⊢
  linarith only [ht,hc,hq,Nat.cast_nonneg (α:=ℝ) n]

end RadiiFlow.Gauss

