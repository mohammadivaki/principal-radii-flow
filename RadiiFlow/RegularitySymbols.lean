module

public import ChristoffelMinkowski.NewtonParabolic
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet
public import Mathlib

/-! # The two elliptic operators used in §3

In the homogeneous extension of (1.4), the coefficient multiplying the
unnormalized elementary symmetric polynomial includes the binomial factor.
We first linearize that polynomial for the speed estimate. At a fixed time
we take its kth root to obtain a concave operator for the spatial estimate.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski.Spherical

namespace RadiiFlow.Regularity

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d k : ℕ} {R S A : M d} {c l L a b : ℝ} {K : Set (M d)}

def symbol (k : ℕ) (c : ℝ) (R : M d) : M d := c • kwNewtonTensor (k-1) R

theorem poly_linearization (hk : 0 < k) (hR : IsStrictKAdmKW k R) (c : ℝ) :
    matrixPartialDeriv (fun S => c * elemSymmMatrix k S) R = symbol k c R := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hsym := (kwNewtonTensor_isHermitian m ((isStrictKAdmKW_iff _ _).mp hR).1).isSymm
  ext i j
  have hh := (kw_hasDerivAt_elemSymm_add m R (Matrix.single i j 1) 0).const_mul c
  rw [matrixPartialDeriv_def,Matrix.of_apply,hh.deriv]
  simp only [zero_smul,add_zero,trace_mul_single,MulOpposite.op_one,one_smul,
    symbol,Matrix.smul_apply,Nat.succ_eq_add_one,Nat.add_sub_cancel,smul_eq_mul,hsym.apply i j]

theorem root_linearization (hk : 0 < k) (hR : IsStrictKAdmKW k R) :
    matrixPartialDeriv (Hessian.root k) R = symbol k (Hessian.factor k R) R := by
  simpa only [sub_zero,symbol] using Hessian.linearization hk hR 0

theorem symbol_pairing (k : ℕ) (hR : R.IsSymm) (c : ℝ) (S : M d) :
    ∑ i, ∑ j, symbol k c R i j * S i j = c * (kwNewtonTensor (k-1) R * S).trace := by
  have hsym := (kwNewtonTensor_isHermitian (k-1) (Matrix.isHermitian_iff_isSymm.mpr hR)).isSymm
  simp only [symbol,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hsym.apply i j,mul_assoc]

theorem symbol_euler (hk : 0 < k) (hR : R.IsSymm) (c : ℝ) :
    ∑ i, ∑ j, symbol k c R i j * R i j = (k:ℝ) * (c * elemSymmMatrix k R) := by
  rw [symbol_pairing k hR,trace_newtonTensor_mul,Nat.sub_add_cancel hk]
  ring

theorem symbol_symmetric (k : ℕ) (c : ℝ) (hR : R.IsSymm) : (symbol k c R).IsSymm :=
  (kwNewtonTensor_isHermitian (k-1) (Matrix.isHermitian_iff_isSymm.mpr hR)).isSymm.smul _

theorem root_plane (hk : 0 < k) (hkd : k ≤ d)
    (hR : IsStrictKAdmKW k R) (hS : IsStrictKAdmKW k S) :
    Hessian.root k S - Hessian.root k R ≤
      ∑ i, ∑ j, symbol k (Hessian.factor k R) R i j * (S - R) i j := by
  have hr := ((isStrictKAdmKW_iff _ _).mp hR).1.isSymm
  have hs := ((isStrictKAdmKW_iff _ _).mp hS).1.isSymm
  have h := concave_first_order_le
    ((Hessian.smooth hk ((Hessian.mem_cone hr).mpr hR)).differentiableAt (by simp))
    hr hs (fun _ hθ => Hessian.concave hk hkd hr hs
      ((Hessian.mem_cone hr).mpr hR) ((Hessian.mem_cone hs).mpr hS) hθ)
  rwa [root_linearization hk hR,symPart_eq_self_of_isSymm (symbol_symmetric _ _ hr)] at h

theorem scaled_parabolic (hA : IsUniformlyParabolicMatrix l L A)
    (ha : 0 < a) (hc : c ∈ Icc a b) :
    IsUniformlyParabolicMatrix (a*l) (b*L) (c • A) := by
  obtain ⟨hl,hL,hs,h⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hab := hc.1.trans hc.2
  have hcp := ha.le.trans hc.1
  refine isUniformlyParabolicMatrix_iff.mpr ⟨mul_pos ha hl,
    mul_le_mul hab hL hl.le (ha.le.trans hab),hs.smul _,?_⟩
  intro v
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  have hv := h v
  simp only [mul_assoc] at hv
  exact ⟨mul_le_mul hc.1 hv.1 (by positivity) hcp,
    mul_le_mul hc.2 hv.2 ((show 0 ≤ l * ‖v‖^2 by positivity).trans hv.1) (ha.le.trans hab)⟩

/-- Uniform ellipticity of the linearization of the concave root. -/
theorem root_ellipticity (hk : 0 < k) (hkd : k ≤ d) (hc : IsCompact K)
    (hK : ∀ R ∈ K, IsStrictKAdmKW k R) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ R ∈ K, IsUniformlyParabolicMatrix l L
      (symbol k (Hessian.factor k R) R) := by
  obtain ⟨l,L,hl,hL,h⟩ := Hessian.ellipticity hk hkd hc hK
  refine ⟨l,L,hl,hL,fun R hR => ?_⟩
  simpa only [Hessian.linearization hk (hK R hR),symbol] using h R hR 0

/-- Uniform ellipticity of the speed before taking the kth root. -/
theorem speed_ellipticity (hk : 0 < k) (hkd : k ≤ d) (hc : IsCompact K)
    (hK : ∀ R ∈ K, IsStrictKAdmKW k R) (ha : 0 < a) (hb : a ≤ b) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ R ∈ K, ∀ c ∈ Icc a b,
      IsUniformlyParabolicMatrix l L (symbol k c R) := by
  rcases K.eq_empty_or_nonempty with hE|hN
  · exact ⟨1,1,one_pos,le_rfl,by simp [hE]⟩
  obtain ⟨l,L,hl,hL,h⟩ := root_ellipticity hk hkd hc hK
  have hf (R) (hr : R ∈ K) : R ∈ Hessian.cone d k := ((isStrictKAdmKW_iff _ _).mp (hK R hr)).2
  have hc' : ContinuousOn (Hessian.factor k) K := fun R hr =>
    (Hessian.factor_continuous hk (hf R hr)).continuousWithinAt
  obtain ⟨P,hP,hmin⟩ := hc.exists_isMinOn hN hc'
  obtain ⟨Q,hQ,hmax⟩ := hc.exists_isMaxOn hN hc'
  have hp := Hessian.factor_pos hk (hf P hP)
  have hq := hp.trans_le (hmin hQ)
  have hpq := div_le_div₀ (ha.le.trans hb) hb hp (hmin hQ)
  refine ⟨a / Hessian.factor k Q * l, b / Hessian.factor k P * L, mul_pos (div_pos ha hq) hl,
    mul_le_mul hpq hL hl.le ((div_pos ha hq).le.trans hpq),?_⟩
  intro R hr c hc
  have hr' := hp.trans_le (hmin hr)
  have hg : c / Hessian.factor k R ∈ Icc (a / Hessian.factor k Q) (b / Hessian.factor k P) :=
    ⟨div_le_div₀ (ha.le.trans hc.1) hc.1 hr' (hmax hr),div_le_div₀ (ha.le.trans hb) hc.2 hp (hmin hr)⟩
  have hx := scaled_parabolic (h R hr) (div_pos ha hq) hg
  rwa [symbol,smul_smul,div_mul_cancel₀ _ hr'.ne'] at hx

end RadiiFlow.Regularity
