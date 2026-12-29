module

public import RadiiFlow.RegularitySymbols
public import ChristoffelMinkowski.CabreEstimate
public import ChristoffelMinkowski.ParabolicInterior

/-! # The Krylov–Safonov estimate and the spatial estimate for the Hessian -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Regularity

variable {d k : ℕ} {R A : M d} {l L U D ρ β C : ℝ} {K : Set (M d)}

theorem coefficients (hA : IsUniformlyParabolicMatrix l L A) :
    Parabolic.Coefficients l L 0 A 0 := by
  obtain ⟨_,_,hs,hb⟩ := isUniformlyParabolicMatrix_iff.mp hA
  exact ⟨hs, fun ξ => by rw [quadForm_eq]; exact hb ξ, by simp⟩

/-- A common interior exponent for the speed, independent of the derivatives of
the coefficients. -/
theorem parabolic_estimate (hd : 0 < d) (hl : 0 < l) (hL : l ≤ L)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hρ : 0 < ρ) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∃ C ≥ 0, ∀ {S T : Set (V d × ℝ)} {w : V d → ℝ → ℝ},
      Parabolic.Equation S l L 0 D U w → T ⊆ S → (∀ z ∈ T, Parabolic.Room S L ρ z) →
        Parabolic.Holder T β C w := by
  obtain ⟨p,c,r,H⟩ := Parabolic.harnack hd hl hL 0
  obtain ⟨β,hβ,he⟩ := Parabolic.small_exponent (parabolicShrinkFactor_pos hd)
    (Parabolic.contraction_mem p c).2
  exact ⟨β,hβ,H.interior hd (hl.trans_le hL) hD hU hρ hβ he⟩

theorem quad_bound (hc : IsCompact K) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ A ∈ K, ∀ v : V d, ‖v‖ = 1 → |quadForm A v| ≤ B := by
  let f : M d × V d → ℝ := fun z => quadForm z.1 z.2
  have hf : Continuous f := by simp only [f,quadForm_eq]; fun_prop
  obtain ⟨B,hB⟩ := (hc.prod (isCompact_sphere (0 : V d) 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨|B|,abs_nonneg _,fun A ha v hv => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hB (A,v) ⟨ha,by simpa using hv⟩).trans (le_abs_self B)

theorem supported (hk : 0 < k) (hkd : k ≤ d)
    {w : V d → ℝ} {S : Set (V d)}
    (hw : ∀ x ∈ S, ContDiffAt ℝ ∞ w x)
    (hr : ∀ x ∈ S, IsStrictKAdmKW k (hessianMatrix w x))
    (hell : ∀ x ∈ S, IsUniformlyParabolicMatrix l L
      (symbol k (Hessian.factor k (hessianMatrix w x)) (hessianMatrix w x)))
    (hmod : ∀ x ∈ S, ∀ y ∈ S, |Hessian.root k (hessianMatrix w x) -
      Hessian.root k (hessianMatrix w y)| ≤ C * dist x y ^ β) :
    Cabre.Supported S l L C β w := by
  refine ⟨hw,fun x hx => ⟨_,coefficients (hell x hx),?_⟩⟩
  intro y hy
  have h := root_plane hk hkd (hr x hx) (hr y hy)
  simp only [Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib] at h
  have he := (le_abs_self _).trans (hmod x hx y hy)
  unfold Parabolic.contract
  linarith

/-- A Hölder estimate on the kth root of the density implies a uniform
interior estimate of order 2 + α. -/
theorem spatial_estimate (hk : 0 < k) (hkd : k ≤ d) (hc : IsCompact K)
    (hK : ∀ R ∈ K, IsStrictKAdmKW k R) (hβ : 0 < β) :
    ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧ ∀ ρ > 0, ∀ C ≥ 0, ∃ D ≥ 0,
    ∀ {x : V d} {w : V d → ℝ}, (∀ y ∈ closedBall x ρ, ContDiffAt ℝ ∞ w y) →
      (∀ y ∈ closedBall x ρ, hessianMatrix w y ∈ K) →
      (∀ y ∈ closedBall x ρ, ∀ z ∈ closedBall x ρ, |Hessian.root k (hessianMatrix w y) -
        Hessian.root k (hessianMatrix w z)| ≤ C * dist y z ^ β) →
      ∀ y ∈ closedBall x ρ, dist (iteratedFDeriv ℝ 2 w y) (iteratedFDeriv ℝ 2 w x) ≤
        D * dist y x ^ α := by
  obtain ⟨l,L,hl,hL,he⟩ := root_ellipticity hk hkd hc hK
  obtain ⟨α,hα,hαβ,h⟩ := Cabre.estimate (hk.trans_le hkd) hl hL hβ
  obtain ⟨B,hB,hb⟩ := quad_bound hc
  refine ⟨α,hα,hαβ,?_⟩
  intro ρ hρ C hC
  obtain ⟨D,hD,hh⟩ := h ρ hρ B hB C hC
  refine ⟨D,hD,?_⟩
  intro x w hw hm ho y hy
  have hs := supported hk hkd hw (fun z hz => hK _ (hm z hz)) (fun z hz => he _ (hm z hz)) ho
  rw [Cabre.iterated_dist]
  exact hh hs (fun z hz => hb _ (hm z hz)) y hy

end RadiiFlow.Regularity
