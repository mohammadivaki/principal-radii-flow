module

public import RadiiFlow.RegularityAnnulus

/-! # The uniform spatial Hölder estimates for the speed and Hessian in §3 -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t r b τ : ℝ} {φ : Ambient n → ℝ} {x : Ambient n} {I J : Set ℝ}
    {B : ℝ → Body n}

/-- The constants are independent of the solution, time interval and final
time. The same estimate holds in the collar needed for interior Schauder estimates. -/
theorem spatial_holder (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧ ∃ C ≥ 0, ∃ D ≥ 0,
    ∀ {I J B}, Family I k p φ r b B → (∀ t ∈ J, Icc (t-τ) t ⊆ I) →
      ChristoffelMinkowski.Parabolic.Holder (strip n ×ˢ J) β C (F k p (datum k p φ) (cone B)) ∧
      ∀ t ∈ J, ∀ x ∈ collar n, ∀ y ∈ collar n,
        dist (iteratedFDeriv ℝ 2 (Cone.support (B t)) y)
          (iteratedFDeriv ℝ 2 (Cone.support (B t)) x) ≤ D * dist y x ^ α := by
  obtain ⟨m,M₀,hm,hM,hc⟩ := coordinates hkn p hφ hφ₀ hr hb
  obtain ⟨L,hL,h⟩ := interior_estimate hk (Nat.le_succ_of_le hkn)
    (matrixSet_compact n k r b) (matrixSet_strict hkn hr) hm hM p
  obtain ⟨ρ,hρ,hroom⟩ := strip_room n hL hτ
  obtain ⟨β,hβ,α,hα,hαβ,h'⟩ := h ρ hρ
  obtain ⟨C,hC,D,hD,he⟩ := h' (1/8) (by constructor <;> norm_num)
  let A := (n:ℝ) * (2*b)
  refine ⟨β,hβ,α,hα,hαβ,C,hC,max D ((A+A) / ((1/8:ℝ) ^ α)),
    hD.trans (le_max_left _ _),?_⟩
  intro I J B H hi
  have hj : J ⊆ I := fun t ht => hi t ht (right_mem_Icc.mpr (sub_le_self _ hτ.le))
  obtain ⟨h₁,h₂⟩ := hc H
  obtain ⟨hF,hspace⟩ := he h₁ h₂ (prod_mono (strip_sub n) hj) (hroom hi)
  refine ⟨hF,fun t ht x hx y hy => ?_⟩
  have hnon := Real.rpow_nonneg (dist_nonneg (x := y) (y := x)) α
  rcases le_total (dist y x) (1/8:ℝ) with hsmall | hlarge
  · have hs := hspace x t (fun z hz => ⟨ball_strip hx hz,ht⟩) y (mem_closedBall.mpr hsmall)
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnon)
  have he' (v) (hv : v ∈ collar n) : ‖iteratedFDeriv ℝ 2 (Cone.support (B t)) v‖ ≤ A :=
    (H.bounds t (hj ht)).hessian_bound hr hb (strip_sub n (collar_sub n hv))
  have hp := hr.trans_le hb
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ A + A := (dist_le_norm_add_norm _ _).trans (add_le_add (he' _ hy) (he' _ hx))
    _ = (A+A) / ((1/8:ℝ) ^ α) * ((1/8:ℝ) ^ α) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow (by norm_num) hlarge hα.1.le) (by positivity)
      (hD.trans (le_max_left _ _))

/-- The order 2 + α estimate of §3 on the unit sphere. -/
theorem sphere_holder (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ D ≥ 0, ∀ {I B}, Family I k p φ r b B →
      ∀ t, Icc (t-τ) t ⊆ I → ∀ u v : Sphere n,
        dist (iteratedFDeriv ℝ 2 (Cone.support (B t)) u.val)
          (iteratedFDeriv ℝ 2 (Cone.support (B t)) v.val) ≤ D * dist u v ^ α := by
  obtain ⟨_,_,α,hα,_,_,_,D,hD,h⟩ := spatial_holder hk hkn p hφ hφ₀ hr hb hτ
  refine ⟨α,hα,D,hD,?_⟩
  intro I B H t ht u v
  have hs : ∀ s ∈ ({t} : Set ℝ), Icc (s-τ) s ⊆ I := by simpa using ht
  exact (h H hs).2 t rfl _ (sphere_collar v) _ (sphere_collar u)

end RadiiFlow.Regularity
