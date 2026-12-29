module

public import RadiiFlow.SmoothLimit
public import RadiiFlow.EntropyCritical

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

namespace Orbit
open Entropy
variable {n k : ℕ} {φ : Profile n} {p : ℝ} {hk : 0 < k} {z : ℝ → Spherical.Space n}

/-- Section 3, after the estimates. The scale in the critical case is fixed
by the integral in (1.2). All derivatives are taken on the unit sphere using
the homogeneous extension. -/
theorem Evolution.smooth_convergence (F : Evolution hk p φ z)
    (H : (Model n hk).Bounds (z '' Ici 0)) (hp : 1 < p) :
    ∃ x ∈ closure (z '' Ici 0),
      (∃ B : WeakLimit.Support (Space n) n, B.Strict ∧
        B.s = extend ((Model n hk).S x)) ∧
      moment (dω n) φ p ((Model n hk).S x) = mass (dω n) φ ∧
      Soliton k p φ ((Model n hk).S x) (volume (Model n hk) x / mass (dω n) φ) ∧
      SmoothConvergence (fun t => extend ((Model n hk).S (z t))) (extend ((Model n hk).S x)) ∧
      SmoothConvergence (fun t => inverseGauss ((Model n hk).S (z t)))
        (inverseGauss ((Model n hk).S x)) := by
  have hu (x) (hx : x ∈ closure (z '' Ici 0)) (y) (hy : y ∈ closure (z '' Ici 0)) (c)
      (he : Soliton k p φ ((Model n hk).S x) c) (hg : Soliton k p φ ((Model n hk).S y) c) :
      ⇑((Model n hk).S x) = ⇑((Model n hk).S y) := by
    have hm := (F.normalized_limit H hx).trans (F.normalized_limit H hy).symm
    rw [unique_on_closure H hx hy hk F.dim hp F.contφ F.posφ he hg hm]
  obtain ⟨x,hx,he,ht⟩ := F.convergence H hu
  obtain ⟨B,hv,hs⟩ := H.limit_support x hx
  exact ⟨x,hx,⟨B,hs,hv⟩,F.normalized_limit H hx,he,smooth_limit H hx ht⟩

/-- Under the estimates in Theorem 1.3 the limit has support function one. -/
theorem Evolution.round_convergence (F : Evolution hk p (fun _ : Sphere n => 1) z)
    (H : (Model n hk).Bounds (z '' Ici 0)) (hp : 1 < p) :
    SmoothConvergence (fun t => extend ((Model n hk).S (z t))) (extend (1 : C(Sphere n, ℝ))) ∧
    SmoothConvergence (fun t => inverseGauss ((Model n hk).S (z t)))
      (inverseGauss (1 : C(Sphere n, ℝ))) := by
  obtain ⟨x,hx,_,hm,he,ht⟩ := F.smooth_convergence H hp
  have h : (Model n hk).S x = 1 :=
    ContinuousMap.coe_injective (unit_on_closure H hx hk F.dim hp he hm)
  rwa [h] at ht

end Orbit
end RadiiFlow
