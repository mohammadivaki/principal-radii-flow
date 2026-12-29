module

public import RadiiFlow.MainTheorems
public import RadiiFlow.GaussBounds

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open Motion Orbit
variable {n k : ℕ} {p T : ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
  {D J : Set ℝ} {X Y : ℝ → Surface n} {ν μ : ℝ → Sphere n → Sphere n}
  {g : Profile n} {hk : 0 < k} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

/-- Theorem 1.2. For k = n the curvature estimate uses a power of h.
The positive smooth weight is arbitrary. -/
theorem theorem_1_2 (hn : 0 < n) (hp : (n : ℝ) + 1 ≤ p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u) :
    ConvergesToSoliton n p (restrictSphere φ) Z :=
  soliton_of_estimates hn le_rfl hp hφ hφ₀ hZ h₀ (estimates_1_2 hn hp hφ hφ₀)

end RadiiFlow

