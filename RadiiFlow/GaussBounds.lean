module

public import RadiiFlow.GaussUniform
public import RadiiFlow.UniformBounds

/-! # The estimates for Theorem 1.2 on the maximal interval of existence -/

@[expose] public section
noncomputable section

open Set
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow

variable {n : ℕ} {p : ℝ} {φ : Ambient n → ℝ}

theorem estimates_1_2 (hn : 0 < n) (hp : (n : ℝ)+1 ≤ p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val) :
    EstimatesFor n p φ := by
  intro D z hc h₀ hi hm F
  obtain ⟨a,b,c,d,ha,_,h⟩ := support_density hn le_rfl hp hφ hφ₀ hc h₀ hi hm F
  obtain ⟨f,hf⟩ := datum_lift hφ
  have hfp (u) : 0 < Spherical.Space.S n f u := by rw [hf]; exact hφ₀ u
  have hκ := Gauss.classical_uniform_curvatures hn hp f hfp hc h₀ hi F.cont (F.diff hφ)
  rw [hf] at hκ
  obtain ⟨m,M,h₁,h₂,h'⟩ := hκ F.eqn hm
  exact bounds_of_inverse ha h₁ h₂ (fun t ht u => (h t ht u).1)
    (fun t ht => h' t ht (F.times ht))

end RadiiFlow

