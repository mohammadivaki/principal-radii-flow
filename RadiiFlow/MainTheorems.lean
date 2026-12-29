module

public import RadiiFlow.SurfaceLimit
public import RadiiFlow.EstimatesGeneral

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

/-- The conclusion of Theorems 1.1 and 1.2. The maximal motion is
parametrized by the initial labels. The limit is parametrized by its
outer normal. Both the support and the inverse Gauss map converge in
every derivative as the original time approaches its maximal value. -/
def ConvergesToSoliton (k : ℕ) (p : ℝ) (g : Profile n) (Z : Surface n) : Prop :=
  ∃ (X : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n) (L : Surface n) (c : ℝ),
    MaximalMotion k p g Z (Ici 0) X ν ∧
    InitialHypersurface L ∧ Embedding.Outward L id ∧
    Soliton k p g (Embedding.support L) c ∧
    Entropy.moment (dω n) g p (Embedding.support L) = Entropy.mass (dω n) g ∧
    RescaledLimit p g (Ici 0) X (Embedding.support L)

theorem soliton_of_estimates (hk : 0 < k) (hkn : k ≤ n) (hp : (k : ℝ) + 1 ≤ p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (h : EstimatesFor k p φ) : ConvergesToSoliton k p (restrictSphere φ) Z := by
  have hp' : 2 ≤ p := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  obtain ⟨b,hb,hpos,hstrict,he⟩ := Motion.initial_support hZ h₀
  obtain ⟨z,hz⟩ := global_of_estimates hk hkn (by linarith) hφ hφ₀ hb hpos hstrict h
  obtain ⟨f,c,hf,hs,hm,hc⟩ := hz.limit (by linarith)
  obtain ⟨L,hL,ho,hL',_⟩ := realized hf hs
  obtain ⟨D,X,ν,hX,hlim⟩ := hz.to_surface hp' hφ hb hpos hZ he hc
  obtain rfl := hX.infinite hp
  refine ⟨X,ν,L,c,hX,hL,ho,?_⟩
  rw [hL']
  exact ⟨hs,hm,hlim⟩

/-- Theorem 1.1. PositiveRoot is the great-circle form of (2.3). -/
theorem theorem_1_1 (hk : 0 < k) (hkn : k < n) (hp : (k : ℝ)+1 ≤ p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hroot : Estimates.PositiveRoot (p + k - 1) (restrictSphere φ))
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u) :
    ConvergesToSoliton k p (restrictSphere φ) Z :=
  soliton_of_estimates hk hkn.le hp hφ hφ₀ hZ h₀
    (estimates_1_1 hk hkn.le hp hφ hφ₀ hroot)

/-- Theorem 1.3. The normalization is by (1.2). The support function
of the limit is identically one. -/
theorem theorem_1_3 (hk : 0 < k) (hkn : k ≤ n) (hp : 2 < p)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u) :
    ∃ D X ν, MaximalMotion k p (fun _ => 1) Z D X ν ∧
      RescaledLimit p (fun _ => 1) D X (1 : C(Sphere n,ℝ)) := by
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  obtain ⟨b,hb,hpos,hstrict,he⟩ := Motion.initial_support hZ h₀
  obtain ⟨z,hz⟩ := global_of_estimates hk hkn (by linarith) hφ (fun _ => zero_lt_one)
    hb hpos hstrict (estimates_1_3 hk hkn hp.le)
  exact hz.to_surface hp.le hφ hb hpos hZ he
    (hz.evolution.round_convergence hz.estimates.some (by linarith))

end RadiiFlow
