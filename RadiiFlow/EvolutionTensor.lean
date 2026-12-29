module

public import RadiiFlow.EvolutionTensorCircle

/-! # Lemma 2.3. Evolution of the radii matrix and its inverse -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}


variable {k : ℕ} {p t : ℝ} {D : Set ℝ} {z : ℝ → Spherical.Space n}
    {f : Spherical.Space n}

/-- The first two equations of Lemma 2.3, p. 7. We use a principal orthonormal
basis at each point, keep this basis fixed in time, and extend it by radial
parallel transport in space. All entries, including the mixed entries, are
differentiated. The two skew terms vanish by simultaneous diagonalization. -/
theorem lemma_2_3 (hz : DifferentiableAt ℝ z t)
    (hf : NormalizedOn (k+1) p (Spherical.Space.S n f) D (supp z) (dens (k+1) z))
    (ht : t ∈ interior D) :
    ∃ B : Body n, B.Strict ∧ B.s = Spatial.extSupport (z t) ∧
      (∀ a, sigma (k+1) (B.radii a) = dens (k+1) z t a) ∧
      ∀ (u : Directions n) (i j : Fin n),
        HasDerivAt (fun s => timeMatrix B u z s i j)
          (L B u (k+1) p f i j (shape B u) +
            reaction B u (k+1) p f i j (rateAt (k+1) f z t)) t ∧
        HasDerivAt (fun s => inverse (timeMatrix B u z s) i j)
          (L B u (k+1) p f i j (inverse ∘ shape B u) +
            inverseReaction B u (k+1) p f i j (rateAt (k+1) f z t)) t := by
  obtain ⟨B,hs,hb,hσ⟩ := support_at_time hf (interior_subset ht)
  exact ⟨B,hs,hb,hσ,fun u i j =>
    ⟨radii B u k f i j hz.hasDerivAt hf ht hb hσ,
      curvatures B u k f i j hz.hasDerivAt hf ht hb hs hσ⟩⟩

end RadiiFlow.EvolutionTensor
