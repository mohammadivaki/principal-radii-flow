module

public import RadiiFlow.Path
public import RadiiFlow.Clock
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

variable {n k : ℕ} {p T : ℝ} {H S : ℝ → Profile n} {φ : Profile n}

/-- Recover the right derivative at the initial time by continuity of the
right-hand side. -/
theorem normalized_at_zero (hT : 0 < T) (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hy : Entropy.SmoothPath (Ico 0 T) H)
    (hs : ∀ t ∈ Ico 0 T, HasDensity k (H t) (S t))
    (hh : ∀ t ∈ Ico 0 T, ∀ u, 0 < H t u)
    (hf : NormalizedOn k p φ (Ioo 0 T) H S) :
    NormalizedOn k p φ (Ico 0 T) H S := by
  obtain ⟨ch,cs⟩ := hy.joint hk hkn hs
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) (u : Sphere n) :=
    ((hf t ht).2 u).2.hasDerivAt (isOpen_Ioo.mem_nhds ht)
  let c := fun t => eta φ (H t) (S t)
  have f : Entropy.FlowOn (Ico 0 T) φ p H S c := by
    refine ⟨hφ,hφ₀,ch,hh,cs,?_,?_⟩
    · exact (Entropy.cont_int (μ := dω n) (F := fun t u => H t u * S t u)
        (ch.fun_mul cs)).div_const (Entropy.mass (dω n) φ)
    · intro t ht u
      rw [interior_Ico] at ht
      exact he t ht u
  intro t ht
  refine ⟨hs t ht,fun u => ⟨hh t ht u,?_⟩⟩
  rcases ht.1.eq_or_lt with h|h
  · subst t
    have hu : ContinuousOn (fun s => H s u) (Ico 0 T) :=
      ch.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,mem_univ _⟩)
    have hd : ContinuousOn (fun s => Entropy.rate φ p H S c s u) (Ico 0 T) :=
      f.cont_rate.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx,mem_univ _⟩)
    have he' : Tendsto (fun s => deriv (fun r => H r u) s) (𝓝[>] 0)
        (𝓝 (Entropy.rate φ p H S c 0 u)) := by
      apply ((hd 0 ht).mono Ioo_subset_Ico_self).tendsto.mono_left
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hT)) |>.congr'
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs'
      exact (he s hs' u).deriv.symm
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun r hr => (he r hr u).differentiableAt.differentiableWithinAt)
      ((hu 0 ht).mono Ioo_subset_Ico_self) (Ioo_mem_nhdsGT hT) he').mono Ico_subset_Ici_self
  · exact (he t ⟨h,ht.2⟩ u).hasDerivWithinAt

end RadiiFlow
