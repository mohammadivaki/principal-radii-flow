module

public import RadiiFlow.EntropyComparison
public import RadiiFlow.EstimatesConstants

/-! # Bounds for the support, the distance and η in Lemmas 2.9 and 2.10 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Spherical.Newton Homotopy Parabolic
variable {n k : ℕ} {u : Directions n} {B : WeakLimit.Support (Ambient n) n}
    {z : ℝ → Spherical.Space n} {t p a b ε : ℝ} {D : Set ℝ} {φ : Profile n}

/-- Remark 2.8(1), with the coefficient in (1.4) for a general weight. -/
theorem eta_from_bounds (hk : k ≤ n) (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hf : NormalizedOn k p φ D (supp z) (dens k z)) (ha : 0 < a) (hb : 0 < b)
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ e E : ℝ, 0 < e ∧ 0 < E ∧ ∀ t ∈ D, 0 ≤ t →
      eta φ (supp z t) (dens k z t) ∈ Icc e E := by
  let : Nonempty (Sphere n) := directions_nonempty _
  let c := (dω n).real univ / Entropy.mass (dω n) φ
  have hc : 0 < c := div_pos (Entropy.omega_pos _) (Entropy.mass_pos _ hφ hφ₀)
  exact ⟨a^(k+1) * c,b^(k+1) * c,by positivity,by positivity,fun t ht ht₀ =>
    Entropy.eta_comparison hk hφ hφ₀ ⟨z t,rfl⟩ (hf t ht).1 ha (hh t ht ht₀)⟩

namespace Spatial

/-- At a minimum of the support function the position is normal to the surface. -/
theorem distance_at_minimum (hb : B.s = extSupport (z t)) (hh : 0 < supp z t u)
    (hm : ∀ v, supp z t u ≤ supp z t v) :
    distanceSq z (t,u) = (supp z t u)^2 := by
  let e := basis B u
  have hg (i) : component B.s u e i = 0 := by
    obtain ⟨he,d,hd,hd',_⟩ := full_support_jet u B hb i
    have hu : IsLocalMin (fun s => supp z t (point u e i s)) 0 :=
      Eventually.of_forall fun s => by dsimp only; rw [he]; exact hm _
    exact hd.symm.trans (hu.hasDerivAt_eq_zero hd'.self_of_nhds)
  simp [distance_eq e hb hh,hg]

/-- The distance bounds of Lemma 2.10 imply the support bounds of Lemma 2.9. -/
theorem support_of_distance (hb : B.s = extSupport (z t)) (hh : ∀ v, 0 < supp z t v)
    (hr : ∀ v, distanceSq z (t,v) ∈ Icc ε (1/ε)) (x : Directions n) :
    supp z t x ∈ Icc (Real.sqrt ε) (Real.sqrt (1/ε)) := by
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ _⟩
    (Spherical.Space.S n (z t)).continuous.continuousOn
  constructor
  · have hl := (hr v).1
    rw [distance_at_minimum hb (hh v) (fun _ => hv (mem_univ _))] at hl
    have h := Real.sqrt_le_sqrt hl
    rw [Real.sqrt_sq (hh v).le] at h
    exact h.trans (hv (mem_univ x))
  · have hu : (supp z t x)^2 ≤ 1/ε := by
      apply le_trans _ (hr x).2
      rw [distance_eq (basis B x) hb (hh x)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h := Real.sqrt_le_sqrt hu
    rwa [Real.sqrt_sq (hh x).le] at h

end Spatial

end RadiiFlow.Estimates

