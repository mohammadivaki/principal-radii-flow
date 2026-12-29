module

public import RadiiFlow.EntropyMixed

/-! # The uniform estimates for η in Lemma 2.2 -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Entropy

variable {n k : ℕ} {D : Set ℝ} {φ : Profile n} {p t : ℝ} {h σ : ℝ → Profile n}

theorem round_comparison {f s : Profile n} (hk : 0 < k) (hkn : k ≤ n)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = f)
    (hp : ∀ u, 0 < f u) (hs : HasDensity k f s) :
    functional (dω n) (fun _ => 1) k 2 f s ≤
      functional (dω n) (fun _ => 1) k 2 (fun _ => 1) (fun _ => 1) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨B,hB,rfl,rfl⟩ := support_of_profile hy hp hs
  exact round_of_mean (continuous_bodyH B) hp (mean_bound hk hkn hB)

/-- By Lemma 2.1, the initial value is a lower bound for η. This also applies
to the logarithmic normalization. -/
theorem initial_eta_le (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hy : SmoothPath D h) (H : NormalizedOn k p φ D h σ)
    (hm : moment (dω n) φ p (h 0) = mass (dω n) φ) (ht : t ∈ D) (ht₀ : 0 ≤ t) :
    RadiiFlow.eta φ (h 0) (σ 0) ≤ RadiiFlow.eta φ (h t) (σ t) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have HE := flow_of_normalized hk hkn hφ hφ₀ hy H
  have he := lemma_2_1 hk hkn hφ hφ₀ hD hy H h₀ ht ht₀
  have hI := hD.ordConnected.out h₀ ht
  have hM := mass_pos (dω n) hφ hφ₀
  change mixed (dω n) (h 0) (σ 0) / mass (dω n) φ ≤
    mixed (dω n) (h t) (σ t) / mass (dω n) φ
  apply div_le_div_of_nonneg_right _ hM.le
  by_cases hp : p = 0
  · subst p
    have hl := logMoment_conserved HE ht₀ hI
    simp only [functional,ite_true,hl] at he
    exact le_of_mul_le_mul_left he (Real.exp_pos _)
  · have hm' := moment_conserved HE ht₀ hI hm
    simp only [functional,ite_eq_right hp,hm,hm'] at he
    exact le_of_mul_le_mul_right he (Real.rpow_pos_of_pos hM _)

/-- Lemma 2.2. The lower bound is η(0). For the upper bound we use the
quermassintegral comparison in footnote 4 and then the Hölder estimate on p. 6. -/
theorem lemma_2_2 (hk : 0 < k) (hkn : k ≤ n) (hp : 2 ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hy : SmoothPath D h) (H : NormalizedOn k p φ D h σ)
    (hm : moment (dω n) φ p (h 0) = mass (dω n) φ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ D, 0 ≤ t →
      a ≤ RadiiFlow.eta φ (h t) (σ t) ∧ RadiiFlow.eta φ (h t) (σ t) ≤ b := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have HE := flow_of_normalized hk hkn hφ hφ₀ hy H
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hM' (u : Sphere n) : φ u ≤ M := (Real.le_norm_self _).trans (hM u (mem_univ _))
  refine ⟨RadiiFlow.eta φ (h 0) (σ 0), etaUpper (dω n) φ k p M, ?_, ?_⟩
  · exact div_pos (mixed_pos (dω n) (slice_cont HE.conth h₀) (HE.posh _ h₀)
      (slice_cont HE.contσ h₀) ((H 0 h₀).1.pos hkn)) (mass_pos (dω n) hφ hφ₀)
  intro t ht ht₀
  refine ⟨initial_eta_le hk hkn hφ hφ₀ hD h₀ hy H hm ht ht₀, ?_⟩
  have hm' := moment_conserved HE ht₀ (hD.ordConnected.out h₀ ht) hm
  obtain ⟨y,_,_,he⟩ := hy
  exact eta_le hp hφ hφ₀ (slice_cont HE.conth ht) (HE.posh _ ht) hM' hm'
    (round_comparison hk hkn ⟨y t,he t ht⟩ (HE.posh _ ht) (H t ht).1)

end RadiiFlow.Entropy
