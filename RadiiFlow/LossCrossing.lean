module

public import RadiiFlow.LossSupport

/-! # Example 4.1. From the degenerate profile to nearby strictly convex profiles

The short-time solution and continuous dependence used on p. 16 are explicit
inputs. The calculation uses (4.1) only at initial time for the unperturbed profile. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff

theorem slice_smooth {H : Plane → ℝ} (hs : ContDiff ℝ ∞ H) (t : ℝ) :
    ContDiff ℝ ∞ (slice H t) := hs.comp (contDiff_id.prodMk contDiff_const)

theorem perturbed_zero : perturbed 0 = profile := by
  funext θ
  rw [perturbed,add_zero]

/-- At first contact the meridian radius vanishes. At the later time
a supporting point in the equatorial direction is impossible. -/
theorem crossing {H : Plane → ℝ} {ε t : ℝ} (hs : ContDiff ℝ ∞ H)
    (hi : slice H 0 = perturbed ε) (he : 0 < ε) (ht : 0 < t)
    (hneg : meridian (slice H t) 0 < 0) :
    (∃ s ∈ Ioo (0:ℝ) t, meridian (slice H s) 0 = 0) ∧ ¬ MeridianSupport (slice H t) := by
  have hp : 0 < meridian (slice H 0) 0 := by
    rw [hi,perturbed_meridian]
    exact add_pos_of_nonneg_of_pos (radius_nonneg _) he
  obtain ⟨s,hs',hs₀⟩ := intermediate_value_Icc' ht.le
    (meridian_time_continuous hs 0).continuousOn (show (0:ℝ) ∈ _ from ⟨hneg.le,hp.le⟩)
  have hlo : 0 < s := lt_of_le_of_ne hs'.1 (by
    intro h; subst s; exact hp.ne' hs₀)
  have hhi : s < t := lt_of_le_of_ne hs'.2 (by
    intro h; subst s; exact hneg.ne hs₀)
  exact ⟨⟨s,⟨hlo,hhi⟩,hs₀⟩, fun h => hneg.not_ge (support_meridian_nonneg (slice_smooth hs t) h)⟩

/-- Last step on p. 16. The perturbation is h + ε. For any prescribed upper
bound δ, one can take both the perturbation and the time smaller than δ. -/
theorem example_4_1_of_continuous_dependence
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) {p : ℝ} (hp : 0 < p+k-1)
    (H : ℝ → Plane → ℝ) (hs : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ContDiff ℝ ∞ (H ε))
    (hi : ∀ᶠ ε in 𝓝[≥] (0:ℝ), slice (H ε) 0 = perturbed ε)
    (he : InitialEquation n k p (H 0))
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ContinuousWithinAt (fun ε => meridian (slice (H ε) t) 0) (Ici 0) 0) :
    ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioo (0:ℝ) δ, ∃ t ∈ Ioo (0:ℝ) δ,
      slice (H ε) 0 = perturbed ε ∧ MeridianSupport (slice (H ε) 0) ∧
      (∀ θ : ℝ, |θ| ≤ π / 2 → 0 < slice (H ε) 0 θ ∧
        0 < meridian (slice (H ε) 0) θ ∧ 0 < parallelRadius (slice (H ε) 0) θ) ∧
      (∃ s ∈ Ioo (0:ℝ) t, meridian (slice (H ε) s) 0 = 0) ∧
      meridian (slice (H ε) t) 0 < 0 ∧ ¬ MeridianSupport (slice (H ε) t) := by
  intro δ hδ
  have hδ' : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 δ := (nhdsGT_basis _).mem_of_mem hδ
  have h₀ : slice (H 0) 0 = profile :=
    (hi.self_of_nhdsWithin self_mem_Ici).trans perturbed_zero
  have hn := negative_for_small_time hk hkn hp (hs.self_of_nhdsWithin self_mem_Ici) h₀ he
  obtain ⟨t,ht,htc,htn⟩ := (hδ'.and (hc.and hn)).exists
  have hsmall : ∀ᶠ ε in 𝓝[≥] (0:ℝ), meridian (slice (H ε) t) 0 < 0 :=
    htc.eventually (gt_mem_nhds htn)
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  obtain ⟨ε,hε,hεs,hεi,hεn⟩ := (hδ'.and ((hs.and (hi.and hsmall)).filter_mono hle)).exists
  obtain ⟨hz,hno⟩ := crossing hεs hεi hε.1 ht.1 hεn
  exact ⟨ε,hε,t,ht,hεi,hεi.symm ▸ perturbed_support hε.1.le,
    by rw [hεi]; exact (strict_perturbation hε.1).2.2, hz,hεn,hno⟩

end RadiiFlow.Loss
