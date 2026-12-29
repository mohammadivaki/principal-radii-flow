module

public import RadiiFlow.LossBody

/-! # Example 4.1 on the sphere

The construction and the sign of the initial time derivative are unconditional.
For the short-time family in (4.1) we assume smooth extensions in latitude
and time and continuous dependence at the unperturbed profile. Only continuity
of the equatorial meridian radius at a fixed small positive time is used. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Homotopy ChristoffelMinkowski.Spherical

variable {n k : ℕ} {p T : ℝ}

/-- Equation (4.1) in latitude coordinates for an axially symmetric solution.
At either pole both radii have the meridian value. -/
def RotationalEquation (n k : ℕ) (p T : ℝ) (H : Plane → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ θ : ℝ, |θ| ≤ π / 2 →
    HasDerivWithinAt (fun s => H (θ,s))
      (speed n k p (weight (p+k-1)) (slice H t) θ) (Ico 0 T) t

theorem RotationalEquation.initial {H : Plane → ℝ} (he : RotationalEquation n k p T H)
    (hT : 0 < T) : InitialEquation n k p H := by
  filter_upwards [belt_nhds] with θ hθ
  have hd := he 0 ⟨le_rfl,hT⟩ θ (by linarith [pi_pos])
  exact hd.mono_of_mem_nhdsWithin (mem_of_superset ((nhdsGT_basis _).mem_of_mem hT)
    Ioo_subset_Ico_self)

/-- The unperturbed body and the weight on pp. 15–16. -/
theorem example_4_1_data (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Sphere n) :
    (∀ u, 0 < rotational a (weight (p+k-1)) u) ∧
    deriv (weight (p+k-1)) 0 = 0 ∧
    meridian (fun θ => weight (p+k-1) θ ^ (1 / (p+k-1) : ℝ)) 0 < 0 ∧
    (∃ K : Set (Space n), IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧
      Support.IsSupport K (rotational a profile)) ∧
    (∀ u, 0 < rotational a (symmetricRadius n k profile) u) ∧
    meridian profile 0 = 0 ∧
    meridian (speed n k p (weight (p+k-1)) profile) 0 < 0 := by
  obtain ⟨hd,hneg⟩ := weight_condition hp
  refine ⟨fun _ => weight_pos _ _,hd,hneg,?_,fun u =>
    initial_sigma_pos hk hkn (latitude_bound a u),?_,meridian_speed_neg hk hkn hp⟩
  · simpa only [perturbed_zero] using perturbed_body a (le_refl (0:ℝ))
  · rw [meridian_profile,radius_belt (by rw [abs_zero]; positivity)]

/-- For any such family of solutions one of the smooth, strictly convex
initial bodies has a vanishing meridian radius at a positive time. At a later
time before T the solution cannot be the support function of any body. -/
theorem example_4_1 (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Sphere n)
    (hT : 0 < T) (H : ℝ → Plane → ℝ)
    (hs : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ContDiff ℝ ∞ (H ε))
    (hi : ∀ᶠ ε in 𝓝[≥] (0:ℝ), slice (H ε) 0 = perturbed ε)
    (he : ∀ᶠ ε in 𝓝[≥] (0:ℝ), RotationalEquation n k p T (H ε))
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ContinuousWithinAt (fun ε => meridian (slice (H ε) t) 0) (Ici 0) 0) :
    ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioo (0:ℝ) δ, ∃ t ∈ Ioo (0:ℝ) (min T δ),
      RotationalEquation n k p T (H ε) ∧ slice (H ε) 0 = perturbed ε ∧
      (∃ K : Set (Space n), IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧
        Support.IsSupport K (rotational a (slice (H ε) 0))) ∧
      HasDensity k (rotational a (slice (H ε) 0))
        (rotational a (symmetricRadius n k (slice (H ε) 0))) ∧
      (∃ s ∈ Ioo (0:ℝ) t, meridian (slice (H ε) s) 0 = 0) ∧
      meridian (slice (H ε) t) 0 < 0 ∧
      ¬ ∃ K : Set (Space n), Support.IsSupport K (rotational a (slice (H ε) t)) := by
  intro δ hδ
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  obtain ⟨E,hE,hflow⟩ := (nhdsGT_basis _).mem_iff.mp (he.filter_mono hle)
  have he₀ := (he.self_of_nhdsWithin self_mem_Ici).initial hT
  obtain ⟨ε,hε,t,ht,h₀,_,_,hz,hneg,hno⟩ :=
    example_4_1_of_continuous_dependence hk hkn hp H hs hi he₀ hc
      (min E (min T δ)) (lt_min hE (lt_min hT hδ))
  have hε' := lt_min_iff.mp hε.2
  refine ⟨ε,⟨hε.1,(lt_min_iff.mp hε'.2).2⟩,t,⟨ht.1,(lt_min_iff.mp ht.2).2⟩,
    hflow ⟨hε.1,hε'.1⟩,h₀,?_,?_,hz,hneg,?_⟩
  · rw [h₀]
    exact perturbed_body a hε.1.le
  · rw [h₀]
    exact perturbed_density ⟨k,hkn⟩ a k hε.1
  · rintro ⟨K,hK⟩
    exact hno (meridian_of_support ⟨k,hkn⟩ a hK)

end RadiiFlow.Loss
