module

public import RadiiFlow.LossInitial

/-! # Example 4.1. Loss of smooth strict convexity

We use short-time existence for (4.1) with continuous dependence on the
initial support function. The conclusion excludes all classical strictly
convex support function solutions up to a later time, including those for
which rotational symmetry is not assumed. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow.Estimates

variable {n k : ℕ} {p T : ℝ} {G : ℝ → Plane → ℝ}

theorem meridian_continuous_dependence
    (hs : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ContDiff ℝ ∞ (G ε)) {t : ℝ}
    (hc : ContinuousWithinAt (fun ε => G ε (0,t)) (Ici 0) 0)
    (hd : ContinuousWithinAt (fun ε => dx (dx (G ε)) (0,t)) (Ici 0) 0) :
    ContinuousWithinAt (fun ε => meridian (slice (inLatitude (G ε)) t) 0) (Ici 0) 0 := by
  have he : (fun ε => meridian (slice (inLatitude (G ε)) t) 0) =ᶠ[𝓝[≥] (0:ℝ)]
      (fun ε => G ε (0,t) + dx (dx (G ε)) (0,t)) := by
    filter_upwards [hs] with ε hε
    simp only [meridian_inLatitude hε,meridianHeight,parallelHeight,sin_zero,zero_mul,sub_zero,
      zero_pow (by decide : 2 ≠ 0),one_mul]
  exact (hc.add hd).congr_of_eventuallyEq he (he.self_of_nhdsWithin self_mem_Ici)

/-- The only analytic inputs are a common existence interval for the
rotational scalar equation and continuity of the value and second height
derivative at the equator. The perturbation and lifetime bound may both
be taken smaller than any prescribed δ > 0. -/
theorem example_4_1_no_continuation
    (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Sphere n)
    (hT : 0 < T) (G : ℝ → Plane → ℝ)
    (hs : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ContDiff ℝ ∞ (G ε))
    (hi : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ z ∈ Icc (-1:ℝ) 1, G ε (z,0) = profile (arcsin z) + ε)
    (he : ∀ᶠ ε in 𝓝[≥] (0:ℝ), RotationalEquation n k p T (inLatitude (G ε)))
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ContinuousWithinAt (fun ε => G ε (0,t)) (Ici 0) 0 ∧
      ContinuousWithinAt (fun ε => dx (dx (G ε)) (0,t)) (Ici 0) 0) :
    ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioo (0:ℝ) δ, ∃ t ∈ Ioo (0:ℝ) (min T δ),
      (∃ K : Set (Space n), IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧
        Support.IsSupport K (rotational a (perturbed ε))) ∧
      HasDensity k (rotational a (perturbed ε)) (rotational a (symmetricRadius n k (perturbed ε))) ∧
      solution a (G ε) 0 = rotational a (perturbed ε) ∧
      (∃ r ∈ Ioo (0:ℝ) t, ExpandsOn k p (rotational a (weight (p+k-1))) (Icc 0 r)
        (solution a (G ε)) (density a (G ε) k)) ∧
      (∃ s ∈ Ioo (0:ℝ) t, meridian (slice (inLatitude (G ε)) s) 0 = 0) ∧
      meridian (slice (inLatitude (G ε)) t) 0 < 0 ∧
      (¬ ∃ K : Set (Space n), Support.IsSupport K (solution a (G ε) t)) ∧
      ¬ ∃ F S : ℝ → Profile n, F 0 = rotational a (perturbed ε) ∧
        ExpandsOn k p (rotational a (weight (p+k-1))) (Icc 0 t) F S ∧
        ContinuousOn F.uncurry (slab (Sphere n) t) ∧
        ContinuousOn S.uncurry (slab (Sphere n) t) := by
  intro δ hδ
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  obtain ⟨E,hE,hreg⟩ := (nhdsGT_basis _).mem_iff.mp (hs.filter_mono hle)
  obtain ⟨ε,hε,t,ht,he',hi',hK,hd,hz,hneg,hno⟩ :=
    example_4_1 hk hkn hp a hT (fun ε => inLatitude (G ε))
      (hs.mono fun _ h => inLatitude_smooth h) (hi.mono fun _ h => initial_inLatitude h) he
      (hc.mono fun _ h => meridian_continuous_dependence hs h.1 h.2)
      (min E δ) (lt_min hE hδ)
  obtain ⟨hεE,hεδ⟩ := lt_min_iff.mp hε.2
  obtain ⟨htT,ht'⟩ := lt_min_iff.mp ht.2
  have hsε : ContDiff ℝ ∞ (G ε) := hreg ⟨hε.1,hεE⟩
  have h₀ : solution a (G ε) 0 = rotational a (perturbed ε) := congrArg (rotational a) hi'
  rw [hi'] at hK hd
  refine ⟨ε,⟨hε.1,hεδ⟩,t,⟨ht.1,lt_min htT (lt_min_iff.mp ht').2⟩,hK,hd,h₀,
    strictly_convex_interval a ⟨k,hkn⟩ hsε he' hε.1 hi' ⟨ht.1,htT⟩,hz,hneg,hno,?_⟩
  rintro ⟨F,S,hF,hsol,cf,cs⟩
  exact no_strict_continuation hk hkn hsε he' ⟨ht.1,htT⟩ hneg hsol cf cs (h₀.trans hF.symm)

end RadiiFlow.Loss
