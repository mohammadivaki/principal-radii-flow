module

public import RadiiFlow.EntropyMixed

/-! # The mixed-volume bounds in Remark 2.8(1) -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real ConvexBody
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Introduction

namespace RadiiFlow.Entropy

variable {n k : ℕ} {a b : ℝ} {h σ φ : Profile n}
    {B U : WeakLimit.Support (Ambient n) n}

/-- Inclusion of the two convex bodies follows from the inequalities
between their support functions. Apply monotonicity of the mixed volume. -/
theorem mixed_monotone (hkn : k ≤ n) (hB : B.Strict) (hU : U.Strict)
    (hle : ∀ u, bodyH B u ≤ bodyH U u) :
    mixed (dω n) (bodyH B) (bodyS k B) ≤ mixed (dω n) (bodyH U) (bodyS k U) := by
  have hi : supportBody B ≤ supportBody U := by
    intro x hx u
    exact (hx u).trans (hle u)
  have he := quermassintegralMixed_mono (n-k) hi
  rw [← mixedQuermassintegral_self,← mixedQuermassintegral_self,
    mixed_formula hkn hB hB,mixed_formula hkn hU hU] at he
  exact le_of_mul_le_mul_left he (by positivity)

private def ball (n : ℕ) {r : ℝ} (hr : 0 < r) : WeakLimit.Support (Ambient n) n where
  s _ := r
  smooth _ := contDiffAt_const
  positive _ := hr
  radii _ _ := r
  ordered _ := monotone_const
  principal u := (principal_constant u hr).2

private theorem mixed_ball (hkn : k ≤ n) (ha : 0 < a) :
    mixed (dω n) (bodyH (ball n ha)) (bodyS k (ball n ha)) =
      a ^ (k+1) * (dω n).real univ := by
  have hs : bodyS k (ball n ha) = fun _ => a ^ k := funext fun _ => sigma_const hkn a
  rw [hs,show bodyH (ball n ha) = fun _ => a by rfl,mixed,integral_const,smul_eq_mul,pow_succ]
  ring

/-- Remark 2.8(1). The comparison with concentric balls holds at each
time without a condition on the initial moment. -/
theorem remark_2_8_1 (hkn : k ≤ n)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hs : HasDensity k h σ) (ha : 0 < a) (hh : ∀ u, h u ∈ Icc a b) :
    mixed (dω n) h σ / (dω n).real univ ∈ Icc (a^(k+1)) (b^(k+1)) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have hw := omega_pos (dω n)
  obtain ⟨B,hB,rfl,rfl⟩ := support_of_profile hy (fun u => ha.trans_le (hh u).1) hs
  obtain ⟨u⟩ := directions_nonempty n
  have hb := ha.trans_le ((hh u).1.trans (hh u).2)
  have ha' : (ball n ha).Strict := fun _ _ => ha
  have hb' : (ball n hb).Strict := fun _ _ => hb
  constructor
  · rw [le_div_iff₀ hw,← mixed_ball hkn ha]
    exact mixed_monotone hkn ha' hB (fun v => (hh v).1)
  · rw [div_le_iff₀ hw,← mixed_ball hkn hb]
    exact mixed_monotone hkn hB hb' (fun v => (hh v).2)

/-- The coefficient η contains the integral of 1/φ in its denominator.
The factor below equals one if that integral is the area of the sphere. -/
theorem eta_comparison (hkn : k ≤ n) (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hs : HasDensity k h σ) (ha : 0 < a) (hh : ∀ u, h u ∈ Icc a b) :
    let c := (dω n).real univ / mass (dω n) φ
    RadiiFlow.eta φ h σ ∈ Icc (a^(k+1) * c) (b^(k+1) * c) := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have hw := omega_pos (dω n)
  have hc := mass_pos (dω n) hφ hφ₀
  obtain ⟨hl,hu⟩ := remark_2_8_1 hkn hy hs ha hh
  change mixed (dω n) h σ / mass (dω n) φ ∈ _
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hw).mp hl) hc.le
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hw).mp hu) hc.le

end RadiiFlow.Entropy

