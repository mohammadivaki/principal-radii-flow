module

public import RadiiFlow.EntropySphere
public import RadiiFlow.EntropyBounds
public import ChristoffelMinkowski.SmoothArea
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel

/-! # The mixed-volume comparison in the proof of Lemma 2.2 -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology ConvexBody
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Introduction

namespace RadiiFlow.Entropy

variable {n k : ℕ} {h σ : Profile n}

/-- Restriction of the support function to the unit sphere. -/
def bodyH (B : WeakLimit.Support (Ambient n) n) : Profile n := fun u => B.s u.val

/-- The area density in the normalization of (1.1). -/
def bodyS (k : ℕ) (B : WeakLimit.Support (Ambient n) n) : Profile n :=
  fun u => sigma k (B.radii u)

variable {B U : WeakLimit.Support (Ambient n) n}

theorem continuous_bodyH (B : WeakLimit.Support (Ambient n) n) : Continuous (bodyH B) :=
  Newton.Smooth.cont B.smooth

theorem positive_bodyS (hkn : k ≤ n) (hB : B.Strict) (u : Sphere n) :
    0 < bodyS k B u := sigma_pos hkn (hB u)

theorem support_of_profile (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hp : ∀ u, 0 < h u) (hs : HasDensity k h σ) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.Strict ∧ bodyH B = h ∧ bodyS k B = σ := by
  obtain ⟨y,rfl⟩ := hy
  choose r hr he using hs
  let B : WeakLimit.Support (Ambient n) n :=
    { s := extend (Spherical.Space.S n y)
      smooth := Spherical.Space.smooth y
      positive := fun u => by rw [extend_dir]; exact hp u
      radii := fun u => r u ∘ Tuple.sort (r u)
      ordered := fun u => Tuple.monotone_sort _
      principal := fun u => by
        simp only [extend_dir]
        exact ((hr u).reorder (Tuple.sort _)).2 }
  refine ⟨B,fun u _ => (hr u).1 _,?_,?_⟩
  · funext u
    exact extend_dir _ u
  · funext u
    change sigma k (fun i => r u ((Tuple.sort (r u)) i)) = σ u
    rw [← he u, sigma, sigma, pk_perm k (r u) (Tuple.sort (r u))]

def unitSupport (n : ℕ) : WeakLimit.Support (Ambient n) n where
  s _ := 1
  smooth _ := contDiffAt_const
  positive _ := one_pos
  radii _ _ := 1
  ordered _ := monotone_const
  principal u := (principal_constant u one_pos).2

theorem unitSupport_strict (n : ℕ) : (unitSupport n).Strict := fun _ _ => one_pos

theorem unitSupport_density (hkn : k ≤ n) : bodyS k (unitSupport n) = fun _ => 1 := by
  funext u
  change sigma k (fun _ : Fin n => (1 : ℝ)) = 1
  rw [sigma_const hkn, one_pow]

theorem mixed_formula (hkn : k ≤ n) (hB : B.Strict) (hU : U.Strict) :
    mixedQuermassintegral (n-k) (supportBody B) (supportBody U) =
      ((n:ℝ)+1)⁻¹ * mixed (dω n) (bodyH U) (bodyS k B) := by
  rw [mixed_quermass_supportBody B hB (Nat.sub_le n k), Nat.sub_sub_self hkn,
    Nat.choose_symm hkn]
  simp only [supportBody_sphere U hU, bodyH, bodyS, mixed, sigma, dω]

/-- Minkowski's mixed-volume inequality with exactly the sphere integrals in (1.4). -/
theorem mixed_inequality (hk : 0 < k) (hkn : k ≤ n) (hB : B.Strict) (hU : U.Strict) :
    mixed (dω n) (bodyH B) (bodyS k B) ^ k * mixed (dω n) (bodyH U) (bodyS k U) ≤
      mixed (dω n) (bodyH U) (bodyS k B) ^ (k+1) := by
  have ht := quermassintegralMixed_genMinkowski (n := n+1) (i := k+1)
    (by omega) (by omega) (supportBody B) (supportBody U)
  rw [show n+1-(k+1)=n-k by omega, Nat.add_sub_cancel, ← mixedQuermassintegral_self,
    ← mixedQuermassintegral_self, mixed_formula hkn hB hB, mixed_formula hkn hU hU,
    mixed_formula hkn hB hU, mul_pow, mul_pow] at ht
  apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)⁻¹ ^ (k+1) by positivity)
  convert ht using 1
  ring

/-- This is the quermassintegral comparison in footnote 4, with the unit ball
in the first slot of Minkowski's inequality. -/
theorem mean_bound (hk : 0 < k) (hkn : k ≤ n) (hB : B.Strict) :
    (dω n).real univ ^ k * mixed (dω n) (bodyH B) (bodyS k B) ≤
      (∫ x, bodyH B x ∂dω n) ^ (k+1) := by
  have ht := mixed_inequality hk hkn (unitSupport_strict n) hB
  rw [unitSupport_density hkn, show bodyH (unitSupport n) = fun _ => 1 by rfl] at ht
  simpa [mixed,integral_const] using ht

theorem density_mean_bound (hk : 0 < k) (hkn : k ≤ n) (hB : B.Strict) :
    mixed (dω n) (bodyH B) (bodyS k B) ^ k * (dω n).real univ ≤
      (∫ x, bodyS k B x ∂dω n) ^ (k+1) := by
  have ht := mixed_inequality hk hkn hB (unitSupport_strict n)
  rw [unitSupport_density hkn, show bodyH (unitSupport n) = fun _ => 1 by rfl] at ht
  simpa [mixed,integral_const] using ht

theorem covariance_bound (hk : 0 < k) (hkn : k ≤ n) (hB : B.Strict) :
    (dω n).real univ * mixed (dω n) (bodyH B) (bodyS k B) ≤
      (∫ x, bodyH B x ∂dω n) * (∫ x, bodyS k B x ∂dω n) := by
  have hh : 0 ≤ ∫ x, bodyH B x ∂dω n :=
    integral_nonneg (fun x => (B.positive x).le)
  have hs : 0 ≤ ∫ x, bodyS k B x ∂dω n :=
    integral_nonneg (fun x => (positive_bodyS hkn hB x).le)
  have hv : 0 ≤ mixed (dω n) (bodyH B) (bodyS k B) :=
    integral_nonneg (fun x => mul_nonneg (B.positive x).le (positive_bodyS hkn hB x).le)
  have ht := mul_le_mul (mean_bound hk hkn hB) (density_mean_bound hk hkn hB)
    (mul_nonneg (pow_nonneg hv _) measureReal_nonneg) (pow_nonneg hh _)
  apply le_of_pow_le_pow_left₀ (n := k+1) (by omega) (mul_nonneg hh hs)
  simp only [mul_pow]
  convert ht using 1
  ring

end RadiiFlow.Entropy
