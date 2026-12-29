module

public import RadiiFlow.EntropyCriticalCore
public import RadiiFlow.EntropyMixed
public import ChristoffelMinkowski.OrbitLimit

/-! # Uniqueness of the normalized soliton in §3

For the uniqueness cited in the paper we combine the mixed-volume inequality
with equality in Young's inequality. Equal moments fix the dilation, also at p = k + 1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Entropy

variable {n k : ℕ} {φ h g : Profile n} {p a b : ℝ} {B U : WeakLimit.Support (Ambient n) n}

/-- Compare B with a body U having the same moment and at least as large a mixed volume.
Minkowski's and Young's inequalities are then both equalities. -/
theorem equal_of_mixed_le (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hB : B.Strict) (hU : U.Strict)
    (he : ∀ u, RadiiFlow.rate p (φ u) (bodyH B u) (bodyS k B u) = a)
    (hm : moment (dω n) φ p (bodyH B) = moment (dω n) φ p (bodyH U))
    (hv : mixed (dω n) (bodyH B) (bodyS k B) ≤ mixed (dω n) (bodyH U) (bodyS k U)) :
    bodyH B = bodyH U := by
  obtain ⟨u⟩ := directions_nonempty n
  have ha : 0 < a :=
    (mul_pos (mul_pos (hφ₀ u) (Real.rpow_pos_of_pos (B.positive u) _))
      (positive_bodyS hkn hB u)).trans_eq (he u)
  have he' : ∀ x, φ x * bodyH B x ^ (1 - p) * bodyS k B x = a := he
  have hσ := density_cont_of_rate hφ hφ₀ (continuous_bodyH B) B.positive he'
  have hy := young_comparison hφ hφ₀ (continuous_bodyH B) B.positive (continuous_bodyH U)
    U.positive hσ hp ha he' hm
  apply hy.2 inferInstance
  have h₁ : 0 ≤ mixed (dω n) (bodyH B) (bodyS k B) :=
    integral_nonneg (fun x => mul_nonneg (B.positive x).le (positive_bodyS hkn hB x).le)
  have h₂ : 0 ≤ mixed (dω n) (bodyH U) (bodyS k B) :=
    integral_nonneg (fun x => mul_nonneg (U.positive x).le (positive_bodyS hkn hB x).le)
  apply le_of_pow_le_pow_left₀ (n := k+1) (by omega) h₂
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left hv (pow_nonneg h₁ _)).trans (mixed_inequality hk hkn hB hU)

/-- Normalized solutions of (1.5) coincide for p > 1. The constants need not
be known to coincide in advance. -/
theorem body_uniqueness (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hB : B.Strict) (hU : U.Strict)
    (he : ∀ u, RadiiFlow.rate p (φ u) (bodyH B u) (bodyS k B u) = a)
    (hg : ∀ u, RadiiFlow.rate p (φ u) (bodyH U u) (bodyS k U u) = b)
    (hm : moment (dω n) φ p (bodyH B) = moment (dω n) φ p (bodyH U)) :
    bodyH B = bodyH U := by
  rcases le_total (mixed (dω n) (bodyH B) (bodyS k B))
      (mixed (dω n) (bodyH U) (bodyS k U)) with hle | hle
  · exact equal_of_mixed_le hk hkn hp hφ hφ₀ hB hU he hm hle
  · exact (equal_of_mixed_le hk hkn hp hφ hφ₀ hU hB hg hm.symm hle).symm

theorem critical_uniqueness (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hB : B.Strict) (hU : U.Strict)
    (he : ∀ u, RadiiFlow.rate ((k:ℝ)+1) (φ u) (bodyH B u) (bodyS k B u) = a)
    (hg : ∀ u, RadiiFlow.rate ((k:ℝ)+1) (φ u) (bodyH U u) (bodyS k U u) = b)
    (hm : moment (dω n) φ ((k:ℝ)+1) (bodyH B) = moment (dω n) φ ((k:ℝ)+1) (bodyH U)) :
    bodyH B = bodyH U :=
  body_uniqueness hk hkn (by simpa using (Nat.cast_pos (α := ℝ)).mpr hk) hφ hφ₀ hB hU he hg hm

theorem soliton_unique (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hz : ∃ z : Spherical.Space n, ⇑(Spherical.Space.S n z) = g)
    (he : Soliton k p φ h a) (hg : Soliton k p φ g b)
    (hm : moment (dω n) φ p h = moment (dω n) φ p g) : h = g := by
  obtain ⟨hh,_,s,hs,he⟩ := he
  obtain ⟨hg,_,t,ht,he'⟩ := hg
  obtain ⟨B,hB,rfl,rfl⟩ := support_of_profile hy hh hs
  obtain ⟨U,hU,rfl,rfl⟩ := support_of_profile hz hg ht
  exact body_uniqueness hk hkn hp hφ hφ₀ hB hU he he' hm

/-- With constant datum the support is constant, by the mixed-volume bounds
in the two orders and the strict increase of x ↦ x^(p−1). -/
theorem constant_soliton (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (he : Soliton k p (fun _ => 1) h a) : ∃ r : ℝ, 0 < r ∧ ∀ u, h u = r := by
  let : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨hh,ha,s,hs,he⟩ := he
  obtain ⟨B,hB,rfl,rfl⟩ := support_of_profile hy hh hs
  exact constant_of_mean_le (continuous_bodyH B) hh hp ha he (covariance_bound hk hkn hB)

/-- In Theorem 1.3 the preserved moment fixes the radius at one. -/
theorem unit_soliton (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (he : Soliton k p (fun _ => 1) h a)
    (hm : moment (dω n) (fun _ => 1) p h = mass (dω n) (fun _ => 1)) :
    h = fun _ => 1 := by
  let : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨r,hr,hc⟩ := constant_soliton hk hkn hp hy he
  rw [funext hc] at hm ⊢
  simp only [moment, mass, div_one, integral_const, smul_eq_mul] at hm
  have hpow : r ^ p = (1:ℝ) ^ p := by
    rw [Real.one_rpow]
    exact mul_left_cancel₀ (omega_pos (dω n)).ne' hm
  rw [(Real.rpow_left_inj hr.le zero_le_one (by linarith : p ≠ 0)).mp hpow]

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set E} {A : SupportSpace E n k} {y z : E}

theorem lift_limit (H : A.Bounds Y) (hy : y ∈ closure Y) :
    ∃ w : Spherical.Space n, ⇑(Spherical.Space.S n w) = ⇑(A.S y) := by
  obtain ⟨B,hB,_⟩ := H.limit_support y hy
  obtain ⟨w,hw⟩ := Spherical.Space.lift (A.S y) (by rw [← hB]; exact B.smooth)
  exact ⟨w,by rw [hw]⟩

/-- Two solitons in the orbit closure with the same moment coincide. -/
theorem unique_on_closure (H : A.Bounds Y) (hy : y ∈ closure Y) (hz : z ∈ closure Y)
    (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (he : Soliton k p φ (A.S y) a) (hg : Soliton k p φ (A.S z) b)
    (hm : moment (dω n) φ p (A.S y) = moment (dω n) φ p (A.S z)) : y = z := by
  apply A.injective
  ext u
  exact congrFun (soliton_unique hk hkn hp hφ hφ₀ (lift_limit H hy) (lift_limit H hz) he hg hm) u

theorem unit_on_closure (H : A.Bounds Y) (hy : y ∈ closure Y)
    (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p)
    (he : Soliton k p (fun _ => 1) (A.S y) a)
    (hm : moment (dω n) (fun _ => 1) p (A.S y) = mass (dω n) (fun _ => 1)) :
    ⇑(A.S y) = fun _ => 1 :=
  unit_soliton hk hkn hp (lift_limit H hy) he hm

end Closure
end RadiiFlow.Entropy
