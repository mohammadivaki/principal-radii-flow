module

public import ChristoffelMinkowski.Comparison
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Principal radii and the speed in (1.1)–(1.5)

A principal frame represents the quadratic form evaluated on every unit tangent
vector by second differentiation along the corresponding great circle.
The polynomial in this paper has value one on the unit sphere.
-/

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

abbrev Space (n : ℕ) := Ambient n
abbrev Sphere (n : ℕ) := Directions n
abbrev dω (n : ℕ) := area n
abbrev Profile (n : ℕ) := Sphere n → ℝ

variable {n k : ℕ} {p a b : ℝ} {h g s z φ : Profile n}

/-- The normalized elementary symmetric polynomial, for either radii or curvatures. -/
def sigma (k : ℕ) (r : Fin n → ℝ) : ℝ := pk k r / (n.choose k : ℝ)

theorem sigma_const (hkn : k ≤ n) (a : ℝ) :
    sigma k (fun _ : Fin n => a) = a ^ k := by
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  rw [sigma, pk_const, mul_div_cancel_left₀ _ hc.ne']

theorem sigma_pos {r : Fin n → ℝ} (hkn : k ≤ n) (hr : ∀ i, 0 < r i) :
    0 < sigma k r :=
  div_pos (pk_pos hkn hr) (Nat.cast_pos.mpr (Nat.choose_pos hkn))

theorem sigma_scale (k : ℕ) (a : ℝ) (r : Fin n → ℝ) :
    sigma k (fun i => a * r i) = a ^ k * sigma k r := by
  rw [sigma, pk_scale, sigma, mul_div_assoc]

/-- In (1.1), E_{n-k}/E_n is the normalized σ_k of the reciprocal curvatures. -/
theorem curvature_ratio {κ : Fin n → ℝ} (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i) :
    sigma (n-k) κ / sigma n κ = sigma k (fun i => (κ i)⁻¹) := by
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have ht := pk_pos (le_refl n) hκ
  simp only [sigma, Nat.choose_symm hkn, Nat.choose_self, Nat.cast_one, div_one,
    ← pk_inv_mul_top hkn hκ]
  field_simp

/-- At each normal, s is σ_k of the eigenvalues of ∇²h + hg. -/
def HasDensity (k : ℕ) (h s : Profile n) : Prop :=
  ∀ u, ∃ r : Fin n → ℝ, PrincipalRadii h u r ∧ sigma k r = s u

theorem HasDensity.pos (hs : HasDensity k h s) (hkn : k ≤ n) (u : Sphere n) : 0 < s u := by
  obtain ⟨r, hr, he⟩ := hs u
  rw [← he]
  exact sigma_pos hkn hr.1

theorem HasDensity.scale (hs : HasDensity k h s) (ha : 0 < a) :
    HasDensity k (fun u => a * h u) (fun u => a ^ k * s u) := by
  intro u
  obtain ⟨r, hr, he⟩ := hs u
  exact ⟨_, hr.scale ha, by rw [sigma_scale, he]⟩

theorem HasDensity.constant (hkn : k ≤ n) (ha : 0 < a) :
    HasDensity (n := n) k (fun _ => a) (fun _ => a ^ k) :=
  fun u => ⟨_, principal_constant u ha, sigma_const hkn a⟩

/-- Comparison at a point of internal tangency. -/
theorem HasDensity.contact (hs : HasDensity k h s) (hz : HasDensity k g z)
    (hle : ∀ u, h u ≤ g u) {u : Sphere n} (he : h u = g u) : s u ≤ z u := by
  obtain ⟨r, hr, er⟩ := hs u
  obtain ⟨R, hR, eR⟩ := hz u
  have hm : ∀ v, h v - g v ≤ h u - g u := by
    intro v
    rw [he, sub_self]
    exact sub_nonpos.mpr (hle v)
  rw [← er, ← eR, sigma, sigma, ← pk_perm k r (Tuple.sort r), ← pk_perm k R (Tuple.sort R)]
  refine div_le_div_of_nonneg_right (pk_mono k (fun i => (hr.1 _).le) ?_) (by positivity)
  intro j
  simpa only [he, sub_self, add_zero] using hr.compare hR hm j

theorem HasDensity.unique (hs : HasDensity k h s) (hz : HasDensity k h z) : s = z := by
  funext u
  exact le_antisymm (hs.contact hz (fun _ => le_rfl) rfl) (hz.contact hs (fun _ => le_rfl) rfl)

/-- The normal velocity in (1.3). -/
def speed (p : ℝ) (φ h s : ℝ) := φ * h ^ (2 - p) * s

/-- The quotient of the speed by the support function. -/
def rate (p : ℝ) (φ h s : ℝ) := φ * h ^ (1 - p) * s

theorem speed_eq (p φ s : ℝ) (ha : 0 < a) : speed p φ a s = rate p φ a s * a := by
  rw [speed, rate, show (2:ℝ) - p = (1-p)+1 by ring, Real.rpow_add_one ha.ne']
  ring

theorem rate_scale {c : ℝ} (hc : 0 < c) (ha : 0 < a) (k : ℕ) (p φ s : ℝ) :
    rate p φ (c*a) (c^k*s) = c ^ (1 + (k:ℝ) - p) * rate p φ a s := by
  rw [rate, rate, Real.mul_rpow hc.le ha.le, show 1 + (k:ℝ) - p = (1-p) + k by ring,
    Real.rpow_add hc, Real.rpow_natCast]
  ring

/-- Equation (1.5), with its positive constant. -/
def Soliton (k : ℕ) (p : ℝ) (φ h : Profile n) (c : ℝ) : Prop :=
  (∀ u, 0 < h u) ∧ 0 < c ∧
  ∃ s, HasDensity k h s ∧ ∀ u, rate p (φ u) (h u) (s u) = c

/-- Equation (1.3) on the time set I. -/
def ExpandsOn (k : ℕ) (p : ℝ) (φ : Profile n) (I : Set ℝ)
    (H S : ℝ → Profile n) : Prop :=
  ∀ t ∈ I, HasDensity k (H t) (S t) ∧ ∀ u, 0 < H t u ∧
    HasDerivWithinAt (fun r => H r u) (speed p (φ u) (H t u) (S t u)) I t

/-- The coefficient of h in (1.4). -/
def eta (φ h s : Profile n) : ℝ :=
  (∫ u, h u * s u ∂dω n) / (∫ u, 1 / φ u ∂dω n)

/-- Equation (1.4) on the time set I. -/
def NormalizedOn (k : ℕ) (p : ℝ) (φ : Profile n) (I : Set ℝ)
    (H S : ℝ → Profile n) : Prop :=
  ∀ t ∈ I, HasDensity k (H t) (S t) ∧ ∀ u, 0 < H t u ∧
    HasDerivWithinAt (fun r => H r u)
      (speed p (φ u) (H t u) (S t u) - H t u * eta φ (H t) (S t)) I t


/-- The gap to a fixed supporting plane has a local minimum. Its derivative
gives (1.3) at the point where (1.1) is evaluated. -/
theorem support_derivative {M : Type*} {F : ℝ → M → Space n} {H : ℝ → Profile n}
    {t : ℝ} {u : Sphere n} {x : M} {κ : Fin n → ℝ}
    (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i)
    (he : H t u = ⟪F t x,u.val⟫)
    (hs : ∀ᶠ r in 𝓝 t, ⟪F r x,u.val⟫ ≤ H r u)
    (hh : DifferentiableAt ℝ (fun r => H r u) t)
    (hf : HasDerivAt (fun r => F r x)
      ((φ u * (H t u) ^ (2-p) * (sigma (n-k) κ / sigma n κ)) • u.val) t) :
    HasDerivAt (fun r => H r u) (speed p (φ u) (H t u) (sigma k (fun i => (κ i)⁻¹))) t := by
  have hm : IsLocalMin (fun r => H r u - ⟪F r x,u.val⟫) t := by
    filter_upwards [hs] with r hr
    simp only [he, sub_self, sub_nonneg]
    exact hr
  have hi := hf.inner ℝ (hasDerivAt_const t u.val)
  have hd := hm.hasDerivAt_eq_zero (hh.hasDerivAt.sub hi)
  have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
  simp only [inner_zero_right, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one, curvature_ratio hkn hκ] at hd
  unfold speed
  rw [← sub_eq_zero.mp hd]
  exact hh.hasDerivAt

end RadiiFlow
