module

public import RadiiFlow.GaussWeight

/-! # The maximum of the weighted principal curvature -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Gauss

open Estimates Estimates.Least Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic

variable {n : ℕ} {z : ℝ → Spherical.Space n} {t p ξ α : ℝ}
    {D : Set ℝ} {w : Spherical.Space n} {φ : Profile n}

/-- The reciprocal of the weighted normal curvature. -/
def test (z : ℝ → Spherical.Space n) (α : ℝ) (a : ℝ × UnitTangent n) :=
  supp z a.1 a.2.val.1 ^ α * directionalRadius (z a.1) a.2

private theorem minimum (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) (hz : HasDerivAt z w t)
    (hf : NormalizedOn n p φ D (supp z) (dens n z)) (ht : t ∈ interior D)
    (ht₀ : 0 < t) (hb : B.s = Spatial.extSupport (z t)) (hx : ξ = B.s u.val ^ α * B.radii u i)
    (hm : ∀ a ∈ slab (UnitTangent n) t, ξ ≤ test z α a) :
    let V := speed p (φ u) (supp z t u) (dens n z t u)
    let E := eta φ (supp z t) (dens n z t)
    (V - supp z t u * E) * α * supp z t u ^ (α-1) * B.radii u i + supp z t u ^ α *
      (V + twice (speedLine u B i p φ (supp z t) (dens n z t)) - E*B.radii u i) ≤ 0 := by
  let x := principalAxis u B i
  let Q := test z α
  have he : Q (t,x) = ξ := by
    change supp z t u ^ α * directionalRadius (z t) (principalAxis u B i) = _
    rw [radius_principal u B i hb,hx,hb,Spatial.extSupport,extend_dir]
  obtain ⟨hh,h⟩ := (hf t (interior_subset ht)).2 u
  have hd := ((h.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).rpow_const
    (p:=α) (Or.inl hh.ne')).mul (radius_time x hz)
  have hr : directionalRadius w (principalAxis u B i) =
      speed p (φ u) (supp z t u) (dens n z t u) +
      twice (speedLine u B i p φ (supp z t) (dens n z t)) -
      eta φ (supp z t) (dens n z t) * B.radii u i := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ l => exact velocity_radius u B i hz hf ht hb
  unfold x at hd
  rw [hr,radius_principal u B i hb] at hd
  apply neg_nonneg.mp
  apply max_derivative (F:=-Q) (x:=x) ht₀ _ hd.neg.hasDerivWithinAt
  intro s hs
  exact neg_le_neg (he.le.trans (hm (s,x) ⟨hs,mem_univ _⟩))

private theorem contact_algebra {S E h r J K : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hs : 0 < S) (hα : 1 ≤ α) (hJ : -K*r/h ≤ J)
    (hv : (S*h - h*E)*α*h^(α-1)*r + h^α * (S*h + S*h*J - E*r) ≤ 0) :
    S*h ≤ (K*S + (α+1)*E)*r := by
  rw [Real.rpow_sub_one hh.ne'] at hv
  have he : (S*h - h*E)*α*(h^α/h)*r + h^α * (S*h + S*h*J - E*r) =
      h^α * ((S-E)*α*r + (S*h + S*h*J - E*r)) := by
    field_simp
  rw [he] at hv
  have hh' := nonpos_of_mul_nonpos_right hv (Real.rpow_pos_of_pos hh α)
  have hu := mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mp hJ) hs.le
  have hn := mul_nonneg (mul_nonneg hs.le (zero_le_one.trans hα)) hr.le
  linarith only [hh',hu,hn]

theorem contact (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) (f : Spherical.Space n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (ha : ∀ x, 1 + (relativeFirst f x)^2 - relativeSecond f x ≤ α)
    (hp : 2 ≤ p) (hα : 1 ≤ α) (hs : B.Strict) (hz : HasDerivAt z w t)
    (hf : NormalizedOn n p (Spherical.Space.S n f) D (supp z) (dens n z))
    (ht : t ∈ interior D) (ht₀ : 0 < t) (hb : B.s = Spatial.extSupport (z t))
    (hσ : ∀ v, sigma n (B.radii v) = dens n z t v)
    (hx : ξ = B.s u.val ^ α * B.radii u i)
    (hl : ∀ v j, ξ ≤ B.s v.val ^ α * B.radii v j)
    (hm : ∀ a ∈ slab (UnitTangent n) t, ξ ≤ test z α a) :
    let S := rate p (Spherical.Space.S n f u) (supp z t u) (dens n z t u)
    let E := eta (Spherical.Space.S n f) (supp z t) (dens n z t)
    S * supp z t u ≤ ((p-2+α*n)*S + (α+1)*E)*B.radii u i := by
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hv := minimum u B i hz hf ht ht₀ hb hx hm
  dsimp only at hv
  have hh := ((hf t (interior_subset ht)).2 u).1
  rw [speed_second u B i n p f hφ le_rfl hs hb hσ, speed_eq _ _ _ hh] at hv
  have hq : 0 < rate p (Spherical.Space.S n f u) (supp z t u) (dens n z t u) :=
    mul_pos (mul_pos (hφ u) (Real.rpow_pos_of_pos hh _))
      (((hf t (interior_subset ht)).1).pos le_rfl u)
  have hj := reaction_lower f u B i hφ ha hp hα hs hx hl
  rw [he] at hj
  exact contact_algebra hh (hs u i) hq hα hj hv

end RadiiFlow.Gauss

