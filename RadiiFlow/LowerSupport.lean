module

public import RadiiFlow.LowerTest

/-! # Equation (2.4) for a smooth lower support -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Least

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic
variable {n l : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) {z : ℝ → Spherical.Space n} {t p d : ℝ} {ξ : ℝ → Profile n}
    {D : Set ℝ} {w : Spherical.Space n} {φ : Profile n}

theorem time_contact (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D)
    (ht₀ : 0 < t) (hb : B.s = Spatial.extSupport (z t)) (hx : ξ t u = B.s u.val * B.radii u i)
    (htest : HasDerivWithinAt (fun s => ξ s u) d (Iio t) t)
    (hm : ∀ s ∈ Icc 0 t, ξ s u ≤ productTest z (s,principalAxis u B i)) :
    let V := speed p (φ u) (supp z t u) (dens (l+1) z t u)
    let E := eta φ (supp z t) (dens (l+1) z t)
    (V - supp z t u*E)*B.radii u i + supp z t u *
      (V + twice (speedLine u B i p φ (supp z t) (dens (l+1) z t)) - E*B.radii u i) ≤ d := by
  let x := principalAxis u B i
  let Q := productTest z
  have he : Q (t,x) = ξ t u := by
    change supp z t u * directionalRadius (z t) (principalAxis u B i) = _
    rw [radius_principal u B i hb,hx,hb]
    exact congrArg (· * B.radii u i) (extend_dir _ _).symm
  have hd := product_time x hz
  change HasDerivAt (fun s => Q (s,x)) (Spherical.Space.S n w u * directionalRadius (z t) (principalAxis u B i) +
    supp z t u * directionalRadius w (principalAxis u B i)) t at hd
  rw [Spatial.velocity_value u hz hf ht,velocity_radius u B i hz hf ht hb,radius_principal u B i hb] at hd
  apply sub_nonneg.mp
  apply max_derivative (F:=fun a : ℝ × Unit => ξ a.1 u - Q (a.1,x)) (x:=()) ht₀ _
    (htest.sub hd.hasDerivWithinAt)
  intro s hs
  rw [he,sub_self]
  exact sub_nonpos.mpr (hm s hs)

private theorem combine_test {S h η r K L a d D J U q c p Y : ℝ} (hh : 0 < h) (hs : 0 < S)
    (hu : 2*L+(1-r/h)*K+h⁻¹*Y ≤ U)
    (hm : (S*h - h*η)*r + h*(S*h + S*h*(a+2*d*D+(J+U))-η*r) ≤ q)
    (ha : c - (p+K-3)*(1+(r/h-1)) ≤
      (K+1) + a + 2*d*D + (2*L+J) + (1-K)*(1+(r/h-1))) :
    S*h*Y - ((p+K-3)*S+2*η)*(h*r) + S*h^2*c ≤ q := by
  field_simp at hu ha
  linarith only [hm,mul_le_mul_of_nonneg_left hu (mul_pos hs hh).le,
    mul_le_mul_of_nonneg_left ha (mul_pos hs hh).le]

/-- Equation (2.4) at a contact with a smooth lower support. The derivative
in time is from the left. The spatial contraction includes the drift. -/
theorem eq_2_4 (j : ℕ) (hp : 2 ≤ p) {c : ℝ} (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hcond : ∀ x, c ≤ rootCoefficient (p + ((j+1:ℕ):ℝ) - 1) f x)
    (hk : j+1 ≤ n) (hs : B.Strict) (hb : B.s = Spatial.extSupport (z t))
    (hσ : ∀ v, sigma (j+1) (B.radii v) = dens (j+1) z t v)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (j+1) p (Spherical.Space.S n f) D (supp z) (dens (j+1) z))
    (ht : t ∈ interior D) (ht₀ : 0 < t)
    (hx : ξ t u = B.s u.val * B.radii u i)
    (hsmooth : ∀ a, ContDiffAt ℝ ∞ (testLine B u a (ξ t)) 0)
    (hd : HasDerivWithinAt (fun s => ξ s u) d (Iio t) t)
    (hm : ∀ s ∈ Icc 0 t, ξ s u ≤ productTest z (s,principalAxis u B i))
    (hl : ∀ v a, ξ t v ≤ B.s v.val * B.radii v a) :
    let h := supp z t u
    let S := rate p (Spherical.Space.S n f u) h (dens (j+1) z t u)
    let E := eta (Spherical.Space.S n f) (supp z t) (dens (j+1) z t)
    S*h * linearRatio (j+1) (B.radii u) (testHessian B u (ξ t)) -
      ((p+((j+1:ℕ):ℝ)-3)*S+2*E)*ξ t u + S*h^2*c ≤ d := by
  let x := principalAxis u B i
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hm' (a s m) : quotientLine B u a (ξ t) s ≤ B.radii (point B u a s) m := by
    exact (div_le_iff₀ (B.positive _)).mpr (by rw [mul_comm]; exact hl _ _)
  have hc := test_contraction B u i (ξ t) hk hs hsmooth hx hm'
  have hv := time_contact u B i hz hf ht ht₀ hb hx hd hm
  dsimp only at hv
  have hh := ((hf t (interior_subset ht)).2 u).1
  rw [speed_second u B i (j+1) p f hφ hk hs hb hσ, speed_eq _ _ _ hh] at hv
  have hq : 0 < rate p (Spherical.Space.S n f u) (supp z t u) (dens (j+1) z t u) :=
    mul_pos (mul_pos (hφ u) (Real.rpow_pos_of_pos hh _))
      (((hf t (interior_subset ht)).1).pos hk u)
  have hw (a) : 0 ≤ weights (j+1) (B.radii u) a := by
    apply linearRatio_nonneg hk (hs u)
    intro b
    by_cases hel : b = a <;> simp [hel]
  have hR : 0 ≤ remainder (cluster B u i) i (B.radii u) (gradientLoss B u i)
      (weights (j+1) (B.radii u)) (covariant B u i) (B.s u.val) := by
    apply remainder_nonneg ((mem_cluster B u i i).mpr rfl) (hs u i) (B.positive u)
      (fun a => rfl) _ _ hw
    · intro a l hl' hli
      rw [null_gradient B u i a (quotient_smooth B u a (ξ t) (hsmooth a))
        (quotient_zero B u i a (ξ t) hx) (hm' a) l hl',ite_eq_right hli.symm]
    · intro l hl'
      have h := hl u l
      rw [hx] at h
      exact lt_of_le_of_ne (le_of_mul_le_mul_left h (B.positive u))
        (Ne.symm (mt (mem_cluster B u i l).mpr hl'))
  have hinv := eq_2_2_sigma (Nat.succ_pos j) hk (hs u) (symmetric B u i)
  have hlow := great_circle_lower (by positivity : 0 < ((j+1:ℕ):ℝ)) hp
    (restriction_jet f x hφ) (support_jet B u i) (hφ _)
    (by rw [support_zero]; exact B.positive u) hinv (hcond x)
  dsimp only
  rw [hx,he]
  rw [he] at hc hlow hR
  apply combine_test hh hq hc hv
  rw [split_remainder]
  unfold thetaLine twice
  linarith only [hlow,hR]

end RadiiFlow.Estimates.Least

