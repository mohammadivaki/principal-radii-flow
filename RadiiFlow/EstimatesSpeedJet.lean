module

public import RadiiFlow.EstimatesRadiusTime

/-! # The speed at a contact with the constant lower support -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Least

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic
variable {n l : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) {z : ℝ → Spherical.Space n} {t p ξ : ℝ}
    {D : Set ℝ} {w : Spherical.Space n} {φ : Profile n}

def thetaLine (p : ℝ) (f : Spherical.Space n) :=
  weight p (restriction f (principalAxis u B i)) (supportLine B u i)

theorem speed_second (k : ℕ) (p : ℝ) (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hk : k ≤ n) (hs : B.Strict) (hb : B.s = Spatial.extSupport (z t))
    (hσ : ∀ v, sigma k (B.radii v) = dens k z t v) :
    twice (speedLine u B i p (Spherical.Space.S n f) (supp z t) (dens k z t)) =
      speed p (Spherical.Space.S n f u) (supp z t u) (dens k z t u) *
       (twice (thetaLine u B i p f) / thetaLine u B i p f 0 +
        2 * (deriv (thetaLine u B i p f) 0 / thetaLine u B i p f 0) *
          densityFirst k (B.radii u) (covariant B u i) +
        (densitySecond k (B.radii u) (covariant B u i) + linearRatio k (B.radii u) (second B u i))) := by
  let G := supportLine B u i
  let Θ := thetaLine u B i p f
  have hp : 0 < G 0 := by unfold G; rw [support_zero]; exact B.positive u
  have he (v : Directions n) : B.s v.val = supp z t v := by rw [hb]; exact extend_dir _ _
  have hid : speedLine u B i p (Spherical.Space.S n f) (supp z t) (dens k z t) =
      Θ * sigmaLine B u i k := by
    funext s
    rw [speedLine,speed,← he,← hσ]
    rfl
  have ht := (restriction_jet f (principalAxis u B i) hφ).mul ((support_jet B u i).power hp (2-p))
  have hd := (ht.mul (sigma_jet B u i hk hs)).second.deriv
  have ht₀ : 0 < Θ 0 := mul_pos (hφ _) (Real.rpow_pos_of_pos hp _)
  have hc : speed p (Spherical.Space.S n f u) (supp z t u) (dens k z t u) =
      (Θ * sigmaLine B u i k) 0 := by
    rw [← hid,speedLine,point_zero]
  have h₁ := ht.first.deriv
  have h₂ := ht.second.deriv
  change deriv (thetaLine u B i p f) 0 = thetaLine u B i p f 0 * _ at h₁
  change twice (thetaLine u B i p f) = thetaLine u B i p f 0 * _ at h₂
  rw [hc,hid,h₁,h₂,mul_div_cancel_left₀ _ ht₀.ne',mul_div_cancel_left₀ _ ht₀.ne']
  exact hd

theorem product_minimum (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D)
    (ht₀ : 0 < t) (hb : B.s = Spatial.extSupport (z t)) (hx : ξ = B.s u.val * B.radii u i)
    (hm : ∀ a ∈ slab (UnitTangent n) t, ξ ≤ productTest z a) :
    let V := speed p (φ u) (supp z t u) (dens (l+1) z t u)
    let E := eta φ (supp z t) (dens (l+1) z t)
    (V - supp z t u*E)*B.radii u i + supp z t u *
      (V + twice (speedLine u B i p φ (supp z t) (dens (l+1) z t)) - E*B.radii u i) ≤ 0 := by
  let x := principalAxis u B i
  let Q := productTest z
  have he : Q (t,x) = ξ := by
    change supp z t u * directionalRadius (z t) (principalAxis u B i) = _
    rw [radius_principal u B i hb,hx,hb]
    exact congrArg (· * B.radii u i) (extend_dir _ _).symm
  have hd := product_time x hz
  change HasDerivAt (fun s => Q (s,x)) (Spherical.Space.S n w u * directionalRadius (z t) (principalAxis u B i) +
    supp z t u * directionalRadius w (principalAxis u B i)) t at hd
  rw [Spatial.velocity_value u hz hf ht,velocity_radius u B i hz hf ht hb,radius_principal u B i hb] at hd
  apply neg_nonneg.mp
  apply max_derivative (F:=-Q) (x:=x) ht₀ _ hd.neg.hasDerivWithinAt
  intro s hs
  exact neg_le_neg (he.le.trans (hm (s,x) ⟨hs,mem_univ _⟩))

theorem combine {S h η r K L a d D J U : ℝ} (hh : 0 < h) (hs : 0 < S)
    (hu : 2*L+(1-r/h)*K ≤ U)
    (hm : (S*h - h*η)*r + h*(S*h + S*h*(a+2*d*D+(J+U))-η*r) ≤ 0) :
    S*h^2*((K+1)+a+2*d*D+(2*L+J)) ≤ ((K-1)*S+2*η)*(h*r) := by
  field_simp at hu
  linarith only [hm,mul_le_mul_of_nonneg_left hu (mul_pos hs hh).le]

theorem viscosity (j : ℕ) {c : ℝ} (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hcond : ∀ x, c ≤ rootCoefficient (p + ((j+1:ℕ):ℝ) - 1) f x)
    (hk : j+1 ≤ n) (hs : B.Strict) (hb : B.s = Spatial.extSupport (z t))
    (hσ : ∀ v, sigma (j+1) (B.radii v) = dens (j+1) z t v)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (j+1) p (Spherical.Space.S n f) D (supp z) (dens (j+1) z))
    (ht : t ∈ interior D) (ht₀ : 0 < t)
    (hx : ξ = B.s u.val * B.radii u i)
    (hm : ∀ a ∈ slab (UnitTangent n) t, ξ ≤ productTest z a)
    (hl : ∀ v a, ξ ≤ B.s v.val * B.radii v a) :
    ViscosityContact n (j+1:ℕ) p c (supp z t u)
      (rate p (Spherical.Space.S n f u) (supp z t u) (dens (j+1) z t u))
      (eta (Spherical.Space.S n f) (supp z t) (dens (j+1) z t)) ξ := by
  let x := principalAxis u B i
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hm' (a s m) : barrier B u a ξ s ≤ B.radii (point B u a s) m := by
    exact (div_le_iff₀ (B.positive _)).mpr (by rw [mul_comm]; exact hl _ _)
  have hc := contraction_bound B u i hk hs hx hm'
  have hv := product_minimum u B i hz hf ht ht₀ hb hx hm
  dsimp only at hv
  have hh := ((hf t (interior_subset ht)).2 u).1
  rw [speed_second u B i (j+1) p f hφ hk hs hb hσ, speed_eq _ _ _ hh] at hv
  have hq : 0 < rate p (Spherical.Space.S n f u) (supp z t u) (dens (j+1) z t u) :=
    mul_pos (mul_pos (hφ u) (Real.rpow_pos_of_pos hh _))
      (((hf t (interior_subset ht)).1).pos hk u)
  rw [he] at hc
  refine ⟨j+1,cluster B u i,i,B.radii u,gradientLoss B u i,covariant B u i,restriction f x,
    supportLine B u i,0,_,_,_,_,Nat.succ_pos _,hk,rfl,(mem_cluster B u i i).mpr rfl,hs u,
    symmetric B u i,?_,?_,?_,restriction_jet _ _ hφ,support_jet B u i,hφ _,
    (support_zero B u i).trans he,?_,hcond x,?_⟩
  · intro a
    rw [gradientLoss,he]
  · intro a l hl' hli
    rw [null_gradient B u i a (barrier_smooth B u a ξ) (barrier_jet B u i a hx).1
      (hm' a) l hl',ite_eq_right hli.symm]
  · intro l hl'
    have h := hl u l
    rw [hx] at h
    exact lt_of_le_of_ne (le_of_mul_le_mul_left h (B.positive u))
      (Ne.symm (mt (mem_cluster B u i l).mpr hl'))
  · rw [hx,he]
    field_simp
    ring
  · rw [hx,he]
    exact combine hh hq hc hv

end RadiiFlow.Estimates.Least
