module

public import RadiiFlow.FirstProofInverse

/-! # Evolution at a maximum of r¹¹/h in the first proof of Lemma 2.7 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.FirstProof

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Least Parabolic
variable {n l : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) {z : ℝ → Spherical.Space n} {t p c : ℝ}
    {D : Set ℝ} {w : Spherical.Space n}

/-- At a principal direction, this is the corresponding principal curvature
divided by the support function. Its maximum is the largest eigenvalue of
the inverse form divided by h. -/
def quotient (z : ℝ → Spherical.Space n) (q : ℝ × UnitTangent n) := (productTest z q)⁻¹

theorem principal_value (hb : B.s = Spatial.extSupport (z t)) :
    quotient z (t,principalAxis u B i) = (B.s u.val * B.radii u i)⁻¹ := by
  change (supp z t u * directionalRadius (z t) (principalAxis u B i))⁻¹ = _
  rw [radius_principal u B i hb,hb,Spatial.extSupport,extend_dir]

theorem balance {h S r η k d C J U A F : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hS : 0 < S) (hu : C + (1-r/h)*k ≤ U) :
    ∃ ℓ : ℝ, ℓ ≤ 0 ∧
      -((S*h-h*η)*r + h*(S*h+S*h*(A+2*F*d+(J+U))-η*r))/(h*r)^2 =
        ℓ + 2*η*(h*r)⁻¹ - S*h^2*((h*r)⁻¹)^2*((k+1)+A+2*F*d+(J+C)) +
          (k-1)*S*(h*r)⁻¹ := by
  refine ⟨-(S*h^2*((h*r)⁻¹)^2)*(U - (C+(1-r/h)*k)),?_,?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hu)
  · field_simp
    ring

/-- Differentiate the reciprocal in the fixed principal direction. The
commutator and the second derivatives of the inverse form give the
nonpositive diffusion term. -/
theorem contact (j : ℕ) (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hcond : ∀ x, c ≤ rootCoefficient (p + ((j+1:ℕ):ℝ) - 1) f x)
    (hk : j+1 ≤ n) (hs : B.Strict) (hb : B.s = Spatial.extSupport (z t))
    (hσ : ∀ v, sigma (j+1) (B.radii v) = dens (j+1) z t v)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (j+1) p (Spherical.Space.S n f) D (supp z) (dens (j+1) z))
    (ht : t ∈ interior D) (hm : MaxAt (quotient z) t (principalAxis u B i)) :
    ∃ d : ℝ, Dt (quotient z) t (principalAxis u B i) d ∧
      CurvatureContact (j+1:ℕ) p c (supp z t u)
        (rate p (Spherical.Space.S n f u) (supp z t u) (dens (j+1) z t u))
        (eta (Spherical.Space.S n f) (supp z t) (dens (j+1) z t))
        (quotient z (t,principalAxis u B i)) d := by
  let x := principalAxis u B i
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hx : productTest z (t,x) = supp z t u * B.radii u i := by
    change supp z t u * directionalRadius (z t) (principalAxis u B i) = _
    rw [radius_principal u B i hb]
  have hl (v) (a) : (B.s v.val * B.radii v a)⁻¹ ≤ quotient z (t,x) := by
    rw [← principal_value v B a hb]
    exact hm _
  have hc := inverse_contraction u B i hk hs hl (principal_value u B i hb)
  rw [he] at hc
  have hh := ((hf t (interior_subset ht)).2 u).1
  have hq : 0 < rate p (Spherical.Space.S n f u) (supp z t u) (dens (j+1) z t u) :=
    mul_pos (mul_pos (hφ u) (Real.rpow_pos_of_pos hh _))
      (((hf t (interior_subset ht)).1).pos hk u)
  have hd := product_time x hz
  change HasDerivAt (fun s => productTest z (s,x))
    (Spherical.Space.S n w u * directionalRadius (z t) (principalAxis u B i) +
      supp z t u * directionalRadius w (principalAxis u B i)) t at hd
  rw [Spatial.velocity_value u hz hf ht,velocity_radius u B i hz hf ht hb,radius_principal u B i hb,
    speed_second u B i (j+1) p f hφ hk hs hb hσ,speed_eq _ _ _ hh] at hd
  have hv := hd.inv (product_positive hf (interior_subset ht) x).ne'
  simp only [hx] at hv
  refine ⟨_,hv.hasDerivWithinAt,?_⟩
  rw [principal_value u B i hb,he]
  obtain ⟨L,hL,hbal⟩ := balance (η:=eta (Spherical.Space.S n f) (supp z t) (dens (j+1) z t))
    (d:=densityFirst (j+1) (B.radii u) (covariant B u i))
    (J:=densitySecond (j+1) (B.radii u) (covariant B u i))
    (A:=twice (thetaLine u B i p f) / thetaLine u B i p f 0)
    (F:=deriv (thetaLine u B i p f) 0 / thetaLine u B i p f 0) hh (hs u i) hq hc
  refine ⟨restriction f x,supportLine B u i,0,_,_,_,_,
    densityQuadratic (j+1) (B.radii u) (covariant B u i),
    densityFirst (j+1) (B.radii u) (covariant B u i),L,restriction_jet _ _ hφ,
    support_jet B u i,hφ _,(support_zero B u i).trans he,?_,hcond x,?_,hL,hbal⟩
  · have hr := hs u i
    rw [he]
    field_simp
    ring
  · exact ⟨n,j+1,B.radii u,covariant B u i,Nat.succ_pos _,hk,hs u,symmetric B u i,rfl,rfl,rfl⟩

end RadiiFlow.Estimates.FirstProof
