module

public import RadiiFlow.GeneralDistance
public import RadiiFlow.GeneralRate

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.General

open Spherical.Newton Homotopy Pinching Evolution Parabolic Spatial
variable {n : ℕ} {F : Mat n → ℝ} {q p t c : ℝ} {D : Set ℝ}
  {φ : Profile n} {z : ℝ → Spherical.Space n} {w : Spherical.Space n}
  {B : ℝ → Body n}

section
variable {X : Type*} {ε h η G : ℝ} {x : X} {r : Fin n → ℝ}
  {R₂ S : ℝ × X → ℝ} {c : Fin n → ℝ → X}
theorem contact {g u U W : Fin n → ℝ}
    {L : Functional n} (hL : Monotone L) (hr : ∀ i, 0 < r i) (hh : 0 < h) (hε : 0 < ε)
    (hq : 0 < S (t,x))
    (hS : DirectionsAt c x (fun y => S (t,y)) u U)
    (hR : DirectionsAt c x (fun y => R₂ (t,y)/2) (fun i => r i*g i) W)
    (hD : ∀ y, 0 < 1 - ε*R₂ (t,y)/2)
    (hm : MaxAt (upperTest ε S R₂) t x)
    (hdS : Dt S t x
      (h*S (t,x)*L U +
        2*S (t,x)*L (fun i => u i*g i) +
        reaction q p η (S (t,x))))
    (hdR : HasDerivWithinAt (fun s => R₂ (s,x)/2)
      (h*S (t,x)*L W +
        ((q:ℝ)+1)*h^2*S (t,x) - η*R₂ (t,x) + h*S (t,x)*G -
        h*S (t,x)*L (fun i => (r i)^2)) (Iio t) t) :
    ∃ d drift, Dt (upperTest ε S R₂) t x d ∧ drift ≤ 0 ∧
      d ≤ upperReaction q p ε (S (t,x)) (1-ε*R₂ (t,x)/2) η (R₂ (t,x)) h G
        (L (fun i => (r i)^2)) drift := by
  obtain ⟨he,hle⟩ := eq_2_7 hS hR hD hm
  let m := upperTest ε S R₂ (t,x)
  have hm' : 0 < m := div_pos hq (hD x)
  have hgrad : (fun i => u i*g i) ≤ (0 : Fin n → ℝ) := by
    intro i
    change u i*g i ≤ (0:ℝ)
    rw [he]
    change -(m*ε*r i*g i)*g i ≤ (0:ℝ)
    rw [show -(m*ε*r i*g i)*g i = -(m*ε*r i*(g i)^2) by ring]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg hm'.le hε.le) (hr i).le) (sq_nonneg _))
  have hs : L (fun i => u i*g i) ≤ 0 := by
    simpa only [map_zero] using hL hgrad
  have hl := hL hle
  rw [map_smul,smul_eq_mul] at hl
  have hd := (hdR.const_mul ε).const_sub 1
  have hd' := show 0 < 1 - ε*(R₂ (t,x)/2) by rw [← mul_div_assoc]; exact hD _
  unfold Dt at hdS
  have hdQ := hdS.div hd hd'.ne'
  simp only [← mul_div_assoc] at hdQ
  refine ⟨_,_,hdQ,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*S (t,x) by positivity) hs,?_⟩
  unfold upperReaction reaction
  unfold upperTest at hl
  have h₀ := hD x
  generalize 1 - ε*R₂ (t,x)/2 = D at hl h₀ ⊢
  field_simp at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl hh.le]

end

theorem at_maximum (u : Directions n) {A : Fin n → ℝ} {ε : ℝ}
    {c₀ : ℝ} (hn : 0 < n) (hF : Admissible F c₀)
    (hlin : ∃ L, Linearization F q c₀ ((B t).radii u) L ∧ Linearization F q c ((B t).radii u) L)
    (hφ : ∀ x, 0 < φ x) (hε : 0 < ε)
    (hb : ∀ s ∈ D, (B s).s = extSupport (z s)) (hs : ∀ s ∈ D, (B s).Strict)
    (ht : t ∈ interior D) (hz : HasDerivAt z w t) (hh : ∀ s ∈ D, ∀ x, 0 < supp z s x)
    (hv : ∀ x, Spherical.Space.S n w x = speed p (φ x) (supp z t x) (density F q B t x))
    (hA : ∀ i, HasDerivAt (fun s => Real.log (φ (point u (basis (B t) u) i s))) (A i) 0)
    (hε' : ∀ x, 0 < 1 - ε*distanceSq z (t,x)/2)
    (hm : MaxAt (upperTest ε (rateOn p φ (supp z) (density F q B)) (distanceSq z)) t u) :
    let S := rateOn p φ (supp z) (density F q B)
    ∃ d N W, Dt (upperTest ε S (distanceSq z)) t u d ∧ N ≤ 0 ∧
      q*c*F (diag ((B t).radii u)) ≤ W ∧
      d ≤ upperReaction q p ε (S (t,u)) (1-ε*distanceSq z (t,u)/2) 0
        (distanceSq z (t,u)) (supp z t u) (drift u (B t) (basis (B t) u) p A) W N := by
  intro S
  have ht' := interior_subset ht
  have hh' := hh _ ht'
  have hv' : 0 < S (t,u) := mul_pos (mul_pos (hφ u) (Real.rpow_pos_of_pos (hh' _) _))
    (Real.rpow_pos_of_pos (hF.pos _ (hs _ ht' u)) _)
  have he : ∀ᶠ s in 𝓝 t, 0 < supp z s u := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s h using hh _ h u
  obtain ⟨L,hL,hL₁⟩ := hlin
  obtain ⟨_,_,hS,hd⟩ := rate_time u hn hF hL hb hs ht hz hh' hv
  have hp := principal_basis u (B t)
  have hr := distance_time (p:=p) u _ hF hφ (hb _ ht') (hs _ ht') hp hL hA hz he hv
  dsimp only at hr
  rw [show speedOn p φ (supp z) (density F q B) (t,u) = supp z t u * S (t,u)
    from (speed_eq _ _ _ (hh' _)).trans (mul_comm _ _)] at hr
  suffices ∃ d N, Dt (upperTest ε S (distanceSq z)) t u d ∧ N ≤ 0 ∧
      d ≤ upperReaction q p ε (S (t,u)) (1-ε*distanceSq z (t,u)/2) 0
        (distanceSq z (t,u)) (supp z t u) (drift u (B t) (basis (B t) u) p A)
        (L (fun i => (B t).radii u i^2)) N by
    obtain ⟨d,N,h,hN,heq⟩ := this
    exact ⟨d,N,_,h,hN,hL₁.quadratic,heq⟩
  refine contact hL.mono (hs _ ht' u) (hh' u) hε hv' hS
    (full_distance_jet u (B t) _ (hb _ ht') hh' hp) hε' hm hd ?_
  apply hr.congr_deriv
  ring

end RadiiFlow.Estimates.General
