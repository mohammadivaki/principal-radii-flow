module

public import RadiiFlow.EstimatesJets

/-! # The time derivative of ρ²/2 and the gradient of the speed -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Spatial

open Spherical.Newton Homotopy Parabolic
variable {n l : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (e : Basis u) (i : Fin n) {z : ℝ → Spherical.Space n} {t p b : ℝ}
    {D : Set ℝ} {w : Spherical.Space n} {φ : Profile n}

private theorem eval_time {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : E →L[ℝ] C(Directions n,Y)) {y : ℝ → E} {v : E}
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => L (y s) u) (L v u) t :=
  (ContinuousMap.evalCLM (M:=Y) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (L.hasFDerivAt.comp_hasDerivAt t hy)

theorem component_time (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => component (extSupport (z s)) u e i) (component (extSupport w) u e i) t := by
  have hd := (eval_time u (E:=Spherical.Space n) (Y:=Ambient n →L[ℝ] ℝ)
    (Spherical.Space.first n) hz).clm_apply (hasDerivAt_const _ (dir u e i))
  simp only [map_zero,add_zero,Spherical.Space.first_apply] at hd
  exact hd

theorem distance_time (hz : HasDerivAt z w t) (hh : ∀ᶠ s in 𝓝 t, 0 < supp z s u)
    (ha : ∀ j, component (extSupport (z t)) u e j =
      Estimates.axis i (supp z t u * gradients z (t,u)) j) :
    HasDerivAt (fun s => halfSquare (supp z) (gradients z) (s,u))
      (supp z t u * Spherical.Space.S n w u +
      supp z t u * gradients z (t,u) * component (extSupport w) u e i) t := by
  have hd : HasDerivAt (fun s => supp z s u) (Spherical.Space.S n w u) t :=
    eval_time u (E:=Spherical.Space n) (Y:=ℝ) (Spherical.Space.S n) hz
  have hg := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (component_time u e j hz).pow 2
  refine ((((hd.pow 2).add hg).div_const 2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,ha,Estimates.axis]
    rw [Finset.sum_eq_single i,Pi.single_eq_same]
    · ring
    · intro a _ hne
      simp [hne]
    · simp
  · filter_upwards [hh] with s hs
    exact half_square z s u e hs

theorem directional_rate {a s h : ℝ → ℝ} {m d A : ℝ}
    (hp : 0 < h 0) (hs : 0 < s 0)
    (ha : HasDerivAt (fun t => log (a t)) A 0)
    (ha' : ∀ t, 0 < a t) (hh : HasDerivAt h (h 0*m) 0)
    (hd : HasDerivAt s d 0) (p : ℝ) :
    HasDerivAt (fun t => speed p (a t) (h t) (s t))
      (speed p (a 0) (h 0) (s 0) * (A+(2-p)*m+d/s 0)) 0 := by
  have he : HasDerivAt a (a 0 * A) 0 := by
    simpa only [exp_log (ha' _)] using! ha.exp
  apply ((he.mul (hh.rpow_const (p:=2-p) (Or.inl hp.ne'))).mul hd).congr_deriv
  rw [Real.rpow_sub_one hp.ne',speed,Pi.mul_apply]
  field_simp

theorem spatial_speed {m A : ℝ} (hk : l+1 ≤ n) (hφ : ∀ x, 0 < φ x)
    (hb : B.s = extSupport (z t)) (hs : B.Strict) (hp : Principal u e B)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)
    (ha : component B.s u e i = supp z t u*m)
    (hA : HasDerivAt (fun s => log (φ (point u e i s))) A 0) :
    HasDerivAt (fun s => speed p (φ (point u e i s)) (supp z t (point u e i s))
        (dens (l+1) z t (point u e i s)))
      (speed p (φ u) (supp z t u) (dens (l+1) z t u) *
        (A+(2-p)*m+linearRatio (l+1) (B.radii u) (Newton.diagonal (tensorPath B u e i)))) 0 := by
  have he (v : Directions n) : B.s v.val = supp z t v := by rw [hb]; exact extend_dir _ _
  have hh : HasDerivAt (fun s => supp z t (point u e i s))
      (supp z t (point u e i 0)*m) 0 := by
    rw [point_zero,← ha]
    simp_rw [← he]
    rw [← slope_zero u e i i B]
    exact support_first u e i 0 B
  have hd := density_prime u B e i l hp
  simp_rw [hσ] at hd
  have h₀ : 0 < supp z t (point u e i 0) := (B.positive _).trans_eq (he _)
  have h₁ : 0 < dens (l+1) z t (point u e i 0) :=
    (sigma_pos hk (hs _)).trans_eq (hσ _)
  apply (directional_rate (a:=fun s => φ (point u e i s)) (h:=fun s => supp z t (point u e i s))
    (s:=fun s => dens (l+1) z t (point u e i s)) h₀ h₁ hA (fun _ => hφ _) hh hd p).congr_deriv
  have hC : 0 < (n.choose (l+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [point_zero,← hσ,sigma,div_div_div_cancel_right₀ hC.ne']
  rfl

theorem velocity_value (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D) :
    Spherical.Space.S n w u = speed p (φ u) (supp z t u) (dens (l+1) z t u) -
      supp z t u * eta φ (supp z t) (dens (l+1) z t) :=
  (eval_time u (E:=Spherical.Space n) (Y:=ℝ) (Spherical.Space.S n) hz).unique
    (((hf t (interior_subset ht)).2 u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp ht))

theorem velocity_component {m A : ℝ} (hk : l+1 ≤ n) (hφ : ∀ x, 0 < φ x)
    (hb : B.s = extSupport (z t)) (hs : B.Strict) (hp : Principal u e B)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)
    (ha : component B.s u e i = supp z t u*m)
    (hA : HasDerivAt (fun s => log (φ (point u e i s))) A 0)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D) :
    component (extSupport w) u e i =
      speed p (φ u) (supp z t u) (dens (l+1) z t u) *
        (A+(2-p)*m+linearRatio (l+1) (B.radii u) (Newton.diagonal (tensorPath B u e i))) -
      (supp z t u * m) * eta φ (supp z t) (dens (l+1) z t) := by
  have hv := spatial_speed (p:=p) u B e i hk hφ hb hs hp hσ ha hA
  have hd := support_first u e i 0 B
  rw [slope_zero,ha] at hd
  have hw : HasDerivAt (fun s => extSupport w (point u e i s).val) (component (extSupport w) u e i) 0 :=
    ((Spherical.Space.smooth w u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (point_deriv u e i) (by rw [point_zero])
  apply hw.unique
  apply (hv.sub (hd.mul_const (eta φ (supp z t) (dens (l+1) z t)))).congr_of_eventuallyEq
  filter_upwards with a
  rw [extSupport,extend_dir,velocity_value _ hz hf ht,Pi.sub_apply,hb,extSupport,extend_dir]

end RadiiFlow.Estimates.Spatial
