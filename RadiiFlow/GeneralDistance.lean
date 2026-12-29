module

public import RadiiFlow.GeneralVariation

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

variable (u : Directions n) (e : Basis u) {L : Functional n}

theorem full_contraction (H : Body n) (hL : Linearization F q c (H.radii u) L) :
    L (fullHessian u H e) =
      L (fun j => H.radii u j ^ 2) - H.s u.val * q +
      ∑ i, Spatial.component H.s u e i * L (Newton.diagonal (tensorPath H u e i)) := by
  let r := H.radii u
  let V := fun i => Spatial.component H.s u e i • Newton.diagonal (tensorPath H u e i)
  have he : fullHessian u H e = ((fun j => r j ^ 2) - H.s u.val • r) + ∑ i, V i := by
    funext j
    simp only [fullHessian,V,r,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Newton.diagonal]
    ring
  have hadd (x y) : L (x+y) = L x + L y := by simp only [map_add]
  have hsub (x y) : L (x-y) = L x - L y := by simp only [map_sub]
  have hsum : L (∑ i, V i) = ∑ i, L (V i) := by
    simp only [map_sum]
  change L (fullHessian u H e) = _
  rw [he,hadd,hsub,hsum]
  unfold V r
  simp only [map_smul,smul_eq_mul,hL.euler]

theorem distance_time {A : Fin n → ℝ} (hF : Admissible F c) (hφ : ∀ x, 0 < φ x)
    (hb : (B t).s = extSupport (z t)) (hs : (B t).Strict) (hp : Principal u e (B t))
    (hL : Linearization F q c ((B t).radii u) L)
    (hA : ∀ i, HasDerivAt (fun s => Real.log (φ (point u e i s))) (A i) 0)
    (hz : HasDerivAt z w t) (hh : ∀ᶠ s in 𝓝 t, 0 < supp z s u)
    (hvel : ∀ x, Spherical.Space.S n w x = speed p (φ x) (supp z t x) (density F q B t x)) :
    let V := speedOn p φ (supp z) (density F q B) (t,u)
    HasDerivWithinAt (fun s => distanceSq z (s,u)/2)
      (V * L (fullHessian u (B t) e) +
        (q+1)*supp z t u*V + V*drift u (B t) e p A -
        V * L (fun i => ((B t).radii u i)^2)) (Iio t) t := by
  intro V
  have he : (B t).s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hv (i) : Spatial.component (extSupport w) u e i =
      V * (A i + (2-p)*(Spatial.component (B t).s u e i/(B t).s u.val) +
        L (Newton.diagonal (tensorPath (B t) u e i))) := by
    have ha : Spatial.component (B t).s u e i =
        supp z t u * (Spatial.component (B t).s u e i/(B t).s u.val) := by
      rw [← he,mul_div_cancel₀ _ ((B t).positive _).ne']
    have hw : HasDerivAt (fun s => extSupport w (point u e i s).val)
        (Spatial.component (extSupport w) u e i) 0 :=
      ((Spherical.Space.smooth w u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (point_deriv u e i) (by rw [point_zero])
    apply hw.unique
    apply (spatial_speed (p:=p) u e i hF hφ hb hs hp hL ha (hA i)).congr_of_eventuallyEq
    filter_upwards with a
    rw [extSupport,extend_dir,hvel]
  apply HasDerivAt.hasDerivWithinAt
  apply (distance_time_all u e hz hh).congr_deriv
  rw [← hb,hvel,full_contraction u e (B t) hL]
  change supp z t u * V + _ = _
  have hsum (i) : Spatial.component (B t).s u e i * Spatial.component (extSupport w) u e i =
      V * (Spatial.component (B t).s u e i * (A i + (2-p) * (Spatial.component (B t).s u e i/(B t).s u.val))) +
      V * (Spatial.component (B t).s u e i * L (Newton.diagonal (tensorPath (B t) u e i))) := by
    rw [hv]
    ring
  simp only [hsum,Finset.sum_add_distrib,← Finset.mul_sum,drift,he]
  ring

end RadiiFlow.Estimates.General
