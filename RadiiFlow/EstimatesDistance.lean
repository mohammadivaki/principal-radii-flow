module

public import RadiiFlow.EstimatesComplete

/-! # Evolution of the squared distance at any point in a principal frame -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ}

def distanceSq (z : ℝ → Spherical.Space n) (x : ℝ × Directions n) :=
  supp z x.1 x.2 ^ 2 * (1 + gradients z x ^ 2)

def speedOn (p : ℝ) (φ : Profile n) (H S : ℝ → Profile n) (x : ℝ × Directions n) :=
  speed p (φ x.2) (H x.1 x.2) (S x.1 x.2)

namespace Spatial

open Spherical.Newton Homotopy
variable (u : Directions n) (B : WeakLimit.Support (Ambient n) n) (e : Basis u)
    {z : ℝ → Spherical.Space n} {t p b : ℝ} {D : Set ℝ}
    {w : Spherical.Space n} {φ : Profile n}

def fullHessian (j : Fin n) :=
  B.radii u j * (B.radii u j - B.s u.val) +
    ∑ i, component B.s u e i * tensorPath B u e i j j

theorem full_distance_jet (hb : B.s = extSupport (z t)) (hh : ∀ v, 0 < supp z t v)
    (hp : Principal u e B) :
    DirectionsAt (point u e) u (fun x => distanceSq z (t,x)/2)
      (fun i => B.radii u i * component B.s u e i) (fullHessian u B e) := by
  intro l
  refine ⟨point_zero u e l,distanceSlope u e l B,?_,?_,?_⟩
  · rw [distance_slope_zero u e l B hp,mul_comm]
  · filter_upwards with s
    rw [show (fun x => distanceSq z (t,point u e l x)/2) = distancePath u e l B from
      distance_path u B e l hb hh]
    exact distance_first u e l s B
  · apply (distance_second u e l B hp).congr_deriv
    unfold fullHessian
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by rw [Spatial.flip]

theorem full_contraction (hk : l+1 ≤ n) (hs : B.Strict) :
    linearRatio (l+1) (B.radii u) (fullHessian u B e) =
      linearRatio (l+1) (B.radii u) (fun j => B.radii u j ^ 2) - B.s u.val * ((l+1:ℕ):ℝ) +
      ∑ i, component B.s u e i * linearRatio (l+1) (B.radii u) (Newton.diagonal (tensorPath B u e i)) := by
  let r := B.radii u
  let L := linearRatio (l+1) r
  let V := fun i => component B.s u e i • Newton.diagonal (tensorPath B u e i)
  have he : fullHessian u B e = ((fun j => r j ^ 2) - B.s u.val • r) + ∑ i, V i := by
    funext j
    simp only [fullHessian,V,r,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Newton.diagonal]
    ring
  have hadd (x y) : L (x+y) = L x + L y := by simp only [L,linearRatio,map_add,add_div]
  have hsub (x y) : L (x-y) = L x - L y := by simp only [L,linearRatio,map_sub,sub_div]
  have hsum : L (∑ i, V i) = ∑ i, L (V i) := by
    simp only [L,linearRatio,map_sum,Finset.sum_div]
  change L (fullHessian u B e) = _
  rw [he,hadd,hsub,hsum]
  unfold L V r
  simp only [linearRatio_mul,normalized_euler hk (hs u)]

def drift (p : ℝ) (A : Fin n → ℝ) :=
  ∑ i, component B.s u e i * (A i + (2-p) * (component B.s u e i / B.s u.val))

private theorem eval_time {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : E →L[ℝ] C(Directions n,Y)) {y : ℝ → E} {v : E}
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => L (y s) u) (L v u) t :=
  (ContinuousMap.evalCLM (M:=Y) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (L.hasFDerivAt.comp_hasDerivAt t hy)

theorem distance_time_all (hz : HasDerivAt z w t) (hh : ∀ᶠ s in 𝓝 t, 0 < supp z s u) :
    HasDerivAt (fun s => distanceSq z (s,u)/2)
      (supp z t u * Spherical.Space.S n w u +
      ∑ j, component (extSupport (z t)) u e j * component (extSupport w) u e j) t := by
  have hd : HasDerivAt (fun s => supp z s u) (Spherical.Space.S n w u) t :=
    eval_time u (E:=Spherical.Space n) (Y:=ℝ) (Spherical.Space.S n) hz
  have hg := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (component_time u e j hz).pow 2
  refine ((((hd.pow 2).add hg).div_const 2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_assoc,← Finset.mul_sum]
    ring
  · filter_upwards [hh] with s hs
    exact half_square z s u e hs

theorem full_distance_time {A : Fin n → ℝ}
    (hk : l+1 ≤ n) (hφ : ∀ x, 0 < φ x)
    (hb : B.s = extSupport (z t)) (hs : B.Strict) (hp : Principal u e B)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)
    (hA : ∀ i, HasDerivAt (fun s => Real.log (φ (point u e i s))) (A i) 0)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D) :
    let V := speedOn p φ (supp z) (dens (l+1) z) (t,u)
    let E := eta φ (supp z t) (dens (l+1) z t)
    HasDerivWithinAt (fun s => distanceSq z (s,u)/2)
      (V * linearRatio (l+1) (B.radii u) (fullHessian u B e) +
        (((l+1:ℕ):ℝ)+1)*supp z t u*V - E*distanceSq z (t,u) + V*drift u B e p A -
        V * linearRatio (l+1) (B.radii u) (fun i => (B.radii u i)^2)) (Iio t) t := by
  intro V E
  have hh : ∀ᶠ s in 𝓝 t, 0 < supp z s u := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    exact ((hf s hs).2 u).1
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hx : distanceSq z (t,u) = (supp z t u)^2 + ∑ i, component B.s u e i ^ 2 := by
    rw [hb]
    exact (div_left_inj₀ (show (2:ℝ) ≠ 0 by norm_num)).mp (half_square z t u e hh.self_of_nhds)
  have hv (i) : component (extSupport w) u e i =
      V * (A i + (2-p)*(component B.s u e i/B.s u.val) +
        linearRatio (l+1) (B.radii u) (Newton.diagonal (tensorPath B u e i))) -
      component B.s u e i * E := by
    have ha : component B.s u e i = supp z t u * (component B.s u e i/B.s u.val) := by
      rw [← he,mul_div_cancel₀ _ (B.positive _).ne']
    have hv := velocity_component u B e i hk hφ hb hs hp hσ ha (hA i) hz hf ht
    rw [← ha] at hv
    exact hv
  apply HasDerivAt.hasDerivWithinAt
  apply (distance_time_all u e hz hh).congr_deriv
  rw [← hb,velocity_value u hz hf ht,full_contraction u B e hk hs,hx]
  change supp z t u * (V - supp z t u * E) + _ = _
  have hsum (i) : component B.s u e i * component (extSupport w) u e i =
      V * (component B.s u e i * (A i + (2-p) * (component B.s u e i/B.s u.val))) +
      V * (component B.s u e i * linearRatio (l+1) (B.radii u) (Newton.diagonal (tensorPath B u e i))) -
      E * component B.s u e i ^ 2 := by rw [hv]; ring
  simp only [hsum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,drift,he]
  ring

end Spatial
end RadiiFlow.Estimates
