module

public import RadiiFlow.EstimatesDiffusion

/-! # The test functions of Lemmas 2.9 and 2.10 at a spatial extremum -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Spatial

open Spherical.Newton Homotopy Parabolic
variable {n l : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    {z : ℝ → Spherical.Space n} {t p : ℝ} {D : Set ℝ}
    {w : Spherical.Space n} {φ : Profile n}

theorem rate_time (hk : l+1 ≤ n) (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D) :
    let S := rateOn p φ (supp z) (dens (l+1) z)
    let E := eta φ (supp z t) (dens (l+1) z t)
    let g := component B.s u (basis B u)
    ∃ v U, DirectionsAt (point u (basis B u)) u (fun x => S (t,x)) v U ∧
      Dt S t u (supp z t u*S (t,u)*linearRatio (l+1) (B.radii u) U +
        2*S (t,u)*linearRatio (l+1) (B.radii u) (fun i => v i*g i) +
        reaction (l+1:ℕ) p E (S (t,u))) := by
  intro S E g
  let V := speedOn p φ (supp z) (dens (l+1) z)
  have he (x : Directions n) : V (t,x) = S (t,x) * supp z t x :=
    speed_eq _ _ _ (((hf t (interior_subset ht)).2 x).1)
  obtain ⟨_,hV⟩ := speed_jet u B hz hf ht
  obtain ⟨v,U,hv,hU⟩ := hV.div (full_support_jet u B hb)
    (fun x => ((hf t (interior_subset ht)).2 x).1) he
  refine ⟨v,U,hv,?_⟩
  let C := Newton.component B (extSupport (w + E • z t)) u
  have hC : C = supp z t u • U + S (t,u) • B.radii u + (2:ℝ) • (fun i => v i*g i) := by
    change C - V (t,u) • (1:Fin n → ℝ) = _ at hU
    rw [he,smul_sub,← mul_smul] at hU
    unfold g
    rw [sub_eq_iff_eq_add.mp hU]
    abel
  have hd := density_time u B hk hb hs hσ hz E
  change HasDerivAt _ (_ * (linearRatio (l+1) (B.radii u) C - _)) _ at hd
  have hl (a b) : linearRatio (l+1) (B.radii u) (a+b) =
      linearRatio (l+1) (B.radii u) a + linearRatio (l+1) (B.radii u) b := by
    simp only [linearRatio,map_add,add_div]
  rw [hC,hl,hl,linearRatio_mul,linearRatio_mul,linearRatio_mul,normalized_euler hk (hs u)] at hd
  obtain ⟨hh,h⟩ := (hf t (interior_subset ht)).2 u
  have dh := (h.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).hasDerivWithinAt (s:=Iio t)
  apply (rate_derivative (K:=((l+1:ℕ):ℝ)) hh dh hd).congr_deriv
  unfold S rateOn rate E
  ring

theorem at_minimum {A : Fin n → ℝ} {a : ℝ}
    (hk : l+1 ≤ n) (hφ : ∀ x, 0 < φ x) (ha : 0 < a)
    (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)
    (hA : ∀ i, HasDerivAt (fun s => Real.log (φ (point u (basis B u) i s))) (A i) 0)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D)
    (hm : MinAt (lowerTest a (speedOn p φ (supp z) (dens (l+1) z)) (distanceSq z)) t u) :
    let V := speedOn p φ (supp z) (dens (l+1) z)
    let E := eta φ (supp z t) (dens (l+1) z t)
    ∃ d N, Dt (lowerTest a V (distanceSq z)) t u d ∧ 0 ≤ N ∧
      d = lowerReaction p (l+1:ℕ) a (supp z t u) E (V (t,u)) (distanceSq z (t,u)) N
        (drift u B (basis B u) p A) := by
  intro V E
  have hh (x) := ((hf t (interior_subset ht)).2 x).1
  have hv : 0 < V (t,u) := mul_pos (mul_pos (hφ u) (Real.rpow_pos_of_pos (hh _) _))
    ((hf t (interior_subset ht)).1.pos hk u)
  obtain ⟨_,hV⟩ := speed_jet u B hz hf ht
  have hp := principal_basis u B
  exact lower_contact hk (hs u) (hh u) ha hv hV (full_distance_jet u B _ hb hh hp) hm
    (speed_time u B hk hb hs hσ hz hf ht)
    (full_distance_time u B _ hk hφ hb hs hp hσ hA hz hf ht)

theorem at_maximum {A : Fin n → ℝ} {ε : ℝ}
    (hk : l+1 ≤ n) (hφ : ∀ x, 0 < φ x) (hε : 0 < ε)
    (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)
    (hA : ∀ i, HasDerivAt (fun s => Real.log (φ (point u (basis B u) i s))) (A i) 0)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D)
    (hε' : ∀ x, 0 < 1 - ε*distanceSq z (t,x)/2)
    (hm : MaxAt (upperTest ε (rateOn p φ (supp z) (dens (l+1) z)) (distanceSq z)) t u) :
    let S := rateOn p φ (supp z) (dens (l+1) z)
    let E := eta φ (supp z t) (dens (l+1) z t)
    ∃ d L, Dt (upperTest ε S (distanceSq z)) t u d ∧ L ≤ 0 ∧
      d ≤ upperReaction (l+1:ℕ) p ε (S (t,u)) (1-ε*distanceSq z (t,u)/2) E
        (distanceSq z (t,u)) (supp z t u) (drift u B (basis B u) p A)
        (linearRatio (l+1) (B.radii u) (fun i => B.radii u i^2)) L := by
  intro S E
  have hh (x) := ((hf t (interior_subset ht)).2 x).1
  have hv : 0 < S (t,u) := mul_pos (mul_pos (hφ u) (Real.rpow_pos_of_pos (hh _) _))
    ((hf t (interior_subset ht)).1.pos hk u)
  obtain ⟨_,_,hS,hd⟩ := rate_time u B hk hb hs hσ hz hf ht
  have hp := principal_basis u B
  have hr := full_distance_time u B _ hk hφ hb hs hp hσ hA hz hf ht
  dsimp only at hr
  rw [show speedOn p φ (supp z) (dens (l+1) z) (t,u) = supp z t u * S (t,u)
    from (speed_eq _ _ _ (hh _)).trans (mul_comm _ _)] at hr
  refine eq_2_6 hk (hs u) (hh u) hε hv hS (full_distance_jet u B _ hb hh hp) hε' hm hd ?_
  apply hr.congr_deriv
  unfold E
  ring

end RadiiFlow.Estimates.Spatial
