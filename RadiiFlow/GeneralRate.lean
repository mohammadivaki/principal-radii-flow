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

variable (u : Directions n) {L : Functional n}

theorem speed_jet (H : Body n)
    (hv : ∀ x, Spherical.Space.S n w x = speed p (φ x) (supp z t x) (density F q B t x)) :
    let V := speedOn p φ (supp z) (density F q B)
    ∃ v, DirectionsAt (point u (basis H u)) u (fun x => V (t,x)) v
      (Newton.component H (extSupport w) u - V (t,u) • (1:Fin n → ℝ)) := by
  intro V
  have he (x : Directions n) : extSupport w x.val = V (t,x) := (extend_dir _ _).trans (hv x)
  have h (i) := component_radius H (Spherical.Space.smooth w) u i
  choose d hd hd' using h
  refine ⟨fun i => d i 0,?_⟩
  intro i
  refine ⟨point_zero u _ i,d i,rfl,?_,?_⟩
  · simp_rw [← he]
    exact hd i
  · apply (hd' i).congr_deriv
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,← he]

theorem rate_time (hn : 0 < n) (hF : Admissible F c) (hL : Linearization F q c ((B t).radii u) L)
    (hb : ∀ s ∈ D, (B s).s = extSupport (z s)) (hs : ∀ s ∈ D, (B s).Strict)
    (ht : t ∈ interior D) (hz : HasDerivAt z w t) (hh : ∀ x, 0 < supp z t x)
    (hv : ∀ x, Spherical.Space.S n w x = speed p (φ x) (supp z t x) (density F q B t x)) :
    let S := rateOn p φ (supp z) (density F q B)
    let g := Spatial.component (B t).s u (basis (B t) u)
    ∃ v U, DirectionsAt (point u (basis (B t) u)) u (fun x => S (t,x)) v U ∧
      Dt S t u (supp z t u*S (t,u)*L U +
        2*S (t,u)*L (fun i => v i*g i) +
        reaction q p 0 (S (t,u))) := by
  intro S g
  let V := speedOn p φ (supp z) (density F q B)
  have he (x : Directions n) : V (t,x) = S (t,x) * supp z t x :=
    speed_eq _ _ _ (hh x)
  obtain ⟨_,hV⟩ := speed_jet u (B t) hv
  obtain ⟨v,U,hdir,hU⟩ := hV.div (full_support_jet u (B t) (hb _ (interior_subset ht)))
    hh he
  refine ⟨v,U,hdir,?_⟩
  let C := Newton.component (B t) (extSupport w) u
  have hC : C = supp z t u • U + S (t,u) • (B t).radii u + (2:ℝ) • (fun i => v i*g i) := by
    change C - V (t,u) • (1:Fin n → ℝ) = _ at hU
    rw [he,smul_sub,← mul_smul] at hU
    unfold g
    rw [sub_eq_iff_eq_add.mp hU]
    abel
  have hd := variation u hn hF hL hb hs ht hz
  change HasDerivAt _ (_ * (L C)) _ at hd
  rw [hC,map_add,map_add,map_smul,map_smul,map_smul,hL.euler] at hd
  simp only [smul_eq_mul] at hd
  have dh : HasDerivWithinAt (fun s => supp z s u)
      (speed p (φ u) (supp z t u) (density F q B t u) - supp z t u * 0) (Iio t) t := by
    rw [mul_zero,sub_zero,← hv]
    exact ((ContinuousMap.evalCLM (M:=ℝ) ℝ u).hasFDerivAt.comp_hasDerivAt t
      ((Spherical.Space.S n).hasFDerivAt.comp_hasDerivAt (f:=z) t hz)).hasDerivWithinAt
  apply (rate_derivative (K:=q) (hh u) dh hd).congr_deriv
  unfold S rateOn rate
  ring

end RadiiFlow.Estimates.General
