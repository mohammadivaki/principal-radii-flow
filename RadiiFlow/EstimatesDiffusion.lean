module

public import RadiiFlow.EstimatesDistance

/-! # Evolution of Θσₖ in the principal frame -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ}

theorem DirectionsAt.div {X : Type*} {c : Fin n → ℝ → X} {x : X} {V h q : X → ℝ}
    {v g W H : Fin n → ℝ} (hV : DirectionsAt c x V v W) (hh : DirectionsAt c x h g H)
    (hp : ∀ a, 0 < h a) (he : ∀ a, V a = q a * h a) :
    ∃ u U : Fin n → ℝ, DirectionsAt c x q u U ∧
      W = h x • U + q x • H + (2:ℝ) • (fun i => u i*g i) := by
  let u := fun i => (v i*h x - V x * g i) / h x^2
  let U := fun i => (W i - q x * H i - 2*u i*g i) / h x
  have hx := hp x
  refine ⟨u,U,?_,?_⟩
  · intro i
    obtain ⟨h₀,d,hd,hd',hd''⟩ := hV i
    obtain ⟨_,e,he₀,he',he''⟩ := hh i
    let a := fun s => V (c i s)
    let b := fun s => h (c i s)
    refine ⟨h₀,fun s => (d s*b s-a s*e s)/b s^2,by simp [a,b,h₀,hd,he₀,u],?_,?_⟩
    · filter_upwards [hd',he'] with s hs hs'
      apply (hs.div hs' (hp _).ne').congr_of_eventuallyEq
      filter_upwards with y
      rw [Pi.div_apply,he,mul_div_cancel_right₀ _ (hp _).ne']
    · have h₁ := hd'.self_of_nhds
      have h₂ := he'.self_of_nhds
      apply (((hd''.mul h₂).sub (h₁.mul he'')).div (h₂.pow 2)
        (pow_ne_zero _ (hp _).ne')).congr_deriv
      simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,U,u,h₀,hd,he₀,he]
      field_simp
      ring
  · funext i
    simp only [U,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

namespace Spatial

open Spherical.Newton Homotopy
variable (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    {z : ℝ → Spherical.Space n} {t p : ℝ} {D : Set ℝ}
    {w : Spherical.Space n} {φ : Profile n}

theorem full_support_jet (hb : B.s = extSupport (z t)) :
    DirectionsAt (point u (basis B u)) u (supp z t)
      (component B.s u (basis B u)) (B.radii u - supp z t u • (1 : Fin n → ℝ)) := by
  intro i
  have he (v : Directions n) : B.s v.val = supp z t v := by rw [hb]; exact extend_dir _ _
  refine ⟨point_zero u _ i,slopeAt u _ i i B,slope_zero u _ i i B,?_,?_⟩
  · filter_upwards with s
    simp_rw [← he]
    exact support_first u _ i s B
  · apply (slope_derivative u _ i i 0 B).congr_deriv
    simp only [matrix_initial u _ i B (principal_basis u B),diag,ite_true,point_zero,he,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]

theorem speed_jet (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D) :
    let V := speedOn p φ (supp z) (dens (l+1) z)
    let E := eta φ (supp z t) (dens (l+1) z t)
    let y := extSupport (w + E • z t)
    ∃ v, DirectionsAt (point u (basis B u)) u (fun x => V (t,x)) v
      (Newton.component B y u - V (t,u) • (1:Fin n → ℝ)) := by
  intro V E y
  have he (x : Directions n) : y x.val = V (t,x) := normal_velocity hf ht hz x
  have h (i) := component_radius B (Spherical.Space.smooth (w + E • z t)) u i
  choose d hd hd' using h
  refine ⟨fun i => d i 0,?_⟩
  intro i
  refine ⟨point_zero u _ i,d i,rfl,?_,?_⟩
  · simp_rw [← he]
    exact hd i
  · apply (hd' i).congr_deriv
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,← he]

theorem density_time (hk : l+1 ≤ n) (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)
    (hz : HasDerivAt z w t) (E : ℝ) :
    HasDerivAt (fun s => dens (l+1) z s u)
      (dens (l+1) z t u * (linearRatio (l+1) (B.radii u)
        (Newton.component B (extSupport (w + E • z t)) u) - E*((l+1:ℕ):ℝ))) t := by
  apply (density_evolution B hb hz l E u).congr_deriv
  have hp := pk_pos hk (hs u)
  rw [← hσ,linearRatio,sigma,← coeff_sum,Nat.cast_succ]
  unfold extSupport operator
  field_simp

theorem speed_time (hk : l+1 ≤ n) (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (hσ : ∀ x, sigma (l+1) (B.radii x) = dens (l+1) z t x)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D) :
    let V := speedOn p φ (supp z) (dens (l+1) z)
    let E := eta φ (supp z t) (dens (l+1) z t)
    let W := Newton.component B (extSupport (w + E • z t)) u - V (t,u) • (1:Fin n → ℝ)
    Dt V t u (V (t,u)*linearRatio (l+1) (B.radii u) W + (2-p)*V (t,u)^2/supp z t u +
      V (t,u)^2*linearRatio (l+1) (B.radii u) 1 - (2+((l+1:ℕ):ℝ)-p)*E*V (t,u)) := by
  intro V E W
  have hd := density_time u B hk hb hs hσ hz E
  obtain ⟨hh,h⟩ := (hf t (interior_subset ht)).2 u
  have dh := h.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  apply HasDerivAt.hasDerivWithinAt
  apply (((dh.rpow_const (p:=2-p) (Or.inl hh.ne')).const_mul (φ u)).mul hd).congr_deriv
  have hl (a b) : linearRatio (l+1) (B.radii u) (a-b) =
      linearRatio (l+1) (B.radii u) a - linearRatio (l+1) (B.radii u) b := by
    simp only [linearRatio,map_sub,sub_div]
  unfold W
  rw [hl,linearRatio_mul,Real.rpow_sub_one hh.ne']
  unfold V speedOn speed E
  generalize dens (l+1) z t u = s₀
  field_simp
  ring

end Spatial
end RadiiFlow.Estimates
