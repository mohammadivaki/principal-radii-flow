module

public import RadiiFlow.Parabolic

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Parabolic
open Spherical Newton
variable {n l : ℕ} {φ : Profile n} {p t : ℝ} {D : Set ℝ}
  {z : ℝ → Spherical.Space n}


open Homotopy
variable {B : Body n}

theorem component_at_principal (B : Body n) (u : Sphere n) (i : Fin n) :
    component B B.s u i = B.radii u i := by
  have he := quadratic B u (basis B u i)
  simp [OrthonormalBasis.inner_eq_ite] at he
  rw [component,hess_apply,OrthonormalBasis.inner_eq_ite,ite_eq_left rfl]
  unfold form at he
  rw [show ⟪(basis B u i).val,(basis B u i).val⟫ = (1:ℝ) from
    show ⟪basis B u i,basis B u i⟫ = (1:ℝ) by simp] at he
  linarith

theorem support_at_time (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ht : t ∈ D) :
    ∃ B : Body n, B.Strict ∧ B.s = extend (Spherical.Space.S n (z t)) ∧
      ∀ u, sigma (l+1) (B.radii u) = dens (l+1) z t u := by
  obtain ⟨hs,hp⟩ := hf t ht
  choose r hr he using hs
  let B : Body n := {
    s := extend (Spherical.Space.S n (z t))
    smooth := Spherical.Space.smooth (z t)
    positive := fun u => by rw [extend_dir]; exact (hp u).1
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => by
      simp only [extend_dir]
      exact ((hr u).reorder (Tuple.sort _)).2 }
  refine ⟨B,fun u _ => (hr u).1 _,rfl,fun u => ?_⟩
  change sigma (l+1) (fun i => r u ((Tuple.sort (r u)) i)) = dens (l+1) z t u
  rw [← he u, sigma, sigma, pk_perm (l+1) (r u) (Tuple.sort (r u))]


theorem variation (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ht : t ∈ interior D) (hz : DifferentiableAt ℝ z t) (u : Sphere n) :
    ∃ (r w : Fin n → ℝ), (∀ i, 0 < r i) ∧ dens (l+1) z t u = sigma (l+1) r ∧
      HasDerivAt (fun s => dens (l+1) z s u)
        (fderiv ℝ (pk (l+1)) r w / (n.choose (l+1) : ℝ)) t ∧
      ∀ i, ∃ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
        Homotopy.HasRadius u v ho (supp z t) (r i) ∧
        Homotopy.HasRadius u v ho (fun x => speed p (φ x) (supp z t x) (dens (l+1) z t x))
          (w i + eta φ (supp z t) (dens (l+1) z t) * r i) := by
  obtain ⟨B,hB,he,hs⟩ := support_at_time hf (interior_subset ht)
  let f := extend (Spherical.Space.S n (deriv z t))
  have hd := density_evolution B he hz.hasDerivAt l 0 u
  simp only [zero_smul,add_zero,zero_mul,sub_zero] at hd
  refine ⟨B.radii u,component B f u,hB u,(hs u).symm,?_,?_⟩
  · rw [← coeff_sum]
    exact hd
  intro i
  let v := unitDirection B u i
  let ho := perpendicular B u i
  have hv : HasRadius u v ho (supp z t) (B.radii u i) := by
    have hc := component_radius B B.smooth u i
    rw [component_at_principal] at hc
    simp only [he,extend_dir] at hc
    exact hc
  refine ⟨v,ho,hv,?_⟩
  let η := eta φ (supp z t) (dens (l+1) z t)
  have heq : (fun x => speed p (φ x) (supp z t x) (dens (l+1) z t x)) =
      fun x : Sphere n => f x.val + η * supp z t x := by
    funext x
    rw [← normal_velocity hf ht hz.hasDerivAt, map_add, map_smul, extend_add, extend_smul,
      extend_dir (Spherical.Space.S n (z t)) x]
  rw [heq]
  obtain ⟨d,hd,hdd⟩ := component_radius B (Spherical.Space.smooth (deriv z t)) u i
  obtain ⟨g,hg,hgg⟩ := radius_scale η hv
  refine ⟨fun s => d s + g s,?_,?_⟩
  · filter_upwards [hd,hg] with s h₁ h₂
    exact h₁.add h₂
  · apply (hdd.add hgg).congr_deriv
    unfold f
    ring

end Parabolic
end RadiiFlow
