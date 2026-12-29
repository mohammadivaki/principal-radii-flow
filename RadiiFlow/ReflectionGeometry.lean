module

public import RadiiFlow.Comparison
public import ChristoffelMinkowski.SphereRotations
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The Aleksandrov reflection used in Theorem 1.3

For two distinct normals u and v reflect in the hyperplane perpendicular
to u − v. Near u the distance from x to its reflection is a linear function
of x. Thus the translation of the reflected support does not change the
principal radii at u. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Reflection

open Set Metric Filter Topology Submodule
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy
open ChristoffelMinkowski.Spherical.Newton

variable {n k : ℕ} {u v : Sphere n} {h s : Profile n} {r : Fin n → ℝ}

private def tangentIso (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) (u : Sphere n) :
    Tangent u ≃ₗᵢ[ℝ] Tangent (sphereIso R u) where
  toFun w := ⟨R w.val,mem_orthogonal_singleton_iff_inner_right.mpr
    ((R.inner_map_map _ _).trans (mem_orthogonal_singleton_iff_inner_right.mp w.prop))⟩
  invFun w := ⟨R.symm w.val,mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [← R.inner_map_map,R.apply_symm_apply]
    exact mem_orthogonal_singleton_iff_inner_right.mp w.prop)⟩
  map_add' x y := Subtype.ext (map_add R _ _)
  map_smul' a x := Subtype.ext (map_smul R a _)
  left_inv x := Subtype.ext (R.symm_apply_apply _)
  right_inv x := Subtype.ext (R.apply_symm_apply _)
  norm_map' x := R.norm_map _

theorem principal_isometry (R : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (hr : PrincipalRadii h (sphereIso R u) r) :
    PrincipalRadii (fun x => h (sphereIso R x)) u r := by
  obtain ⟨hp,e,he⟩ := hr
  let L := tangentIso R u
  refine ⟨hp,e.map L.symm,fun w hw => ?_⟩
  have hw' : ⟪(sphereIso R u).val,(sphereIso R w).val⟫ = 0 := (R.inner_map_map _ _).trans hw
  have hf (i : Fin n) : ⟪(e.map L.symm) i,tangentVector u w hw⟫ =
      ⟪e i,tangentVector (sphereIso R u) (sphereIso R w) hw'⟫ := by
    change ⟪L.symm (e i),_⟫ = ⟪e i,L (tangentVector u w hw)⟫
    rw [← L.inner_map_map,L.apply_symm_apply]
  have hc (t : ℝ) : sphereIso R (circle u w hw t) =
      circle (sphereIso R u) (sphereIso R w) hw' t := by
    apply Subtype.ext
    change R (Real.cos t • u.val + Real.sin t • w.val) = Real.cos t • R u.val + Real.sin t • R w.val
    rw [map_add,map_smul,map_smul]
  simp_rw [hf]
  obtain ⟨d,hd,hd'⟩ := he (sphereIso R w) hw'
  refine ⟨d,?_,hd'⟩
  simp_rw [hc]
  exact hd

private theorem principal_of_germ {g : Profile n} (hr : PrincipalRadii h u r)
    (he : g =ᶠ[𝓝 u] h) : PrincipalRadii g u r := by
  obtain ⟨hp,e,hp'⟩ := hr
  refine ⟨hp,e,fun w hw => ?_⟩
  have hc : Continuous (circle u w hw) := by unfold circle; fun_prop
  have hz : circle u w hw 0 = u := by ext; simp [circle]
  have he' : (fun t => g (circle u w hw t)) =ᶠ[𝓝 (0:ℝ)] fun t => h (circle u w hw t) :=
    he.comp_tendsto (by have ht := hc.tendsto 0; rw [hz] at ht; exact ht)
  obtain ⟨d,hd,hd'⟩ := hp' w hw
  refine ⟨d,?_,by rw [he.eq_of_nhds]; exact hd'⟩
  filter_upwards [hd,he'.eventually_nhds] with x hx hx'
  exact hx.congr_of_eventuallyEq hx'

private theorem principal_translate (hr : PrincipalRadii h u r) (z : Ambient n) :
    PrincipalRadii (fun w => h w - ⟪z,w.val⟫) u r := by
  obtain ⟨hp,e,he⟩ := hr
  refine ⟨hp,e,fun w ho => ?_⟩
  simpa only [interpolate_one,sub_self,zero_add,one_mul] using!
    radius_interpolate u w ho (τ := 1) z (he w ho)

def mirror (u v : Sphere n) : Ambient n ≃ₗᵢ[ℝ] Ambient n :=
  (ℝ ∙ (u.val - v.val))ᗮ.reflection

def reflected (u v : Sphere n) := sphereIso (mirror u v)

@[simp] theorem reflected_at (u v : Sphere n) : reflected u v u = v :=
  Subtype.ext (reflection_sub (by rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]))

private theorem distance_linear (hne : u ≠ v) (b : ℝ) :
    ∃ z : Ambient n, ∀ᶠ w in 𝓝 u, b * dist w (reflected u v w) = -⟪z,w.val⟫ := by
  let d := u.val - v.val
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
  have hd' : 0 < ⟪d,u.val⟫ := by
    have hh := sq_pos_of_pos (norm_pos_iff.mpr hd)
    unfold d at hh ⊢
    rw [norm_sub_sq_real,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere] at hh
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,real_inner_comm]
    linarith
  have hc : Continuous (fun w : Sphere n => ⟪d,w.val⟫) :=
    continuous_const.inner continuous_subtypeVal
  refine ⟨(-(2*b*‖d‖ / ‖d‖^2)) • d,?_⟩
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hd')] with w hw
  have hn : 0 ≤ ⟪d,w.val⟫ / ‖d‖ ^ 2 := div_nonneg (le_of_lt hw) (sq_nonneg _)
  have he : w.val - mirror u v w.val = (2 * (⟪d,w.val⟫ / ‖d‖ ^ 2)) • d := by
    unfold mirror d
    rw [reflection_orthogonal_apply,reflection_singleton_apply,two_smul,
      RCLike.ofReal_real_eq_id,id_eq,two_mul,add_smul]
    abel
  change b * dist w.val (mirror u v w.val) = _
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),real_inner_smul_left]
  ring

def translated (h : Profile n) (u v : Sphere n) (b : ℝ) : Profile n :=
  fun w => h (reflected u v w) + b * dist w (reflected u v w)

theorem principal_translated (hne : u ≠ v) (hr : PrincipalRadii h v r) (b : ℝ) :
    PrincipalRadii (translated h u v b) u r := by
  obtain ⟨z,hz⟩ := distance_linear hne b
  have hr' : PrincipalRadii h (sphereIso (mirror u v) u) r := by
    change PrincipalRadii h (reflected u v u) r
    rwa [reflected_at]
  apply principal_of_germ (principal_translate (principal_isometry _ hr') z)
  filter_upwards [hz] with w hw
  rw [translated,hw,← sub_eq_add_neg]
  rfl

theorem density_contact (hs : HasDensity k h s) (hne : u ≠ v) {a b : ℝ} (ha : 0 < a)
    (he : h u = a * (h v + b * dist u v))
    (hmax : ∀ x y, h x ≤ a * (h y + b * dist x y)) : s u ≤ a ^ k * s v := by
  obtain ⟨r,hr,er⟩ := hs u
  obtain ⟨R,hR,eR⟩ := hs v
  let g : Profile n := fun x => a * translated h u v b x
  have hg : PrincipalRadii g u (fun i => a * R i) := (principal_translated hne hR b).scale ha
  have he' : h u = g u := by simp only [g,translated,reflected_at,he]
  have hm (x) : h x - g x ≤ h u - g u := by
    rw [he',sub_self]
    exact sub_nonpos.mpr (hmax x (reflected u v x))
  rw [← er,← eR,← sigma_scale,sigma,sigma,← pk_perm k r (Tuple.sort r),
    ← pk_perm k (fun i => a * R i) (Tuple.sort (fun i => a * R i))]
  refine div_le_div_of_nonneg_right (pk_mono k (fun i => (hr.1 _).le) ?_) (by positivity)
  intro i
  simpa only [he',sub_self,add_zero] using hr.compare hg hm i

end RadiiFlow.Reflection
