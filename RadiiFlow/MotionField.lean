module

public import RadiiFlow.MotionGeometry
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The tangential correction for (1.1)

We use the field of ChristoffelMinkowski.LabelFlowField. Its construction
uses only strict convexity. We also prove the converse. If a trajectory
on the support surface moves normally, its normal solves the equation
of this field. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.LabelFlow ChristoffelMinkowski.Continuation
open InnerProductSpace ChristoffelMinkowski.Spherical.Space

namespace RadiiFlow.Motion

variable {n : ℕ} {t : ℝ} {D : Set ℝ} {s : ℝ → Ambient n → ℝ}

theorem Geometry.smooth_G (h : Geometry D s) (ht : t ∈ D)
    (u : Directions n) : ContDiffAt ℝ ∞ (G s).uncurry (t,u.val) := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := smooth_dx (h.smooth t ht u)
  exact ((h.smooth t ht u).smul contDiffAt_snd).add
    ((L.contDiff.contDiffAt.comp _ hd).sub ((hd.clm_apply contDiffAt_snd).smul contDiffAt_snd))

theorem Geometry.dt_inner (h : Geometry D s) (ht : t ∈ D)
    (u : Directions n) :
    ⟪u.val,dt (G s) t u.val⟫ = dt s t u.val := by
  have hd := (has_dt ((h.smooth_G ht u).differentiableAt (by simp))).inner ℝ
    (hasDerivAt_const _ u.val)
  simp only [gauss_inner, inner_zero_right, zero_add] at hd
  rw [real_inner_comm]
  exact hd.unique (has_dt ((h.smooth t ht u).differentiableAt (by simp)))

theorem Geometry.smooth_L (h : Geometry D s) (ht : t ∈ D)
    (u : Directions n) : ContDiffAt ℝ ∞ (L s).uncurry (t,u.val) := by
  have hr := (smooth_radial n).contDiffAt.comp (f := Prod.snd) (t,u.val) contDiffAt_snd
  exact ((smooth_dx (h.smooth_G ht u)).clm_comp (contDiffAt_const.sub hr)).add hr

theorem Geometry.L_inner (h : Geometry D s) (ht : t ∈ D)
    (u : Directions n) (v : Ambient n) :
    ⟪u.val,L s t u.val v⟫ = ⟪u.val,v⟫ := by
  obtain ⟨B,he,_⟩ := h.model ht
  let w : Tangent u := ⟨Newton.project u.val v,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (Newton.project_normal (norm_eq_of_mem_sphere u) _)⟩
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B.derivative_tangent u w)
  rw [L_apply, dx, gauss_eq he, inner_add_right, hw, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, zero_add]

theorem Geometry.L_invertible (h : Geometry D s) (ht : t ∈ D)
    (u : Directions n) : (L s t u.val).IsInvertible := by
  obtain ⟨B,he,hB⟩ := h.model ht
  have hker (v : Ambient n) (hv : L s t u.val v = 0) : v = 0 := by
    have hn : ⟪u.val,v⟫ = 0 := by rw [← h.L_inner ht u v, hv, inner_zero_right]
    rw [L_apply, Newton.project, hn, zero_smul, sub_zero, add_zero, dx, gauss_eq he] at hv
    let w : Tangent u := ⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hn⟩
    have hw : B.dGauss u w = 0 := Subtype.ext hv
    exact congrArg Subtype.val ((B.dGauss_bijective hB u).1 (hw.trans (map_zero _).symm))
  let A := (L s t u.val).toLinearMap
  have hi : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  exact ⟨(LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    ).toContinuousLinearEquiv, rfl⟩

theorem Geometry.field_smooth (h : Geometry D s) (ht : t ∈ D)
    (u : Directions n) : ContDiffAt ℝ ∞ (field s).uncurry (t,u.val) := by
  have hv := ((h.L_invertible ht u).contDiffAt_map_inverse.comp (t,u.val)
    (h.smooth_L ht u)).clm_apply (smooth_dt (h.smooth_G ht u))
  exact ((contDiffAt_snd.inner ℝ hv).smul contDiffAt_snd).sub
    ((contDiffAt_snd.inner ℝ contDiffAt_snd).smul hv)

theorem Geometry.cancel (h : Geometry D s) (ht : t ∈ D)
    (u : Directions n) :
    dt (G s) t u.val + dx (G s) t u.val (field s t u.val) = dt s t u.val • u.val := by
  let v := (L s t u.val).inverse (dt (G s) t u.val)
  have he : L s t u.val v = dt (G s) t u.val :=
    (h.L_invertible ht u).self_apply_inverse _
  have hn : ⟪u.val,v⟫ = dt s t u.val := by
    rw [← h.L_inner ht u v, he, h.dt_inner ht u]
  have hf : field s t u.val = - Newton.project u.val v := by
    change ⟪u.val,v⟫ • u.val - ⟪u.val,u.val⟫ • v = _
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_smul,
      Newton.project, neg_sub]
  rw [← he, L_apply, hf, map_neg, hn, add_right_comm, add_neg_cancel, zero_add]

theorem Geometry.along (h : Geometry D s) (ht : t ∈ D)
    {ν : ℝ → Sphere n} {v : Ambient n}
    (hd : HasDerivWithinAt (fun r => (ν r).val) v D t) :
    HasDerivWithinAt (fun r => G s r (ν r).val)
      (dt (G s) t (ν t).val + dx (G s) t (ν t).val v) D t := by
  have hg := (h.smooth_G ht (ν t)).differentiableAt (by simp)
  have he := hg.hasFDerivAt.comp_hasDerivWithinAt (f := fun r => (r,(ν r).val)) t
    (HasDerivWithinAt.prodMk ((hasDerivAt_id' t).hasDerivWithinAt) hd)
  apply he.congr_deriv
  rw [has_dx hg, dt, ← map_add]
  simp

theorem Geometry.recover (h : Geometry D s) (hD : Window D) (ht : t ∈ D)
    {ν : ℝ → Sphere n} {v : Ambient n} {c : ℝ}
    (hd : HasDerivWithinAt (fun r => (ν r).val) v D t)
    (hx : HasDerivWithinAt (fun r => G s r (ν r).val) (c • (ν t).val) D t) :
    dt s t (ν t).val = c ∧ v = field s t (ν t).val := by
  have hu := hD.unique ht
  have hv := hd.norm_sq
  simp only [norm_eq_of_mem_sphere,one_pow] at hv
  have hv' : ⟪(ν t).val,v⟫ = 0 := (mul_eq_zero.mp
    ((hv.derivWithin hu).symm.trans
      ((hasDerivAt_const t (1:ℝ)).hasDerivWithinAt.derivWithin hu))).resolve_left two_ne_zero
  have he := (((h.along ht hd).derivWithin hu).symm.trans (hx.derivWithin hu))
  have hl (w : Ambient n) (hw : ⟪(ν t).val,w⟫ = 0) :
      L s t (ν t).val w = dx (G s) t (ν t).val w := by
    rw [L_apply, Newton.project, hw, zero_smul, sub_zero, add_zero]
  have hc : dt s t (ν t).val = c := by
    have hh := congrArg (inner ℝ (ν t).val) he
    rw [inner_add_right,h.dt_inner ht,← hl v hv',h.L_inner ht,hv',add_zero,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one] at hh
    exact hh
  refine ⟨hc,?_⟩
  have hL : L s t (ν t).val v = L s t (ν t).val (field s t (ν t).val) := by
    rw [hl v hv',hl _ (field_tangent _ _ _)]
    apply add_left_cancel (a := dt (G s) t (ν t).val)
    rw [h.cancel ht,he,hc]
  obtain ⟨e,he'⟩ := h.L_invertible ht (ν t)
  exact e.injective (by rw [← he'] at hL; exact hL)

end RadiiFlow.Motion
