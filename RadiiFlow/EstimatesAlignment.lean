module

public import RadiiFlow.EstimatesPosition

/-! # Rotation of the principal frame at a maximum of |∇ log h| -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Spatial

open Spherical.Newton Homotopy
variable {n : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)

theorem principal_basis : Principal u (basis B u) B := by
  intro i j
  simpa only [path,zero_smul,add_zero,move_zero] using!
    congrFun (congrFun (path_zero B u i) i) j

theorem rotated {v : Tangent u} (hv : 0 < ‖v‖) {A : ℝ}
    (ha : ∀ i, ⟪v,basis B u i⟫ ≠ 0 → B.radii u i = A) :
    ∃ (e : Basis u) (i : Fin n), Principal u e B ∧
      ∀ l, ⟪v,e l⟫ = Estimates.axis i ‖v‖ l := by
  let b := basis B u
  obtain ⟨i,hi⟩ : ∃ i, ⟪v,b i⟫ ≠ 0 := by
    by_contra! h
    have hh := b.sum_sq_inner_left v
    simp only [h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero] at hh
    exact (sq_pos_of_pos hv).ne hh
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),
      inv_mul_cancel₀ hv.ne']
  let R := (ℝ ∙ (b i - w))ᗮ.reflection
  let e := b.map R
  have he (l) : e l = R (b l) := rfl
  have he₀ : e i = w := by
    rw [he]
    exact Submodule.reflection_sub ((b.norm_eq_one i).trans hw.symm)
  have he' (l) (hl : B.radii u l ≠ A) : e l = b l := by
    rw [he]
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have h₁ : i ≠ l := fun h => hl (h ▸ ha i hi)
    have h₂ : ⟪v,b l⟫ = 0 := by_contra fun h => hl (ha l h)
    change ⟪b i - w,b l⟫ = 0
    rw [inner_sub_left,show w = ‖v‖⁻¹ • v by rfl,real_inner_smul_left,h₂,b.inner_eq_ite,ite_eq_right h₁]
    ring
  have orth (m l) (h : B.radii u m ≠ B.radii u l) : ⟪b m,e l⟫ = 0 := by
    have hm : m ≠ l := fun hc => h (hc ▸ rfl)
    by_cases h₁ : B.radii u l = A
    · rw [← he' m (h₁ ▸ h),e.inner_eq_ite,ite_eq_right hm]
    · rw [he' l h₁,b.inner_eq_ite,ite_eq_right hm]
  refine ⟨e,i,?_,?_⟩
  · intro l j
    unfold dir
    rw [bilinear]
    calc
      _ = ∑ m, B.radii u l * (⟪e l,b m⟫ * ⟪b m,e j⟫) := by
        apply Finset.sum_congr rfl
        intro m _
        change B.radii u m * ⟪b m,e l⟫ * ⟪b m,e j⟫ = _
        rw [real_inner_comm (b m) (e l)]
        by_cases h : B.radii u m = B.radii u l
        · rw [h,mul_assoc]
        · rw [orth m l h]; ring
      _ = diag (B.radii u) l j := by
        rw [← Finset.mul_sum,b.sum_inner_mul_inner,e.inner_eq_ite]
        simp [diag,mul_ite]
  · intro l
    have hx : v = ‖v‖ • e i := by rw [he₀]; exact (smul_inv_smul₀ hv.ne' v).symm
    conv_lhs => rw [hx,real_inner_smul_left,e.inner_eq_ite]
    by_cases h : i = l
    · simp [Estimates.axis,h]
    · simp [Estimates.axis,h,Ne.symm h]

variable {z : ℝ → Spherical.Space n} {t : ℝ}

theorem distance_path (e : Basis u) (j : Fin n)
    (hb : B.s = extSupport (z t)) (hh : ∀ v, 0 < Parabolic.supp z t v) :
    (fun s => halfSquare (Parabolic.supp z) (gradients z) (t,point u e j s)) =
      distancePath u e j B := by
  funext s
  rw [half_square z t _ (transported u e j s B) (hh _)]
  simp only [distancePath,slopeAt,hb,component]
  rw [show extSupport (z t) (point u e j s).val = Parabolic.supp z t (point u e j s)
    from extend_dir _ _]
  simp only [transported,OrthonormalBasis.coe_mk,frame]

theorem contact_eigen (hb : B.s = extSupport (z t)) (hh : ∀ v, 0 < Parabolic.supp z t v)
    (hm : MaxAt (gradients z) t u) (i : Fin n) (hi : component B.s u (basis B u) i ≠ 0) :
    B.radii u i = (1+gradients z (t,u)^2)*B.s u.val := by
  let A := 1+gradients z (t,u)^2
  let e := basis B u
  let P := point u e i
  let Q := fun s => 2 * distancePath u e i B s - A * B.s (P s).val ^ 2
  have he (v : Directions n) : B.s v.val = Parabolic.supp z t v := by rw [hb]; exact extend_dir _ _
  have hx : IsLocalMax Q 0 := by
    refine Eventually.of_forall fun s => ?_
    have hg : 0 ≤ gradients z (t,P s) := div_nonneg (norm_nonneg _) (hh _).le
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg (hm (P s)) 2)
      (sq_nonneg (Parabolic.supp z t (P s)))
    change Q s ≤ Q 0
    unfold Q P
    rw [← distance_path u B e i hb hh,point_zero,he,he]
    simp only [halfSquare,A,point_zero]
    unfold P at hu
    linarith only [hu]
  have h := hx.hasDerivAt_eq_zero (((distance_first u e i 0 B).const_mul 2).sub
    (((support_first u e i 0 B).pow 2).const_mul A))
  rw [distance_slope_zero u e i B (principal_basis u B),slope_zero,point_zero] at h
  change component B.s u e i ≠ 0 at hi
  apply mul_left_cancel₀ hi
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,A] at h
  linarith only [h]

theorem align (hb : B.s = extSupport (z t)) (hh : ∀ v, 0 < Parabolic.supp z t v)
    (hm : MaxAt (gradients z) t u) (hg : 0 < gradients z (t,u)) :
    ∃ (e : Basis u) (i : Fin n), Principal u e B ∧
      ∀ l, component B.s u e l = Estimates.axis i (Parabolic.supp z t u * gradients z (t,u)) l := by
  have he : ‖grad B.s u‖ = Parabolic.supp z t u * gradients z (t,u) := by
    rw [hb,gradients,norm_gradient]
    exact (mul_div_cancel₀ _ (hh u).ne').symm
  have hp := he.trans_gt (mul_pos (hh u) hg)
  have hc (i) (hi : ⟪grad B.s u,basis B u i⟫ ≠ 0) :
      B.radii u i = (1+gradients z (t,u)^2)*B.s u.val := by
    rw [grad_apply] at hi
    exact contact_eigen u B hb hh hm i hi
  obtain ⟨e,i,hp',ha⟩ := rotated u B hp hc
  refine ⟨e,i,hp',fun l => ?_⟩
  rw [← he,← ha,grad_apply]
  rfl

end RadiiFlow.Estimates.Spatial
