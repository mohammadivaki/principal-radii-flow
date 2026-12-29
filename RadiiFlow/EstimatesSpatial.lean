module

public import RadiiFlow.EstimatesUniform
public import ChristoffelMinkowski.GuanMaVariation
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The norm of the position vector in normal coordinates -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Spatial

open Spherical.Newton Homotopy
variable {n : ℕ}

abbrev Basis {n : ℕ} (u : Directions n) := OrthonormalBasis (Fin n) ℝ (Tangent u)
abbrev extSupport (y : Spherical.Space n) := Spherical.extend (Spherical.Space.S n y)

theorem euler (y : Spherical.Space n) (u : Directions n) :
    fderiv ℝ (extSupport y) u.val u.val = Spherical.Space.S n y u := by
  have he : (fun a : ℝ => extSupport y (a • u.val)) =ᶠ[𝓝 (1:ℝ)]
      fun a => a * Spherical.Space.S n y u := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with a ha
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    rw [extSupport,Spherical.extend,dite_eq_right (smul_ne_zero ha.ne' hu)]
    simp [norm_smul,abs_of_pos ha,ha.ne',smul_smul]
  have hf := ((Spherical.Space.smooth y u).differentiableAt (by simp)).hasFDerivAt
  have h := hf.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1:ℝ))
    (by simpa [extSupport,smul_eq_mul] using he)
  simpa [extSupport] using h

theorem embedded_grad (y : Spherical.Space n) (u : Directions n) :
    toDual ℝ (Ambient n) (grad (extSupport y) u).val =
      Spherical.Space.first n y u - Spherical.Space.S n y u • innerSL ℝ u.val := by
  ext v
  let w : Tangent u := ⟨v - ⟪u.val,v⟫ • u.val, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by simp [inner_sub_right,real_inner_smul_right])⟩
  have h := grad_apply (extSupport y) u w
  have hp : ⟪(grad (extSupport y) u).val,u.val⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (grad (extSupport y) u).prop
  change ⟪(grad (extSupport y) u).val,w.val⟫ = _ at h
  simp only [w,inner_sub_right,real_inner_smul_right,hp,mul_zero,sub_zero,map_sub,
    map_smul,smul_eq_mul,euler] at h
  rw [Spherical.Space.first_apply,toDual_apply_apply,h]
  simp [extSupport,mul_comm]

theorem norm_gradient (y : Spherical.Space n) (u : Directions n) :
    logGradientNorm y u = ‖grad (extSupport y) u‖ / Spherical.Space.S n y u := by
  rw [logGradientNorm,← embedded_grad,LinearIsometryEquiv.norm_map]
  rfl

/-- Components of the tangent gradient. -/
def component (f : Ambient n → ℝ) (u : Directions n) (e : Basis u) (i : Fin n) :=
  fderiv ℝ f u.val (e i).val

theorem norm_sum (f : Ambient n → ℝ) (u : Directions n) (e : Basis u) :
    ∑ i, component f u e i ^ 2 = ‖grad f u‖^2 := by
  simp only [component,← grad_apply]
  exact e.sum_sq_inner_left _

theorem half_square (z : ℝ → Spherical.Space n) (t : ℝ) (u : Directions n) (e : Basis u)
    (hh : 0 < Parabolic.supp z t u) :
    halfSquare (Parabolic.supp z) (gradients z) (t,u) =
      (Parabolic.supp z t u ^ 2 + ∑ i, component (extSupport (z t)) u e i ^ 2) / 2 := by
  simp only [halfSquare,gradients,norm_gradient,norm_sum]
  change Parabolic.supp z t u ^ 2 * (1 + (‖grad (extSupport (z t)) u‖ /
      Parabolic.supp z t u)^2) / 2 = _
  field_simp

end RadiiFlow.Estimates.Spatial
