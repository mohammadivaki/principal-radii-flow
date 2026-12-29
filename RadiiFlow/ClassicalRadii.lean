module

public import RadiiFlow.Basic
public import ChristoffelMinkowski.NewtonDensity
public import ChristoffelMinkowski.PrincipalFrame
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

namespace ClassicalRadii
open InnerProductSpace Metric Homotopy WeakLimit Spherical.Newton

/- The differentiation and frame calculations are adapted from RadiusLimit,
   NewtonDensity and PrincipalFrame in ChristoffelMinkowski. Only two
   continuous spatial derivatives are used here. -/
variable {n : ℕ} {u : Directions n}
theorem ambient_radius {g : Ambient n → ℝ} (u v : Sphere n) (ho : ⟪u.val, v.val⟫ = 0)
    (hg : ContDiffAt ℝ 2 g u.val) :
    HasRadius u v ho (fun x => g x.val) (radius g u v.val) := by
  let c := fun t => (circle u v ho t).val
  let d := fun t => -Real.sin t • u.val + Real.cos t • v.val
  have hc : ∀ t, HasDerivAt c (d t) t := fun t =>
    ((Real.hasDerivAt_cos t).smul_const u.val).add ((Real.hasDerivAt_sin t).smul_const v.val)
  have hc₀ : c 0 = u.val := by simp [c, circle]
  have hd₀ : d 0 = v.val := by simp [d]
  have hd : HasDerivAt d (-u.val) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
      ((Real.hasDerivAt_cos 0).smul_const v.val))
  refine ⟨fun t => fderiv ℝ g (c t) (d t), ?_, ?_⟩
  · have ht : Tendsto c (𝓝 0) (𝓝 u.val) := hc₀ ▸ (hc 0).continuousAt
    filter_upwards [ht.eventually ((hg.of_le (show 1 ≤ (2 : ℕ∞ω) by simp)).eventually
      (by simp))] with t h
    exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hc t)
  · have hD : DifferentiableAt ℝ (fderiv ℝ g) (c 0) := by
      rw [hc₀]
      exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    refine ((hD.hasFDerivAt.comp_hasDerivAt 0 (hc 0)).clm_apply hd).congr_deriv ?_
    simp only [Function.comp_apply, hc₀, hd₀, radius, map_neg, sub_eq_add_neg]
    ring


private theorem tangent_frame (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    Frame u.val (fun i => (e i).val) := by
  have hp (i) : ⟪u.val,(e i).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  refine ⟨norm_eq_of_mem_sphere u, hp, e.inner_eq_ite, ?_⟩
  intro y
  let v : Tangent u := ⟨project u.val y, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (project_normal (norm_eq_of_mem_sphere u) y)⟩
  have he (i) : ⟪e i,v⟫ = ⟪(e i).val,y⟫ := by
    change ⟪(e i).val,project u.val y⟫ = _
    rw [project, inner_sub_right, real_inner_smul_right, real_inner_comm u.val (e i).val,
      hp i, mul_zero, sub_zero]
  have h := e.sum_repr' v
  simp only [he] at h
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using!
    congrArg (fun z : Tangent u => z.val) h


theorem at_normal {g : Ambient n → ℝ} (u : Directions n)
    (hg : ContDiffAt ℝ 2 g u.val)
    (hpos : ∀ v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < form g u.val v.val v.val)
    (k : ℕ) :
    ∃ r : Fin n → ℝ, PrincipalRadii (fun x => g x.val) u r ∧
      sigma k r = density k g u / (n.choose k : ℝ) := by
  have sym (v w : Tangent u) : hess g u v w = hess g u w v := by
    rw [hess_apply,hess_apply,hg.isSymmSndFDerivAt (by simp) v.val w.val,real_inner_comm]
  let Q := Newton.hess g u + g u.val • Newton.metric u
  let T : Tangent u →ₗ[ℝ] Tangent u :=
    ((toDual ℝ (Tangent u)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Q).toLinearMap
  have hT (v w : Tangent u) : ⟪T v,w⟫ = Newton.hess g u v w + g u.val * ⟪v,w⟫ := by
    change ⟪(toDual ℝ (Tangent u)).symm (Q v),w⟫ = _
    rw [toDual_symm_apply]
    rfl
  have hsym : T.IsSymmetric := by
    intro v w
    rw [real_inner_comm (T w) v, hT, hT, sym v w, real_inner_comm v w]
  have hn : Module.finrank ℝ (Tangent u) = n := by
    let : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp [Ambient]⟩
    exact Submodule.finrank_orthogonal_span_singleton (n := n) (norm_ne_zero_iff.mp (by simp))
  let e := hsym.eigenvectorBasis hn
  let r := hsym.eigenvalues hn
  have he (i : Fin n) : T (e i) = r i • e i := hsym.apply_eigenvectorBasis hn i
  have hm (i j : Fin n) : form g u.val (e i).val (e j).val = diag r i j := by
    have ha : form g u.val (e i).val (e j).val = ⟪T (e j),e i⟫ := by
      rw [hT,hess_apply,form,real_inner_comm (e i) (e j)]
      change _ = _ - _ * ⟪(e i).val,(e j).val⟫ + _ * ⟪(e i).val,(e j).val⟫
      ring
    rw [ha,he,real_inner_smul_left,e.inner_eq_ite]
    by_cases h : i = j
    · simp [diag,h]
    · simp [diag,h,Ne.symm h]
  refine ⟨r,⟨?_,e,?_⟩,?_⟩
  · intro i
    let v : Directions n := ⟨e i, by rw [mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
    have ho : ⟪u.val,v.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
    exact (hpos v ho).trans_eq ((hm i i).trans (by simp [diag]))
  · intro v ho
    let w := tangentVector u v ho
    have hv : ‖w‖ = 1 := norm_eq_of_mem_sphere v
    have hr : WeakLimit.radius g u v.val = ⟪T w,w⟫ := by
      rw [hT, Newton.hess_apply, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, mul_one]
      rfl
    have hd : WeakLimit.radius g u v.val = ∑ i, r i * ⟪e i,w⟫ ^ 2 := by
      rw [hr, ← e.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsym w (e i), he, real_inner_smul_right, real_inner_comm w (e i), sq, mul_assoc]
    rw [← hd]
    exact ambient_radius u v ho hg
  · rw [sigma]
    congr 1
    cases k with
    | zero => rw [density,pk_zero]
    | succ j => rw [(tangent_frame e).density_eq, funext (fun i => funext (hm i)),
        tensor_diag,scalar_diag]

end ClassicalRadii
end RadiiFlow
