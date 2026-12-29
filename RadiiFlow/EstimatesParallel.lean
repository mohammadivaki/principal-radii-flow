module

public import RadiiFlow.EstimatesSpatial

/-! # Parallel frames with prescribed initial basis

The great-circle transport and the spectral calculation in
ChristoffelMinkowski.GuanMa.Parallel also work with any prescribed
orthonormal basis. This permits the rotation at contact in Lemma 2.5.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Spatial

open Spherical.Newton Homotopy
variable {n : ℕ} (u : Directions n) (e : Basis u) (j i : Fin n) (t : ℝ)

def dir (i : Fin n) := (e i).val

theorem perp (i : Fin n) : ⟪u.val,dir u e i⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop

def axis : Directions n :=
  ⟨dir u e j, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one j⟩

def point : Directions n := circle u (axis u e j) (perp u e j) t

def vector : Ambient n :=
  if i = j then -sin t • u.val + cos t • dir u e j else dir u e i

@[simp] theorem point_zero : point u e j 0 = u := by
  apply Subtype.ext
  simp [point, circle]

@[simp] theorem vector_zero : vector u e j i 0 = dir u e i := by
  by_cases h : i = j <;> simp [vector, h]

theorem dot (a b : Fin n) :
    ⟪dir u e a, dir u e b⟫ = if a = b then 1 else 0 :=
  e.inner_eq_ite _ _

theorem normal : ⟪dir u e i, u.val⟫ = 0 := by
  rw [real_inner_comm, perp]

theorem nx : ⟪u.val, u.val⟫ = 1 := by simp

theorem tangent : ⟪(point u e j t).val, vector u e j i t⟫ = 0 := by
  by_cases h : i = j
  · simp only [point, circle, axis, vector, h, ↓reduceIte, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, normal, perp, dot, nx]
    ring
  · simp [point, circle, axis, vector, h, Ne.symm h, inner_add_left, real_inner_smul_left,
      perp, dot]

def frame (u : Directions n) (e : Basis u) (j : Fin n)
    (t : ℝ) (i : Fin n) : Tangent (point u e j t) :=
  ⟨vector u e j i t, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (tangent _ _ _ _ _)⟩

theorem orthonormal : Orthonormal ℝ (frame u e j t) := by
  refine orthonormal_iff_ite.mpr fun a b => ?_
  change ⟪vector u e j a t, vector u e j b t⟫ = _
  by_cases ha : a = j <;> by_cases hb : b = j
  · simp only [vector, ha, hb, ↓reduceIte, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, normal, perp, dot, nx]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [vector, ha, hb, Ne.symm hb, inner_add_left, real_inner_smul_left, perp, dot]
  · simp [vector, ha, hb, inner_add_right, real_inner_smul_right, normal, dot]
  · simp [vector, ha, hb, dot]

theorem point_deriv : HasDerivAt (fun t => (point u e j t).val) (dir u e j) 0 := by
  simpa only [point, circle, axis, sin_zero, cos_zero, neg_zero, zero_smul, one_smul,
    zero_add] using! (((Real.hasDerivAt_cos 0).smul_const u.val).add
      ((Real.hasDerivAt_sin 0).smul_const (dir u e j)))

theorem vector_deriv : HasDerivAt (vector u e j i)
    ((-⟪dir u e j, dir u e i⟫) • u.val) 0 := by
  by_cases h : i = j
  · subst i
    unfold vector
    simpa only [dot, ↓reduceIte, sin_zero, cos_zero, neg_zero, zero_smul, one_smul,
      add_zero] using! (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
      ((Real.hasDerivAt_cos 0).smul_const (dir u e j)))
  · unfold vector
    simpa only [dot, h, Ne.symm h, ↓reduceIte, neg_zero, zero_smul] using! hasDerivAt_const (0 : ℝ) (dir u e i)


variable (B : WeakLimit.Support (Ambient n) n) (l : Fin n)

def matrixPath (B : WeakLimit.Support (Ambient n) n) (u : Directions n) (e : Basis u)
    (j : Fin n) (s : ℝ) : Mat n :=
  fun i l => form B.s (point u e j s).val (vector u e j i s) (vector u e j l s)

def tensorPath (B : WeakLimit.Support (Ambient n) n) (u : Directions n) (e : Basis u)
    (j : Fin n) : Mat n :=
  fun i l => third B.s u.val (dir u e j) (dir u e i) (dir u e l)

set_option maxHeartbeats 1000000 in
theorem entry_deriv : HasDerivAt (fun s => matrixPath B u e j s i l) (tensorPath B u e j i l) 0 := by
  have h := B.smooth (point u e j 0)
  have hd := h.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  have hc := point_deriv u e j
  have ha := vector_deriv u e j i
  have hb := vector_deriv u e j l
  have hQ := (((he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply
    hb).clm_apply ha
  have hR := ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).sub
    (((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply hc)
  have hG := ha.inner ℝ hb
  refine (hQ.add (hR.mul hG)).congr_deriv ?_
  simp only [Function.comp_apply, vector_zero, point_zero, map_smul, smul_apply, smul_eq_mul,
    add_apply, real_inner_smul_left, real_inner_smul_right, normal, perp, tensorPath, third]
  ring


open Pinching Evolution

theorem matrix_principal (s : ℝ) :
    PrincipalMatrix (B.radii (point u e j s)) (matrixPath B u e j s) := by
  let _ : Nonempty (Fin n) := ⟨j⟩
  let w := point u e j s
  let a := basis B w
  let f := OrthonormalBasis.mk (orthonormal u e j s)
    ((orthonormal u e j s).linearIndependent.span_eq_top_of_card_eq_finrank
      (Module.finrank_eq_card_basis a.toBasis).symm).ge
  let P := principalFrame 1 (B.radii w) 0 0 0 0
  suffices Spectral P (matrixPath B u e j s) from this.principal
  refine ⟨fun i l => ⟪a i,f l⟫,fun i l => ?_,fun i => ?_,fun i l => ?_⟩
  · have h := a.sum_inner_mul_inner (f i) (f l)
    rw [f.inner_eq_ite] at h
    simpa only [real_inner_comm _ (f i)] using h
  · simpa only [sq,a.norm_eq_one,one_mul] using f.sum_sq_inner_left (a i)
  · change matrixPath B u e j s i l = ∑ m, B.radii w m * ⟪a m,f i⟫ * ⟪a m,f l⟫
    simpa only [a,f,OrthonormalBasis.coe_mk] using!
      bilinear B w (frame u e j s i) (frame u e j s l)

end RadiiFlow.Estimates.Spatial
