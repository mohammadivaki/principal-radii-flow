module

public import RadiiFlow.EvolutionTensorRadial

/-! # The radially parallel frame and the matrix of principal radii -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}


variable (B u) (a b : Fin n) (x : Ambient n)

def q := ⟪direction B u a,x⟫ * (‖x‖ + ⟪u.val,x⟫)⁻¹

def transport := direction B u a - q B u a x • (u.val + unit x)

def regular (u : Directions n) (x : Ambient n) := ‖x‖ + ⟪u.val,x⟫

theorem unit_ne : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)

theorem regular_pos : 0 < regular u u.val := by simp [regular]

theorem regular_near : ∀ᶠ y in 𝓝 u.val, y ≠ 0 ∧ 0 < regular u y :=
  (eventually_ne_nhds (unit_ne u)).and
    ((continuous_norm.add (continuous_const.inner continuous_id)).continuousAt.eventually
      (lt_mem_nhds (regular_pos u)))

variable {x} (hx : x ≠ 0) (hp : 0 < regular u x)

include hx hp in
theorem q_eq :
    ⟪direction B u a,unit x⟫ = q B u a x * (1 + ⟪u.val,unit x⟫) := by
  unfold regular at hp
  have hn := norm_pos_iff.mpr hx
  rw [Continuation.unit,real_inner_smul_right,real_inner_smul_right,q]
  field_simp

include hx hp in
theorem tangent : ⟪unit x,transport B u a x⟫ = 0 := by
  have h : ⟪unit x,unit x⟫ = 1 := by
    change ⟪(⟨_,unit_mem hx⟩ : Directions n).val,(⟨_,unit_mem hx⟩ : Directions n).val⟫ = _
    rw [real_inner_self_eq_norm_sq]
    have he := unit_mem hx
    rw [mem_sphere,dist_zero_right] at he
    simp [he]
  rw [real_inner_comm,transport,inner_sub_left,real_inner_smul_left,inner_add_left,h,
    q_eq B u a hx hp,add_comm,sub_self]

def frame (hx : x ≠ 0) (hp : 0 < regular u x) (a : Fin n) : Tangent ⟨_,unit_mem hx⟩ :=
  ⟨transport B u a x,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (tangent B u a hx hp)⟩

theorem orthonormal : Orthonormal ℝ (frame B u hx hp) := by
  refine orthonormal_iff_ite.mpr fun i j => ?_
  change ⟪transport B u i x,transport B u j x⟫ = _
  rw [transport,inner_sub_left,real_inner_smul_left,inner_add_left,tangent B u j hx hp,
    transport,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    inner_add_right,inner_add_right,GuanMa.Parallel.dot,GuanMa.Parallel.normal,
    perpendicular,q_eq B u i hx hp,show ⟪u.val,u.val⟫ = 1 by simp]
  ring

def H (g : Ambient n → ℝ) (v w x : Ambient n) := dd g x v w

def reduced (x : Ambient n) :=
  H B.s (direction B u a) (direction B u b) x -
    q B u a x * H B.s u.val (direction B u b) x -
    q B u b x * (H B.s u.val (direction B u a) x - q B u a x * H B.s u.val u.val x)

def shape (x : Ambient n) : Newton.Mat n := fun i j => ‖x‖ * reduced B u i j x

@[simp] theorem q_initial : q B u a u.val = 0 := by simp [q,GuanMa.Parallel.normal]

theorem H_initial (h : Hom B.s) :
    H B.s (direction B u a) (direction B u b) u.val = diag (B.radii u) a b := by
  rw [H,← h.form_eq (unit_ne u)]
  exact Spatial.principal_basis u B a b

theorem shape_initial (h : Hom B.s) : shape B u u.val = diag (B.radii u) := by
  funext i j
  simp [shape,reduced,H_initial B u i j h]

include hx in
theorem shape_entry (h : Hom B.s) :
    shape B u x a b = form B.s (unit x) (transport B u a x) (transport B u b x) := by
  have hn := inv_pos.mpr (norm_pos_iff.mpr hx)
  have he (v : Ambient n) : fderiv ℝ (fderiv ℝ B.s) x v x = 0 := h.zero_right hx v
  have hs := (h.c2 _ hx).isSymmSndFDerivAt (by simp) (direction B u a) u.val
  rw [h.form_eq (unit_ne (⟨_,unit_mem hx⟩ : Directions n))]
  simp [shape,reduced,H,dd,transport,Continuation.unit,h.fderiv₂_smul hx hn,h.radial_zero hx,he,hs,hx]
  ring

open Pinching Evolution

theorem principal [Nonempty (Fin n)] (h : Hom B.s) (hp : 0 < regular u x) :
    PrincipalMatrix (B.radii ⟨_,unit_mem hx⟩) (shape B u x) := by
  let w : Directions n := ⟨_,unit_mem hx⟩
  let e := basis B w
  let f := OrthonormalBasis.mk (orthonormal B u hx hp)
    ((orthonormal B u hx hp).linearIndependent.span_eq_top_of_card_eq_finrank
      (Module.finrank_eq_card_basis e.toBasis).symm).ge
  let P := principalFrame 1 (B.radii w) 0 0 0 0
  suffices Spectral P (shape B u x) from this.principal
  refine ⟨fun i j => ⟪e i,f j⟫,fun i j => ?_,fun i => ?_,fun i j => ?_⟩
  · have h₀ := e.sum_inner_mul_inner (f i) (f j)
    rw [f.inner_eq_ite] at h₀
    simpa only [real_inner_comm _ (f i)] using h₀
  · simpa only [sq,e.norm_eq_one,one_mul] using f.sum_sq_inner_left (e i)
  · change shape B u x i j = ∑ m, B.radii w m * ⟪e m,f i⟫ * ⟪e m,f j⟫
    rw [shape_entry B u i j hx h]
    simpa only [e,f,OrthonormalBasis.coe_mk] using!
      bilinear B w (frame B u hx hp i) (frame B u hx hp j)

end RadiiFlow.EvolutionTensor
