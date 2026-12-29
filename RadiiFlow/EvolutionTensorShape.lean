module

public import RadiiFlow.EvolutionTensorFourth

/-! # Codazzi and the commutator in a principal frame -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}


variable (B u) (i j a b : Fin n)

def δ (i j : Fin n) : ℝ := if i = j then 1 else 0

def R := diag (B.radii u) a b

def rad (x : Ambient n) := H B.s u.val (direction B u a) x

def aux (x : Ambient n) := rad B u a x - q B u a x * H B.s u.val u.val x

theorem rad_c : ContDiffAt ℝ ∞ (rad B u a) u.val := H_smooth _ _ (B.smooth _)

theorem aux_c : ContDiffAt ℝ ∞ (aux B u a) u.val :=
  (rad_c B u a).sub ((q_c B u a).mul (H_smooth _ _ (B.smooth _)))

theorem reduced_c : ContDiffAt ℝ ∞ (reduced B u a b) u.val :=
  ((H_smooth _ _ (B.smooth _)).sub ((q_c B u a).mul (rad_c B u b))).sub
    ((q_c B u b).mul (aux_c B u a))

theorem shape_c : ContDiffAt ℝ ∞ (shape B u) u.val :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (norm_c u).mul (reduced_c B u i j)

theorem rad_zero (h : Hom B.s) : rad B u a u.val = 0 := h.zero_left (unit_ne u) _

theorem aux_zero (h : Hom B.s) : aux B u a u.val = 0 := by
  simp [aux,rad_zero B u a h]

theorem d_rad (h : Hom B.s) :
    d (rad B u a) u.val (direction B u i) = -R B u i a :=
  (h.d_radial (unit_ne u) _ _).trans (congrArg Neg.neg (H_initial B u i a h))

theorem d_aux (h : Hom B.s) :
    d (aux B u a) u.val (direction B u i) = -R B u i a := by
  have hh := H_smooth u.val u.val (B.smooth u)
  have hc := (q_c B u a).differentiableAt (by simp)
  have hd := hh.differentiableAt (by simp)
  unfold aux
  rw [d_sub _ ((rad_c B u a).differentiableAt (by simp)) (hc.fun_mul hd),
    d_mul _ hc hd,d_rad B u i a h,show H B.s u.val u.val u.val = 0 from h.zero_left (unit_ne u) _]
  simp

theorem d_reduced (h : Hom B.s) :
    d (reduced B u a b) u.val (direction B u i) =
    d (H B.s (direction B u a) (direction B u b)) u.val (direction B u i) := by
  have h₀ := (H_smooth (direction B u a) (direction B u b) (B.smooth u)).differentiableAt (by simp)
  have ha := (q_c B u a).differentiableAt (by simp)
  have hb := (q_c B u b).differentiableAt (by simp)
  have hr := (rad_c B u b).differentiableAt (by simp)
  have he := (aux_c B u a).differentiableAt (by simp)
  refine (d_sub _ (h₀.fun_sub (ha.fun_mul hr)) (hb.fun_mul he)).trans ?_
  rw [d_sub _ h₀ (ha.fun_mul hr),d_mul _ ha hr,d_mul _ hb he,rad_zero B u b h,aux_zero B u a h]
  simp

theorem d_shape (h : Hom B.s) :
    d (shape B u) u.val (direction B u i) a b =
    fderiv ℝ (fderiv ℝ (fderiv ℝ B.s)) u.val (direction B u i)
      (direction B u a) (direction B u b) := by
  rw [← d_entry _ ((shape_c B u).differentiableAt (by simp)) a b]
  refine (d_mul _ ((norm_c u).differentiableAt (by simp))
    ((reduced_c B u a b).differentiableAt (by simp))).trans ?_
  rw [d_norm,d_reduced B u i a b h,d_H _ _ _ (B.smooth u)]
  simp

theorem codazzi (h : Hom B.s) :
    d (shape B u) u.val (direction B u i) a b =
      d (shape B u) u.val (direction B u a) i b := by
  rw [d_shape B u i a b h,d_shape B u a i b h,
    ((B.smooth u).fderiv_right (m:=∞) (by simp)).isSymmSndFDerivAt (by simp)
      (direction B u i) (direction B u a)]

theorem symmetric (h : Hom B.s) :
    d (shape B u) u.val (direction B u i) a b =
      d (shape B u) u.val (direction B u i) b a := by
  rw [d_shape B u i a b h,d_shape B u i b a h]
  exact third_swap ((B.smooth u).of_le (by simp)) _ _ _

set_option maxHeartbeats 800000 in
theorem dd_shape (h : Hom B.s) :
    dd (shape B u) u.val (direction B u i) (direction B u j) a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ B.s))) u.val
        (direction B u i) (direction B u j) (direction B u a) (direction B u b)
      + δ i j * R B u a b
      + (δ a i * R B u j b + δ a j * R B u i b + δ b i * R B u j a + δ b j * R B u i a) / 2 := by
  have h₀ := H_smooth (direction B u a) (direction B u b) (B.smooth u)
  have ha := q_c B u a
  have hb := q_c B u b
  have hr := rad_c B u b
  have he := aux_c B u a
  have hr₀ : reduced B u a b u.val = R B u a b := by
    simp [reduced,H_initial B u a b h,R]
  have h₁ := dd_sub (direction B u i) (direction B u j) (h₀.sub (ha.mul hr)) (hb.mul he)
  rw [dd_sub _ _ h₀ (ha.mul hr),dd_mul _ _ ha hr,dd_mul _ _ hb he,
    rad_zero B u b h,aux_zero B u a h,d_rad B u i b h,d_rad B u j b h,
    d_aux B u i a h,d_aux B u j a h,dd_H _ _ _ _ (B.smooth u),
    q_initial,q_initial,d_q,d_q,d_q,d_q] at h₁
  rw [← dd_entry _ _ (shape_c B u) a b]
  refine (dd_mul _ _ (norm_c u) (reduced_c B u a b)).trans ?_
  rw [dd_norm,d_norm,d_norm,hr₀]
  change dd (reduced B u a b) u.val (direction B u i) (direction B u j) = _ at h₁
  rw [h₁,show ‖u.val‖ = 1 by simp]
  unfold δ
  ring

theorem commute (h : Hom B.s) :
    dd (shape B u) u.val (direction B u i) (direction B u j) a a =
      dd (shape B u) u.val (direction B u a) (direction B u a) i j +
        δ i j * B.radii u a - R B u i j := by
  rw [dd_shape B u i j a a h,dd_shape B u a a i j h,
    fourth_pairs (B.smooth u) (direction B u i) (direction B u j) (direction B u a)]
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [δ,R,diag,hi,hj,Ne.symm]
  ring

end RadiiFlow.EvolutionTensor
