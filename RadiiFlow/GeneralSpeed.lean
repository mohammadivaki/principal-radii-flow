module

public import RadiiFlow.EstimatesConstants

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.General

open Spherical.Newton Homotopy Pinching Evolution Parabolic Spatial
variable {n : ℕ} {F : Mat n → ℝ} {q p t c : ℝ} {D : Set ℝ}
  {φ : Profile n} {z : ℝ → Spherical.Space n} {w : Spherical.Space n}
  {B : ℝ → Body n}


abbrev Functional (n : ℕ) := (Fin n → ℝ) →L[ℝ] ℝ

/-- The assumptions on the positive elliptic function in Remark 2.11.
The derivative of the spectral function is given in a principal frame. -/
structure Admissible (F : Mat n → ℝ) (c : ℝ) : Prop where
  pos : ∀ r, (∀ i, 0 < r i) → 0 < F (diag r)
  spectral : ∀ r M, PrincipalMatrix r M → (∀ i, 0 < r i) → F M = F (diag r)
  homogeneous : ∀ r, (∀ i, 0 < r i) → ∀ a : ℝ, 0 < a → F (a • diag r) = a * F (diag r)
  derivative : ∀ r, (∀ i, 0 < r i) → DifferentiableAt ℝ F (diag r) ∧
    ∃ d : Functional n, Monotone d ∧ c * F (diag r)^2 ≤ d (fun i => r i ^ 2) ∧
    ∀ M, fderiv ℝ F (diag r) M = d (diagonal M)

/-- Linearization of log(Fᵠ), including the Euler and quadratic estimates. -/
structure Linearization (F : Mat n → ℝ) (q c : ℝ) (r : Fin n → ℝ) (L : Functional n) : Prop where
  mono : Monotone L
  euler : L r = q
  quadratic : q*c*F (diag r) ≤ L (fun i => r i ^ 2)
  diff : ∀ {M : ℝ → Mat n} {A : Mat n} {s : ℝ}, M s = diag r → HasDerivAt M A s →
    HasDerivAt (fun y => F (M y) ^ q) (F (diag r) ^ q * L (diagonal A)) s

theorem linearize (hF : Admissible F c) (hq : 0 < q) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ L, Linearization F q c r L := by
  obtain ⟨hd,d,hm,hq',he⟩ := hF.derivative r hr
  have hp := hF.pos r hr
  have heul : d r = F (diag r) := by
    have hc := (hasDerivAt_id' (1:ℝ)).smul_const (diag r)
    rw [one_smul] at hc
    have hu := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hc (one_smul ℝ (diag r)).symm
    rw [he,show diagonal (diag r) = r by ext; simp [Newton.diagonal,diag]] at hu
    apply hu.unique
    refine (((hasDerivAt_id' (1:ℝ)).mul_const (F (diag r))).congr_deriv
      (one_mul _)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds zero_lt_one] with a ha using hF.homogeneous r hr a ha
  have hqf : 0 < q / F (diag r) := by positivity
  refine ⟨(q / F (diag r)) • d,fun _ _ h => mul_le_mul_of_nonneg_left (hm h) hqf.le,?_,?_,?_⟩
  · change q / F (diag r) * d r = q
    rw [heul,div_mul_cancel₀ _ hp.ne']
  · apply le_trans _ (mul_le_mul_of_nonneg_left hq' hqf.le)
    exact le_of_eq (by field_simp)
  · intro M A s hM h
    have h₁ := (hd.hasFDerivAt.comp_hasDerivAt_of_eq s h hM.symm).rpow_const (p:=q)
      (Or.inl (show F (M s) ≠ 0 by rw [hM]; exact hp.ne'))
    apply h₁.congr_deriv
    change _ = F (diag r)^q * (q / F (diag r) * d (diagonal A))
    simp only [Function.comp_apply,hM,he, Real.rpow_sub_one hp.ne']
    field_simp

def density (F : Mat n → ℝ) (q : ℝ) (B : ℝ → Body n) (t : ℝ) (u : Directions n) :=
  F (diag ((B t).radii u)) ^ q

def entries (y : Spherical.Space n) (u : Directions n) (e : Basis u) : Mat n :=
  fun i j => form (extSupport y) u.val (dir u e i) (dir u e j)

variable (u : Directions n) (e : Basis u)

private theorem eval_time {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : E →L[ℝ] C(Directions n,Y)) {y : ℝ → E} {v : E}
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => L (y s) u) (L v u) t :=
  (ContinuousMap.evalCLM (M:=Y) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (L.hasFDerivAt.comp_hasDerivAt t hy)

theorem entries_time (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => entries (z s) u e) (entries w u e) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h₀ := eval_time u (E:=Spherical.Space n) (Y:=ℝ) (Spherical.Space.S n) hz
  have h₁ := (eval_time u (E:=Spherical.Space n) (Y:=Ambient n →L[ℝ] ℝ)
    (Spherical.Space.first n) hz).clm_apply (hasDerivAt_const _ u.val)
  have h₂ := ((eval_time u (E:=Spherical.Space n) (Y:=Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
    (Spherical.Space.second n) hz).clm_apply (hasDerivAt_const _ (dir u e j))).clm_apply
    (hasDerivAt_const _ (dir u e i))
  have h := h₂.add ((h₀.sub h₁).mul_const ⟪dir u e i,dir u e j⟫)
  simp only [map_zero,add_zero,Spherical.Space.first_apply,
    Spherical.Space.second_apply] at h
  simp only [entries,form,extSupport,extend_dir]
  exact h

end RadiiFlow.Estimates.General

