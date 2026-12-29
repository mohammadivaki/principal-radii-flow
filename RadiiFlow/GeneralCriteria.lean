module

public import RadiiFlow.GeneralSpeed

/-! # The two sufficient conditions in Remark 2.11 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.General

open Spherical.Newton Pinching
variable {n : ℕ} {F : Mat n → ℝ} {K q : ℝ} {r : Fin n → ℝ} {d : Functional n}

/-- The assumptions on the speed before imposing the quadratic estimate. -/
structure Elliptic (F : Mat n → ℝ) : Prop where
  pos : ∀ r, (∀ i, 0 < r i) → 0 < F (diag r)
  spectral : ∀ r M, PrincipalMatrix r M → (∀ i, 0 < r i) → F M = F (diag r)
  homogeneous : ∀ r, (∀ i, 0 < r i) → ∀ a : ℝ, 0 < a → F (a • diag r) = a * F (diag r)
  derivative : ∀ r, (∀ i, 0 < r i) → DifferentiableAt ℝ F (diag r) ∧
    ∃ d : Functional n, Monotone d ∧ ∀ M, fderiv ℝ F (diag r) M = d (diagonal M)

/-- Concavity of f⋆(x) = 1 / f(1/x) on the positive orthant. -/
def InverseConcave (F : Mat n → ℝ) : Prop :=
  ConcaveOn ℝ {x : Fin n → ℝ | ∀ i, 0 < x i} (fun x => (F (diag x⁻¹))⁻¹)

/-- Equivalently, the largest principal radius is at most K times the smallest. -/
def Pinched (K : ℝ) (r : Fin n → ℝ) : Prop := ∀ i j, r i ≤ K * r j

private theorem diag_smul (t : ℝ) (v : Fin n → ℝ) : diag (t • v) = t • diag v := by
  ext i j
  simp [diag,mul_ite]

private theorem diagonal_diag (v : Fin n → ℝ) : diagonal (diag v) = v := by
  ext i
  simp [Newton.diagonal,diag]

private theorem diag_derivative {v : ℝ → Fin n → ℝ} {a : Fin n → ℝ} {s : ℝ}
    (hv : HasDerivAt v a s) : HasDerivAt (fun t => diag (v t)) (diag a) s := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  by_cases e : i = j
  · simpa only [diag,ite_eq_left e] using hasDerivAt_pi.mp hv i
  · simp only [diag,ite_eq_right e]
    exact hasDerivAt_const _ _

theorem Elliptic.euler (hf : Elliptic F) (hr : ∀ i, 0 < r i)
    (he : ∀ M, fderiv ℝ F (diag r) M = d (diagonal M)) :
    d r = F (diag r) := by
  have hd := (hf.derivative r hr).1
  have hc := (hasDerivAt_id' (1:ℝ)).smul_const (diag r)
  rw [one_smul] at hc
  have hu := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hc (one_smul ℝ (diag r)).symm
  rw [he,diagonal_diag] at hu
  apply hu.unique
  refine (((hasDerivAt_id' (1:ℝ)).mul_const (F (diag r))).congr_deriv
    (one_mul _)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds zero_lt_one] with a ha using hf.homogeneous r hr a ha

/-- Monotonicity on the positive orthant follows by restricting the
spectral function to the segment joining the two diagonal matrices. -/
theorem Elliptic.monotone (hf : Elliptic F) {v : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hle : r ≤ v) : F (diag r) ≤ F (diag v) := by
  let L (s : ℝ) := r + s • (v - r)
  let g (s : ℝ) := F (diag (L s))
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) : ∃ a : ℝ, 0 ≤ a ∧ HasDerivAt g a s := by
    have hl (i) : 0 < L s i :=
      add_pos_of_pos_of_nonneg (hr i) (mul_nonneg hs.1 (sub_nonneg.mpr (hle i)))
    obtain ⟨h,d,hm,he⟩ := hf.derivative _ hl
    have hc : HasDerivAt L (v-r) s := by
      simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const (v-r)).const_add r)
    have ht := h.hasFDerivAt.comp_hasDerivAt s (diag_derivative hc)
    rw [he,diagonal_diag] at ht
    exact ⟨_,(map_zero d).symm.le.trans (hm (sub_nonneg.mpr hle)),ht⟩
  have hd' (s) (hs : s ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ g s := by
    obtain ⟨_,_,hdg⟩ := hd _ hs
    exact hdg.differentiableAt
  have hm : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun s hs => (hd' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd' s (interior_subset hs)).differentiableWithinAt)
    intro s hs
    obtain ⟨a,ha,hdg⟩ := hd _ (interior_subset hs)
    rwa [hdg.deriv]
  simpa [g,L] using hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- The upper bound for f follows by comparison with the round speed.
Euler's identity then yields the quadratic estimate at a pinched tuple. -/
theorem Elliptic.quadratic_of_pinching (hf : Elliptic F) (hn : 0 < n) (hK : 0 < K)
    (hr : ∀ i, 0 < r i) (hp : Pinched K r) (hm : Monotone d)
    (he : ∀ M, fderiv ℝ F (diag r) M = d (diagonal M)) :
    (K * F (diag 1))⁻¹ * F (diag r)^2 ≤ d (fun i => r i ^ 2) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ r ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hp₁ := hf.pos 1 (fun _ => one_pos)
  have hl : F (diag r) ≤ r i * F (diag 1) := by
    rw [← hf.homogeneous 1 (fun _ => one_pos) _ (hr i),← diag_smul]
    exact hf.monotone hr (fun j => by simpa using hi j (Finset.mem_univ _))
  have hi' : (r i / K) • r ≤ (fun j => r j ^ 2) := by
    intro j
    change r i / K * r j ≤ r j ^ 2
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hK).mpr (by rw [mul_comm]; exact hp i j)) (hr j).le
  have hu := hm hi'
  rw [map_smul,smul_eq_mul,hf.euler hr he] at hu
  apply le_trans _ hu
  rw [sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf.pos _ hr).le
  rw [inv_mul_eq_div,div_le_div_iff₀ (mul_pos hK hp₁) hK]
  calc
    _ ≤ r i * F (diag 1) * K := mul_le_mul_of_nonneg_right hl hK.le
    _ = _ := by ring


private theorem tangent {g : (Fin n → ℝ) → ℝ} {a : Fin n → ℝ} {m : ℝ}
    (hg : ConcaveOn ℝ {x : Fin n → ℝ | ∀ i, 0 < x i} g)
    (ha : ∀ i, 0 < a i)
    (hd : HasDerivAt (fun s : ℝ => g (a + s • (1-a))) m 0) :
    g 1 - g a ≤ m := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
    hd.hasDerivWithinAt
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [slope_def_field]
  rw [zero_smul,add_zero,sub_zero,le_div_iff₀ ht.1]
  have h1 : (1 : Fin n → ℝ) ∈ {x : Fin n → ℝ | ∀ i, 0 < x i} := fun _ => one_pos
  have hc := hg.2 ha h1
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [show (1-t) • a + t • (1:Fin n → ℝ) = a + t • (1-a) by module,
    smul_eq_mul,smul_eq_mul] at hc
  linarith only [hc]

private theorem inverse_segment (hr : ∀ i, 0 < r i) :
    HasDerivAt (fun s : ℝ => (r⁻¹ + s • (1-r⁻¹))⁻¹)
      (r - (fun i => r i ^ 2)) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have hi := hr i
  have hd : HasDerivAt (fun s : ℝ => (r i)⁻¹ + s * (1-(r i)⁻¹)) (1-(r i)⁻¹) 0 := by
    simpa only [one_mul] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (1-(r i)⁻¹)).const_add (r i)⁻¹)
  apply (hd.inv (by simp [hi.ne'])).congr_deriv
  simp only [zero_mul,add_zero,Pi.sub_apply]
  field_simp
  ring

/-- At x = 1/r the tangent hyperplane to f⋆ lies above its value at 1.
Euler's identity cancels the zeroth order term. -/
theorem Elliptic.quadratic_of_inverse_concave (hf : Elliptic F) (hc : InverseConcave F)
    (hr : ∀ i, 0 < r i) (he : ∀ M, fderiv ℝ F (diag r) M = d (diagonal M)) :
    (F (diag 1))⁻¹ * F (diag r)^2 ≤ d (fun i => r i ^ 2) := by
  let L (s : ℝ) := (r⁻¹ + s • (1-r⁻¹))⁻¹
  have hL : L 0 = r := by simp [L]
  have hd := (hf.derivative r hr).1.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (diag_derivative (v:=L) (inverse_segment hr)) (congrArg diag hL.symm)
  rw [he,diagonal_diag,map_sub,hf.euler hr he] at hd
  have hp := hf.pos r hr
  have hd' := hd.inv (by simp only [Function.comp_apply,hL]; exact hp.ne')
  have ht := tangent (g:=fun x => (F (diag x⁻¹))⁻¹) hc
    (a:=r⁻¹) (fun i => inv_pos.mpr (hr i)) hd'
  simp only [inv_one,inv_inv,Function.comp_apply,hL] at ht
  rw [le_div_iff₀ (sq_pos_of_pos hp),sub_mul,sq,inv_mul_cancel_left₀ hp.ne'] at ht
  linarith only [ht]

/-- Inverse concavity supplies a single positive constant on the entire
positive cone, so the estimate of Remark 2.11 applies directly. -/
theorem Elliptic.admissible_of_inverse_concave (hf : Elliptic F) (hc : InverseConcave F) :
    0 < (F (diag 1))⁻¹ ∧ Admissible F (F (diag 1))⁻¹ := by
  refine ⟨inv_pos.mpr (hf.pos 1 (fun _ => one_pos)),hf.pos,hf.spectral,hf.homogeneous,?_⟩
  intro r hr
  obtain ⟨hd,d,hm,he⟩ := hf.derivative _ hr
  exact ⟨hd,d,hm,hf.quadratic_of_inverse_concave hc hr he,he⟩

/-- Without any pinching assumption, monotonicity gives the estimate
with constant zero. This permits the use of the evolution identities
before the positive bound is applied at the contact point. -/
theorem Elliptic.admissible_zero (hf : Elliptic F) : Admissible F 0 := by
  refine ⟨hf.pos,hf.spectral,hf.homogeneous,?_⟩
  intro r hr
  obtain ⟨hd,d,hm,he⟩ := hf.derivative _ hr
  refine ⟨hd,d,hm,?_,he⟩
  rw [zero_mul,← map_zero d]
  exact hm (fun i => sq_nonneg _)

/-- The pinching estimate is required only at the given tuple. The
constant is uniform over all tuples with the same pinching constant. -/
theorem Elliptic.linearize_pinched (hf : Elliptic F) (hn : 0 < n) (hK : 0 < K)
    (hq : 0 < q) (hr : ∀ i, 0 < r i) (hp : Pinched K r) :
    let c := (K * F (diag 1))⁻¹
    0 < c ∧ ∃ L, Linearization F q 0 r L ∧ Linearization F q c r L := by
  intro c
  obtain ⟨hd,d,hm,he⟩ := hf.derivative _ hr
  have hc : 0 < c := inv_pos.mpr (mul_pos hK (hf.pos 1 (fun _ => one_pos)))
  have hp₀ := hf.pos r hr
  have heul := hf.euler hr he
  have hqf : 0 < q / F (diag r) := div_pos hq hp₀
  let L : Functional n := (q / F (diag r)) • d
  have hm' : Monotone L := fun _ _ h => mul_le_mul_of_nonneg_left (hm h) hqf.le
  have hL : Linearization F q c r L := by
    refine ⟨hm',?_,?_,?_⟩
    · change q / F (diag r) * d r = q
      rw [heul,div_mul_cancel₀ _ hp₀.ne']
    · have h := hf.quadratic_of_pinching hn hK hr hp hm he
      change c * F (diag r)^2 ≤ _ at h
      apply le_trans _ (mul_le_mul_of_nonneg_left h hqf.le)
      exact le_of_eq (by field_simp)
    · intro M A s hM h
      have h₁ := (hd.hasFDerivAt.comp_hasDerivAt_of_eq s h hM.symm).rpow_const (p:=q)
        (Or.inl (show F (M s) ≠ 0 by rw [hM]; exact hp₀.ne'))
      apply h₁.congr_deriv
      change _ = F (diag r)^q * (q / F (diag r) * d (diagonal A))
      simp only [Function.comp_apply,hM,he,Real.rpow_sub_one hp₀.ne']
      field_simp
  refine ⟨hc,L,⟨hm',hL.euler,?_,hL.diff⟩,hL⟩
  rw [mul_zero,zero_mul,← map_zero L]
  exact hm' (fun i => sq_nonneg _)

end RadiiFlow.Estimates.General

