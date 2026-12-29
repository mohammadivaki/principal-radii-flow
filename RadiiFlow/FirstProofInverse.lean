module

public import RadiiFlow.EstimatesComplete

/-! # The maximum of the inverse form divided by the support function -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.FirstProof

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Pinching Least
variable {n l : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i a : Fin n) {m : ℝ}

def along (s : ℝ) : Inverse.Sq n := Matrix.of (pathMatrix B u a s)

theorem along_zero : along u B a 0 = Matrix.diagonal (B.radii u) := by
  ext i j
  rw [along,path_initial,Matrix.of_apply,Matrix.diagonal_apply]
  rfl

theorem along_smooth : Inverse.SmoothAt (along u B a) := fun j k => entry_smooth B u a j k

theorem along_first (j k : Fin n) :
    Inverse.first (along u B a) j k = covariant B u a j k :=
  (entry_deriv B u a j k).deriv

theorem along_inverse_second (hs : B.Strict) :
    Inverse.second (along u B a)⁻¹ i i =
      (2 * ∑ j, (covariant B u i a j)^2 / B.radii u j - second B u a i) /
        (B.radii u i)^2 := by
  have he (j k) : Inverse.first (along u B a) j k = Inverse.first (along u B a) k j := by
    rw [along_first,along_first,symmetric]
  rw [Inverse.second_inv (along_smooth u B a) (hs u) (along_zero u B a) he]
  have h (j) : Inverse.first (along u B a) i j = covariant B u i a j := by
    rw [along_first,interchange]
  simp only [h]
  rfl

/-- Each diagonal entry of the inverse form in a parallel orthonormal
frame is a convex combination of the principal curvatures. -/
theorem inverse_le (hs : B.Strict) (s : ℝ) {c : ℝ}
    (hm : ∀ j, (B.radii (point B u a s) j)⁻¹ ≤ c) :
    (along u B a s)⁻¹ i i ≤ c := by
  let r := B.radii (point B u a s)
  let P := principalFrame 1 r 0 0 0 0
  obtain ⟨C,hC,_,he⟩ := spectral B u a s (P:=P) rfl
  let R : Inverse.Sq n := Matrix.of fun i j => C j i
  let U : Inverse.Sq n := Matrix.of C
  have hu : R * U = 1 := by
    ext j k
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact hC j k
  have hA : along u B a s = R * Matrix.diagonal r * U := by
    ext j k
    rw [Matrix.mul_apply,along,Matrix.of_apply,he]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Matrix.mul_diagonal,mul_comm (R j p)]
      rfl
  have hD : Matrix.diagonal r * Matrix.diagonal r⁻¹ = (1:Inverse.Sq n) := by
    rw [Matrix.diagonal_mul_diagonal]
    have hr (j) : 0 < r j := hs _ _
    simpa only [Pi.inv_apply,mul_inv_cancel₀ (hr _).ne'] using
      (Matrix.diagonal_one (n:=Fin n) (α:=ℝ))
  have hi : (along u B a s)⁻¹ = R * Matrix.diagonal r⁻¹ * U := by
    apply Matrix.inv_eq_right_inv
    rw [hA,← mul_assoc,← mul_assoc,mul_assoc _ U R,mul_eq_one_comm.mp hu,mul_one,
      mul_assoc R,hD,mul_one,hu]
  rw [hi,Matrix.mul_apply]
  have hn := hC i i
  rw [ite_eq_left rfl] at hn
  calc
    _ ≤ ∑ j, c * (C j i * C j i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.mul_diagonal,mul_comm (R i j),mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm j) (mul_self_nonneg _)
    _ = c := by rw [← Finset.mul_sum,hn,mul_one]

/-- At the maximum m of r¹¹/h, the function mh−r¹¹ has a minimum.
Its second derivative gives the sign of the diffusion term in the first
proof of Lemma 2.7. -/
theorem inverse_row (hs : B.Strict)
    (hm : ∀ v j, (B.s v.val * B.radii v j)⁻¹ ≤ m)
    (he : m = (B.s u.val * B.radii u i)⁻¹) :
    2 * (∑ j, (covariant B u i a j)^2 / B.radii u j) +
      (1-B.radii u i/B.s u.val) * B.radii u a ≤ second B u i a := by
  have hh := B.positive u
  have hr := hs u i
  have hq := jet_of_smooth (support_smooth B u a)
  have hc := Inverse.inv_smooth (along_smooth u B a) (Inverse.det_ne (hs u) (along_zero u B a))
  have hd := (hq.scale m).sub (jet_of_smooth (hc i i))
  have hi : m * B.s u.val - (B.radii u i)⁻¹ = 0 := by rw [he]; field_simp; ring
  rw [support_zero,Inverse.inv_zero (hs u) (along_zero u B a),Matrix.diagonal_apply_eq,
    Pi.inv_apply,hi] at hd
  have hmin (s) : 0 ≤ m * supportLine B u a s - (along u B a)⁻¹ s i i := by
    apply sub_nonneg.mpr
    apply inverse_le u B i a hs
    intro j
    rw [supportLine,← div_le_iff₀ (B.positive _),div_eq_mul_inv,← mul_inv_rev]
    exact hm _ _
  have hx := (hd.minimum hmin).2
  change 0 ≤ m * twice (supportLine B u a) - Inverse.second (along u B a)⁻¹ i i at hx
  have h₂ : twice (supportLine B u a) = B.radii u a - B.s u.val := by
    rw [twice,(support_jet B u a).second.deriv,support_zero,mul_sub,mul_div_cancel₀ _ hh.ne',mul_one]
  rw [he,h₂,along_inverse_second u B i a hs] at hx
  have hcomm := commutator B u i a
  change second B u i a - second B u a i = _ at hcomm
  field_simp at hx ⊢
  linarith only [hx,congrArg (fun y => y * B.s u.val) hcomm]

theorem inverse_contraction (hk : l+1 ≤ n) (hs : B.Strict)
    (hm : ∀ v j, (B.s v.val * B.radii v j)⁻¹ ≤ m)
    (he : m = (B.s u.val * B.radii u i)⁻¹) :
    densityFirst (l+1) (B.radii u) (correction (B.radii u) (covariant B u i)) +
      (1-B.radii u i/B.s u.val)*((l+1:ℕ):ℝ) ≤
      linearRatio (l+1) (B.radii u) (second B u i) := by
  let r := B.radii u
  let v := Newton.diagonal (correction r (covariant B u i))
  have hw : v + (1 - r i/B.s u.val) • r ≤ second B u i := by
    intro a
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,v,Newton.diagonal,correction,diag,ite_true]
    exact inverse_row u B i a hs hm he
  have h := linearRatio_mono hk (hs u) hw
  have hlin (x y) : linearRatio (l+1) r (x+y) = linearRatio (l+1) r x + linearRatio (l+1) r y := by
    simp only [linearRatio,map_add,add_div]
  rw [hlin,linearRatio_mul,normalized_euler hk (hs u)] at h
  exact h

end RadiiFlow.Estimates.FirstProof
