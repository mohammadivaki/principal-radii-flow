module

public import RadiiFlow.GaussAlgebra

/-! # The lower support for the least principal radius -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Gauss

open Estimates Estimates.Least Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic

variable {n : ℕ} (B : WeakLimit.Support (Ambient n) n)
    (u : Directions n) (i a : Fin n) {ξ α : ℝ}

/-- At a minimum of the product of the least radius and a power of the
support function we test the least radius against ξ h^(−α). -/
def lower (α ξ : ℝ) (s : ℝ) := ξ * supportLine B u a s ^ (-α)

theorem lower_smooth (α ξ : ℝ) : ContDiffAt ℝ ∞ (lower B u a α ξ) 0 :=
  contDiffAt_const.mul ((support_smooth B u a).rpow_const_of_ne
    (by rw [support_zero]; exact (B.positive u).ne'))

theorem lower_jet (hx : ξ = B.s u.val ^ α * B.radii u i) :
    lower B u a α ξ 0 = B.radii u i ∧
    deriv (lower B u a α ξ) 0 =
      -α * B.radii u i * (deriv (supportLine B u a) 0 / B.s u.val) ∧
    twice (lower B u a α ξ) = B.radii u i *
      (α * (1-B.radii u a / B.s u.val) +
        α * (α+1) * (deriv (supportLine B u a) 0 / B.s u.val)^2) := by
  have hp : 0 < supportLine B u a 0 := by rw [support_zero]; exact B.positive u
  have ht := (support_jet B u a).power hp (-α)
  have he : ξ * supportLine B u a 0 ^ (-α) = B.radii u i := by
    rw [support_zero,hx,Real.rpow_neg (B.positive u).le,mul_comm (B.s u.val ^ α),
      mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos (B.positive u) α).ne',mul_one]
  refine ⟨he,?_,?_⟩
  · unfold lower
    rw [(ht.first.const_mul ξ).deriv,← mul_assoc,he]
    ring
  · have hd : deriv (lower B u a α ξ) =ᶠ[𝓝 (0:ℝ)]
        fun s => ξ * deriv (fun s => supportLine B u a s ^ (-α)) s := by
      filter_upwards [ht.diff] with s hs
      exact (hs.hasDerivAt.const_mul ξ).deriv
    rw [twice,hd.deriv_eq,(ht.second.const_mul ξ).deriv,← mul_assoc,he]
    ring

private theorem row_lower (hs : B.Strict) (ha : 1 ≤ α)
    (hx : ξ = B.s u.val ^ α * B.radii u i)
    (hl : ∀ v j, ξ ≤ B.s v.val ^ α * B.radii v j) :
    (α-1) * B.radii u i / B.radii u a + (1 - α * B.radii u i / B.s u.val)
      ≤ second B u i a / B.radii u a -
        (∑ j, (covariant B u i a j)^2 / B.radii u j) / B.radii u a := by
  have hm (t j) : lower B u a α ξ t ≤ B.radii (point B u a t) j := by
    rw [lower,supportLine,Real.rpow_neg (B.positive _).le,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (B.positive _) _)).mpr
      (by rw [mul_comm]; exact hl _ _)
  obtain ⟨hf,hd,hdd⟩ := lower_jet B u i a hx
  have hg (j) (hj : j ∉ cluster B u i) : B.radii u i < B.radii u j := by
    have h := hl u j
    rw [hx] at h
    exact lt_of_le_of_ne (le_of_mul_le_mul_left h (Real.rpow_pos_of_pos (B.positive u) _))
      (Ne.symm (mt (mem_cluster B u i j).mpr hj))
  have hz := null_gradient B u i a (lower_smooth B u a α ξ) hf hm
  have he := gap_inequality B u i a (lower_smooth B u a α ξ) hf hm
  rw [hdd] at he
  have hc := commutator B u i a
  change second B u i a - second B u a i = _ at hc
  have hi := (mem_cluster B u i i).mpr rfl
  have hr := remainder_row (r:=B.radii u) (w:=covariant B u i a) hi (hs u i)
    (show (0:ℝ) < 1 by norm_num) rfl
    (fun j hj hji => by rw [hz j hj,ite_eq_right hji.symm]) hg
  rw [one_mul,hz i hi,ite_eq_left rfl,hd,one_pow,mul_one] at hr
  let d := deriv (supportLine B u a) 0 / B.s u.val
  have hq : (-α * B.radii u i * d)^2 / B.radii u i = α^2 * B.radii u i * d^2 := by
    have := hs u i
    field_simp
  rw [hq] at hr
  have hn : 0 ≤ ∑ j ∈ (cluster B u i)ᶜ, (covariant B u i a j)^2 /
      (B.radii u j - B.radii u i) :=
    Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (hg j (Finset.mem_compl.mp hj)).le)
  have hq' := mul_nonneg (mul_nonneg (zero_le_one.trans ha) (hs u i).le) (sq_nonneg d)
  rw [← sub_div,le_div_iff₀ (hs u a),add_mul,div_mul_cancel₀ _ (hs u a).ne']
  unfold d at hr hq'
  simp only [div_eq_mul_inv] at he hr hq' hn ⊢
  linarith only [he,hr,hq',hn,hc]

/-- At the contact, the positive terms from the gaps between principal
radii compensate for the negative part of the Hessian of the determinant. -/
theorem contact_lower (hs : B.Strict) (ha : 1 ≤ α)
    (hx : ξ = B.s u.val ^ α * B.radii u i)
    (hl : ∀ v j, ξ ≤ B.s v.val ^ α * B.radii v j) :
    densityFirst n (B.radii u) (covariant B u i)^2 + (α-1) +
      (n:ℝ) * (1 - α * B.radii u i / B.s u.val) ≤
    densitySecond n (B.radii u) (covariant B u i) +
      linearRatio n (B.radii u) (second B u i) := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun a _ => row_lower B u i a hs ha hx hl)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_sub_distrib] at h
  have hw : α-1 ≤ ∑ j, (α-1)*B.radii u i/B.radii u j := by
    have hg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (α-1)*B.radii u i/B.radii u j :=
      fun j _ => div_nonneg (mul_nonneg (sub_nonneg.mpr ha) (hs u i).le) (hs u j).le
    simpa only [mul_div_cancel_right₀ _ (hs u i).ne'] using
      Finset.single_le_sum hg (Finset.mem_univ i)
  rw [top_second (hs u) (symmetric B u i),top_first (hs u)]
  linarith only [h,hw]

end RadiiFlow.Gauss

