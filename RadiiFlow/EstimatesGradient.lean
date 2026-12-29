module

public import RadiiFlow.Estimates

/-! # The gradient estimate in Lemma 2.5 -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace RadiiFlow.Estimates

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {T k p b C : ℝ} {h v : ℝ × X → ℝ}

/-- The auxiliary function ρ² − Ah², written with v = |∇ log h|. -/
def gradientTest (h v : ℝ × X → ℝ) (A : ℝ) (z : ℝ × X) :=
  h z ^ 2 * (1 + v z ^ 2 - A)

/-- The expression at contact in the frame with first vector in the gradient direction.
Here B is the first derivative of log φ, S is σₖ¹¹/σₖ, U is the trace of σₖⁱʲ/σₖ
and W is its contraction with the square of the normalized radii matrix. -/
def gradientReaction (k p v B S U W : ℝ) : ℝ :=
  (k+1) + (2-p) * v^2 + v * B - W + (1+v^2)*(k-1) -
    (1+v^2)*U + (1+v^2)*S*v^2

theorem gradient_reaction_le {u B S U W : ℝ} (hu : 0 ≤ u) (hB : B ≤ b)
    (hS : 0 ≤ S) (hW : S*(1+u^2)^2 ≤ W) :
    gradientReaction k p u B S U W ≤
      2*k + b*u - (p-k-1)*u^2 - (1+u^2)*U := by
  unfold gradientReaction
  linarith only [mul_le_mul_of_nonneg_right hB hu,hW,
    mul_nonneg hS (show 0 ≤ 1+u^2 by positivity)]

/-- Concavity of σₖ^(1/k) gives k ≤ U σₖ^(1/k). At p = k+1, the upper
bound in Lemma 2.4 gives σₖ(a) ≤ C for a = r/h. -/
theorem gradient_absorption {u B S U W σ : ℝ} (hk : 0 < k)
    (hC : 0 < C) (hu : 0 ≤ u) (hB : B ≤ b) (hS : 0 ≤ S)
    (hW : S*(1+u^2)^2 ≤ W) (hU : 0 ≤ U) (hσ : 0 < σ)
    (hconc : k ≤ U * σ ^ (1 / k))
    (hupper : p = k+1 → σ ≤ C)
    (he : 0 ≤ gradientReaction k p u B S U W) :
    (if p = k+1 then k / C ^ (1/k) else p-k-1)*u^2 ≤ 2*k + b*u := by
  have ha := he.trans (gradient_reaction_le hu hB hS hW)
  split_ifs with h
  · have huc : k / C ^ (1 / k) ≤ U :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hC _)).mpr <|
        hconc.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hσ.le (hupper h) (by positivity)) hU)
    rw [h] at ha
    linarith only [ha, hU,mul_le_mul_of_nonneg_right huc (sq_nonneg u)]
  · linarith only [ha, mul_nonneg (show 0 ≤ 1+u^2 by positivity) hU]

theorem quadratic_bound {u c : ℝ} (hu : 1 < u) (hc : 0 < c) (hk : 0 ≤ k)
    (he : c*u^2 ≤ 2*k + b*u) : u ≤ (2*k+b)/c := by
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans hu)
  linarith only [he, mul_nonneg hk (sub_nonneg.mpr hu.le)]

/-- Lemma 2.5 on an arbitrary compact time interval. The local input is the
evolution of ρ² − Ah² at contact, together with the diagonal matrix inequalities.
For p > k+1 the reaction gives the bound. At the endpoint the trace gives it. -/
theorem lemma_2_5 {V : ℝ} (hk : 0 < k) (hp : k + 1 ≤ p) (hC : 0 < C)
    (hv : ∀ z ∈ slab X T, 0 ≤ v z) (hc : ContinuousOn v (slab X T))
    (h₀ : ∀ x, v (0,x) ≤ V)
    (he : ∀ t ∈ Ioc 0 T, ∀ x, MaxAt v t x → 1 < v (t,x) →
      ∃ (d L M B S U W σ : ℝ),
        Dt (gradientTest h v (1+v (t,x)^2)) t x d ∧
        d = L + M * gradientReaction k p (v (t,x)) B S U W ∧
        L ≤ 0 ∧ 0 < M ∧ B ≤ b ∧ 0 ≤ S ∧ S*(1+v (t,x)^2)^2 ≤ W ∧
        0 ≤ U ∧ 0 < σ ∧ k ≤ U * σ ^ (1 / k) ∧ (p = k+1 → σ ≤ C)) :
    ∀ z ∈ slab X T, v z ≤ max 1 (max V
      ((2*k+b)/(if p = k+1 then k/C^(1/k) else p-k-1))) := by
  intro z hz
  obtain ⟨⟨t,x⟩,ht,hm⟩ := (slab_compact X T).exists_isMaxOn ⟨z,hz⟩ hc
  refine (hm hz).trans ?_
  rcases eq_or_lt_of_le (show 0 ≤ t from ht.1.1) with hzero | ht'
  · subst t
    exact (h₀ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_or_gt (v (t,x)) 1 with hsmall | hbig
  · exact hsmall.trans (le_max_left _ _)
  have hext : MaxAt v t x := fun y => hm (show (t,y) ∈ slab X T from ⟨ht.1,mem_univ _⟩)
  obtain ⟨d,L,M,B,S,U,W,σ,hd,hde,hL,hM,hB,hS,hW,hU,hσ,hconc,hupper⟩ :=
    he t ⟨ht',ht.1.2⟩ x hext hbig
  have hd' : 0 ≤ d := by
    refine max_derivative ht' ?_ hd
    intro s hs
    have hsx : (s,x) ∈ slab X T := ⟨⟨hs.1,hs.2.trans ht.1.2⟩,mem_univ _⟩
    have hsq := pow_le_pow_left₀ (hv _ hsx) (hm hsx) 2
    unfold gradientTest
    rw [sub_self,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr (add_le_add_right hsq _))
  have hr : 0 ≤ gradientReaction k p (v (t,x)) B S U W := by
    apply nonneg_of_mul_nonneg_right _ hM
    linarith only [hd',hde,hL]
  have ha := gradient_absorption hk hC (hv _ ht) hB hS hW hU hσ hconc hupper hr
  have hpos : 0 < (if p = k+1 then k/C^(1/k) else p-k-1) := by
    split_ifs with heq
    · positivity
    · linarith only [lt_of_le_of_ne hp (Ne.symm heq)]
  exact (quadratic_bound hbig hpos hk.le ha).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end RadiiFlow.Estimates
