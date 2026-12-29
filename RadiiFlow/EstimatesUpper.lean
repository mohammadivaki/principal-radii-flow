module

public import RadiiFlow.EstimatesNewton

/-! # The quotient in Lemma 2.10 -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace RadiiFlow.Estimates

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {p k ε T a b Q q C E I : ℝ} {n j : ℕ}

def upperTest (ε : ℝ) (S R₂ : ℝ × X → ℝ) (z : ℝ × X) :=
  S z / (1 - ε * R₂ z / 2)

/-- After (2.7), the drift term in (2.6) is nonpositive in the principal frame.
The vector g is the gradient of h, r the principal radii and w the diagonal of σₖⁱʲ. -/
theorem drift_nonpos {g w r : Fin n → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) :
    (∑ i, w i * (-(m * r i * g i)) * g i) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  rw [show w i * (-(m * r i * g i)) * g i = -(w i * m * r i * (g i)^2) by ring]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg (hw i) hm) (hr i)) (sq_nonneg _))

/-- The right hand side of (2.6). S = Θσₖ/h, D = 1 − ερ²/2,
G = ⟨∇h,∇log Θ⟩ and W = σₖⁱʲ rᵢᵐ rₘⱼ / σₖ. -/
def upperReaction (k p ε S D η R₂ h G W drift : ℝ) :=
  (drift + (1+k-p)*S^2 + (p-k-1)*η*S)/D +
    ε*S/D^2 * ((k+1)*h^2*S - η*R₂ + h*S*G - h*S*W)

def upperCoefficient (k p ε b C E : ℝ) :=
  |1+k-p| + |p-k-1| * E + ε*((k+1)*b^2 + b*C)

/-- Bound the reaction for χ ≥ 1 and retain the negative term from (2.5). -/
theorem upper_reaction_bound {S D η R₂ h G W drift σ : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (ha : 0 < a) (hC : 0 ≤ C)
    (hS : 0 < S) (hD : D ∈ Icc (1/2 : ℝ) 1) (hχ : 1 ≤ S/D)
    (hη : η ∈ Icc 0 E) (hR : 0 ≤ R₂) (hh : h ∈ Icc a b) (hG : G ≤ C)
    (hσ : 0 < σ) (hW : k*σ^(1/k) ≤ W) (hDr : drift ≤ 0) :
    upperReaction k p ε S D η R₂ h G W drift ≤
      (S/D)^2 * (upperCoefficient k p ε b C E - ε*a*k*σ^(1/k)) := by
  have hd : 0 < D := (by norm_num : (0:ℝ) < 1/2).trans_le hD.1
  have hd' : D ≤ S := (le_div_iff₀ hd).mp hχ |>.trans' (one_mul D).symm.le
  have h₁ : (1+k-p)*D ≤ |1+k-p| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hd.le).trans (mul_le_of_le_one_right
      (abs_nonneg _) hD.2)
  have he : 0 ≤ E := hη.1.trans hη.2
  have h₂ : (p-k-1)*η*D ≤ |p-k-1| * E*S :=
    mul_le_mul (mul_le_mul (le_abs_self _) hη.2 hη.1 (abs_nonneg _)) hd' hd.le (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.le.trans hh.1) hh.2 2)
    (show 0 ≤ k+1 by positivity)
  have h₄ : h*G ≤ b*C := (mul_le_mul_of_nonneg_left hG (ha.le.trans hh.1)).trans
    (mul_le_mul_of_nonneg_right hh.2 hC)
  have h₅ := mul_le_mul hh.1 hW (show 0 ≤ k*σ^(1/k) by positivity) (ha.le.trans hh.1)
  have h₆ : (k+1)*h^2 - h*W + h*G ≤ (k+1)*b^2 + b*C - a*k*σ^(1/k) := by
    linarith only [h₃,h₄,h₅]
  unfold upperReaction upperCoefficient
  field_simp
  linarith only [mul_nonpos_of_nonpos_of_nonneg hDr hd.le,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg S),mul_le_mul_of_nonneg_right h₂ hS.le,
    mul_le_mul_of_nonneg_left h₆ (show 0 ≤ ε*S^2 by positivity),
    mul_nonneg (show 0 ≤ ε*S by positivity) (mul_nonneg hη.1 hR)]

def upperBound (k p ε a b Q C E I : ℝ) :=
  max I (max 1 (2 * Q * (upperCoefficient k p ε b C E / (ε*a*k))^k))

/-- Lemma 2.10 with (2.6) as the local input. The inequalities involving q,Q
record the bounds on φh^(1-p). -/
theorem lemma_2_10 {r : ℝ × X → Fin n → ℝ} {S R₂ : ℝ × X → ℝ}
    (hj : 0 < j) (hjn : j ≤ n) (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hq : 0 < q) (hQ : 0 < Q)
    (hr : ∀ z ∈ slab X T, ∀ i, 0 < r z i)
    (hR : ∀ z ∈ slab X T, R₂ z ∈ Icc ε (1/ε))
    (hS : ∀ z ∈ slab X T, S z ∈ Icc (q*sigma j (r z)) (Q*sigma j (r z)))
    (hc : ContinuousOn (upperTest ε S R₂) (slab X T))
    (h₀ : ∀ x, upperTest ε S R₂ (0,x) ≤ I)
    (he : ∀ t ∈ Ioc 0 T, ∀ x, MaxAt (upperTest ε S R₂) t x →
      ∃ (d h η G drift : ℝ), Dt (upperTest ε S R₂) t x d ∧
        h ∈ Icc a b ∧ η ∈ Icc 0 E ∧ G ≤ C ∧ drift ≤ 0 ∧
        d ≤ upperReaction j p ε (S (t,x)) (1-ε*R₂ (t,x)/2) η (R₂ (t,x)) h G
          (linearRatio j (r (t,x)) (fun i => (r (t,x) i)^2)) drift) :
    ∀ z ∈ slab X T, sigma j (r z) ≤ upperBound j p ε a b Q C E I / q := by
  let k := (j:ℝ)
  let A := upperCoefficient k p ε b C E
  let B := upperBound k p ε a b Q C E I
  have hk : 0 < k := Nat.cast_pos.mpr hj
  have hA : 0 ≤ A := by unfold A upperCoefficient; positivity
  have hD (z) (hz : z ∈ slab X T) : 1-ε*R₂ z/2 ∈ Icc (1/2 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hR z hz
    constructor
    · linarith only [(le_div_iff₀ hε).mp hu]
    · linarith only [mul_pos hε (hε.trans_le hl)]
  have hs (z) (hz : z ∈ slab X T) : 0 < S z :=
    (mul_pos hq (sigma_pos hjn (hr z hz))).trans_le (hS z hz).1
  have htst : ∀ z ∈ slab X T, upperTest ε S R₂ z ≤ B := by
    apply upper_barrier hc (fun x => (h₀ x).trans (le_max_left _ _))
    intro t ht x hm hx
    have hz : (t,x) ∈ slab X T := ⟨⟨ht.1.le,ht.2⟩,mem_univ _⟩
    have hχ : 1 ≤ upperTest ε S R₂ (t,x) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hx.le)
    have hχ' : 2*Q*(A/(ε*a*k))^k < upperTest ε S R₂ (t,x) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
    have hd := hD _ hz
    have hσ := sigma_pos hjn (hr _ hz)
    have hratio : (A/(ε*a*k))^k < sigma j (r (t,x)) := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*Q by positivity)
      refine hχ'.trans_le ((div_le_iff₀ ((by norm_num : (0:ℝ) < 1/2).trans_le hd.1)).mpr ?_)
      have hh := mul_le_mul_of_nonneg_left hd.1 (show 0 ≤ Q*sigma j (r (t,x)) by positivity)
      linarith only [(hS _ hz).2,hh]
    have hneg : A - ε*a*k*sigma j (r (t,x))^(1/k) ≤ 0 := by
      rw [one_div, sub_nonpos,mul_comm (ε*a*k),← div_le_iff₀ (by positivity)]
      exact (Real.le_rpow_inv_iff_of_pos (by positivity) hσ.le hk).mpr hratio.le
    obtain ⟨d,h,η,G,drift,hd',hh,hη,hG,hdr,heq⟩ := he t ht x hm
    have hres := upper_reaction_bound (p:=p) hk hε ha hC (hs _ hz) hd hχ hη
      (hε.le.trans (hR _ hz).1) hh hG hσ (eq_2_5_ratio hj hjn (hr _ hz)) hdr
    exact ⟨d,hd',heq.trans (hres.trans
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg))⟩
  intro z hz
  rw [le_div_iff₀ hq,mul_comm]
  refine (hS z hz).1.trans (le_trans ?_ (htst z hz))
  exact le_div_self (hs z hz).le ((by norm_num : (0:ℝ) < 1/2).trans_le (hD z hz).1) (hD z hz).2

end RadiiFlow.Estimates
