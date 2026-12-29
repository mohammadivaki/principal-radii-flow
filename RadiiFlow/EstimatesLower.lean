module

public import RadiiFlow.Estimates

/-! # The lower speed estimate for all p, Lemma 2.9 -/

@[expose] public section
noncomputable section

open Set Filter Topology Real

namespace RadiiFlow.Estimates

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {p k T a b r R e C A B I : ℝ}

/-- The field R₂ is the squared distance to the origin and V = Θσₖ. -/
def lowerTest (A : ℝ) (V R₂ : ℝ × X → ℝ) (z : ℝ × X) :=
  log (V z) - A * R₂ z / 2

def lowerWeight (p k r : ℝ) := (|2+k-p| + 1)/r

def lowerLoss (p k a b A C : ℝ) := 1 + |2-p|/a + A*((k+1)*b+C)

/-- At a spatial minimum of χ, collect in N the nonnegative diffusion, gradient,
trace and squared radius terms. D = ⟨∇h,∇log Θ⟩. -/
def lowerReaction (p k A h η V ρ₂ N D : ℝ) :=
  N + (2-p) * V/h - (2+k-p)*η - A*(k+1)*h*V + A*η*ρ₂ - A*V*D

theorem lower_reaction_bound {h η V ρ₂ N D : ℝ}
    (hk : 0 < k) (ha : 0 < a) (ha' : a ≤ h) (hb : h ≤ b)
    (hη : 0 < η) (hV : 0 < V) (hN : 0 ≤ N) (hD : D ≤ C)
    (hA : 0 < A) (hAρ : 1 + (2+k-p) ≤ A*ρ₂) :
    η - lowerLoss p k a b A C * V ≤ lowerReaction p k A h η V ρ₂ N D := by
  have hh := ha.trans_le ha'
  have hu : -( |2-p|/a ) ≤ (2-p)/h := by
    rw [← neg_div]
    refine le_trans ?_ (div_le_div_of_nonneg_right (neg_abs_le _) hh.le)
    rw [neg_div,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (abs_nonneg _) ha ha')
  have hp := mul_le_mul_of_nonneg_right hu hV.le
  rw [div_mul_eq_mul_div] at hp
  unfold lowerLoss lowerReaction
  linarith only [hp,hV,hN,mul_le_mul_of_nonneg_right hAρ hη.le,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ A*(k+1)*V by positivity),
    mul_le_mul_of_nonneg_left hD (show 0 ≤ A*V by positivity)]

/-- Lemma 2.9. Only a lower bound for η enters the minimum argument.
The choice of A leaves a strictly positive margin in the reaction term. -/
theorem lemma_2_9 {V R₂ : ℝ × X → ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hr : 0 < r) (hC : 0 ≤ C)
    (hV : ∀ z ∈ slab X T, 0 < V z) (hR : ∀ z ∈ slab X T, R₂ z ∈ Icc r R)
    (hc : ContinuousOn (lowerTest (lowerWeight p k r) V R₂) (slab X T))
    (h₀ : ∀ x, I ≤ lowerTest (lowerWeight p k r) V R₂ (0,x))
    (heq : ∀ t ∈ Ioc 0 T, ∀ x, MinAt (lowerTest (lowerWeight p k r) V R₂) t x →
      ∃ (d h η N D : ℝ), Dt (lowerTest (lowerWeight p k r) V R₂) t x d ∧
        h ∈ Icc a b ∧ e ≤ η ∧ 0 ≤ N ∧ D ≤ C ∧
        d = lowerReaction p k (lowerWeight p k r) h η (V (t,x)) (R₂ (t,x)) N D) :
    ∀ z ∈ slab X T, exp (min I (log (e/lowerLoss p k a b (lowerWeight p k r) C)
      - lowerWeight p k r * R / 2)) ≤ V z := by
  let A := lowerWeight p k r
  let B := lowerLoss p k a b A C
  have hA : 0 < A := by unfold A lowerWeight; positivity
  have hB : 0 < B := by unfold B lowerLoss; positivity
  have hχ : ∀ z ∈ slab X T, min I (log (e/B) - A*R/2) ≤ lowerTest A V R₂ z := by
    apply lower_barrier hc (fun x => (min_le_left _ _).trans (h₀ x))
    intro t ht x hm hx
    obtain ⟨d,h,η,N,D,hd,hh,hη,hN,hD,hde⟩ := heq t ht x hm
    have hz : (t,x) ∈ slab X T := ⟨⟨ht.1.le,ht.2⟩,mem_univ _⟩
    obtain ⟨hr',hR'⟩ := hR _ hz
    have hV' := hV _ hz
    have hAρ : 1+(2+k-p) ≤ A*R₂ (t,x) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hr' hA.le)
      unfold A lowerWeight
      rw [div_mul_cancel₀ _ hr.ne']
      linarith only [le_abs_self (2+k-p)]
    have hsmall : V (t,x) < e/B := by
      apply (log_lt_log_iff hV' (div_pos he hB)).mp
      have := hx.trans_le (min_le_right _ _)
      unfold lowerTest at this
      linarith only [this,mul_le_mul_of_nonneg_left hR' hA.le]
    have hrx := lower_reaction_bound hk ha hh.1 hh.2 (he.trans_le hη)
      hV' hN hD hA hAρ
    refine ⟨d,hd,?_⟩
    change d = lowerReaction p k A h η (V (t,x)) (R₂ (t,x)) N D at hde
    rw [hde]
    exact le_trans (sub_nonneg.mpr (by rw [mul_comm]; exact ((lt_div_iff₀ hB).mp hsmall).le.trans hη)) hrx
  intro z hz
  have hv := hV _ hz
  have hr' := hr.trans_le (hR _ hz).1
  rw [← exp_log hv, exp_le_exp]
  exact (hχ z hz).trans (sub_le_self _ (by positivity))

theorem density_lower {V Θ σ : ℝ} (hI : 0 < I)
    (hΘ : 0 < Θ) (hΘB : Θ ≤ B) (hv : I ≤ V) (he : V = Θ*σ) : I/B ≤ σ := by
  have h := hv.trans_eq he
  exact le_trans (div_le_div_of_nonneg_left hI.le hΘ hΘB)
    ((div_le_iff₀ hΘ).mpr (by rwa [mul_comm]))

end RadiiFlow.Estimates
