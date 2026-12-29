module

public import RadiiFlow.GeneralSpeed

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

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {k ε a b C Q I T : ℝ} {S R₂ f : ℝ × X → ℝ}

def limit (k p ε a b Q C I c : ℝ) :=
  max I (max 1 (2 * Q * (upperCoefficient k p ε b C 0 / (ε*a*k*c))^k))

/-- The factor c is the constant in the inequality for the first derivatives of f. -/
theorem bound (hk : 0 < k) (hc₀ : 0 < c) (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hQ : 0 < Q)
    (hf : ∀ z ∈ slab X T, 0 < f z)
    (hR : ∀ z ∈ slab X T, R₂ z ∈ Icc ε (1/ε))
    (hs : ∀ z ∈ slab X T, 0 < S z)
    (hS : ∀ z ∈ slab X T, S z ≤ Q*(f z)^k)
    (hc : ContinuousOn (upperTest ε S R₂) (slab X T))
    (h₀ : ∀ x, upperTest ε S R₂ (0,x) ≤ I)
    (he : ∀ t ∈ Ioc 0 T, ∀ x, MaxAt (upperTest ε S R₂) t x →
      ∃ (d h G drift W : ℝ), Dt (upperTest ε S R₂) t x d ∧
        h ∈ Icc a b ∧ G ≤ C ∧ drift ≤ 0 ∧ k*c*f (t,x) ≤ W ∧
        d ≤ upperReaction k p ε (S (t,x)) (1-ε*R₂ (t,x)/2) 0 (R₂ (t,x)) h G W drift) :
    ∀ z ∈ slab X T, S z ≤ limit k p ε a b Q C I c := by
  let A := upperCoefficient k p ε b C 0
  let B := limit k p ε a b Q C I c
  have hA : 0 ≤ A := by unfold A upperCoefficient; positivity
  have hD (z) (hz : z ∈ slab X T) : 1-ε*R₂ z/2 ∈ Icc (1/2 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hR z hz
    constructor
    · linarith only [(le_div_iff₀ hε).mp hu]
    · linarith only [mul_pos hε (hε.trans_le hl)]
  have htst : ∀ z ∈ slab X T, upperTest ε S R₂ z ≤ B := by
    apply upper_barrier hc (fun x => (h₀ x).trans (le_max_left _ _))
    intro t ht x hm hx
    have hz : (t,x) ∈ slab X T := ⟨⟨ht.1.le,ht.2⟩,mem_univ _⟩
    have hχ : 1 ≤ upperTest ε S R₂ (t,x) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hx.le)
    have hχ' : 2*Q*(A/(ε*a*k*c))^k < upperTest ε S R₂ (t,x) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
    have hd := hD _ hz
    have hσ := hf _ hz
    have hratio : (A/(ε*a*k*c))^k < f (t,x)^k := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*Q by positivity)
      refine hχ'.trans_le ((div_le_iff₀ ((by norm_num : (0:ℝ) < 1/2).trans_le hd.1)).mpr ?_)
      have hh := mul_le_mul_of_nonneg_left hd.1 (show 0 ≤ Q*(f (t,x))^k by positivity)
      linarith only [hS _ hz,hh]
    have hneg : A - ε*a*k*(c*f (t,x)) ≤ 0 := by
      rw [sub_nonpos,← mul_assoc,mul_comm (ε*a*k*c),← div_le_iff₀ (by positivity)]
      by_contra! h
      exact hratio.not_ge (Real.rpow_le_rpow hσ.le h.le hk.le)
    obtain ⟨d,h,G,drift,W,hd',hh,hG,hdr,hW,heq⟩ := he t ht x hm
    have hp : 0 < c*f (t,x) := mul_pos hc₀ hσ
    have hW' : k * ((c*f (t,x))^k)^(1/k) ≤ W := by
      rw [one_div,Real.rpow_rpow_inv hp.le hk.ne',← mul_assoc]
      exact hW
    have hres := upper_reaction_bound (p:=p) hk hε ha hC (hs _ hz) hd hχ
      (show (0:ℝ) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩) (hε.le.trans (hR _ hz).1) hh hG
      (Real.rpow_pos_of_pos hp k) hW' hdr
    rw [one_div,Real.rpow_rpow_inv hp.le hk.ne'] at hres
    exact ⟨d,hd',heq.trans (hres.trans
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg))⟩
  intro z hz
  refine le_trans ?_ (htst z hz)
  exact le_div_self (hs z hz).le ((by norm_num : (0:ℝ) < 1/2).trans_le (hD z hz).1) (hD z hz).2

end RadiiFlow.Estimates.General
