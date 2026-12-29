module

public import RadiiFlow.EstimatesStandalone
public import RadiiFlow.UniformBounds

/-! # The nonhomogeneous tests for arbitrary p and arbitrary initial moment -/

@[expose] public section
noncomputable section

open Set
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Parabolic
variable {n k : ℕ} {z : ℝ → Spherical.Space n} {p a b ε : ℝ} {D : Set ℝ}
    {φ : Ambient n → ℝ}

private theorem smooth_weight (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val) :
    ∃ M, LogGradient (fun u : Sphere n => φ u.val) M := by
  obtain ⟨f,hf⟩ := datum_lift hφ
  have hp (u) : 0 < Spherical.Space.S n f u := by rw [hf]; exact hφ₀ u
  obtain ⟨M,hM⟩ := gradient_bounded hp
  have hl := gradient_to_log hp hM
  rw [hf] at hl
  exact ⟨M,hl⟩

/-- Lemma 2.9. Only bounds on the support are required. -/
theorem lemma_2_9_full (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn k p (fun u => φ u.val) D (supp z) (dens k z))
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ D, 0 ≤ t → ∀ u, c ≤ dens k z t u := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨M,hM⟩ := smooth_weight hφ hφ₀
  exact classical_lower_no_moment hkn hφ.cont hφ₀ hM hD h₀ hi hc hd hf ha hh

/-- Lemma 2.10. The argument works also at ε = 1. -/
theorem lemma_2_10_full (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn k p (fun u => φ u.val) D (supp z) (dens k z))
    (hε : 0 < ε) (hr : ∀ t ∈ D, 0 ≤ t → ∀ u, distanceSq z (t,u) ∈ Icc ε (1/ε)) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ D, 0 ≤ t → ∀ u, dens k z t u ≤ d := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨M,hM⟩ := smooth_weight hφ hφ₀
  obtain ⟨d,h⟩ := classical_upper_no_moment hkn hφ.cont hφ₀ hM hD h₀ hi hc hd hf hε hr
  obtain ⟨u⟩ := directions_nonempty n
  exact ⟨d,((hf 0 h₀).1.pos hkn u).trans_le (h _ h₀ le_rfl u),h⟩

/-- Remark 2.8(2). Under (2.3) a positive lower bound and an upper
bound for h and σₖ suffice for the principal curvature bounds. -/
theorem remark_2_8_2 {l : ℕ} {A d : ℝ} {φ : Profile n} (hk : l+1 ≤ n) (hp : 2 ≤ p)
    (f : Spherical.Space n) (he : ⇑(Spherical.Space.S n f) = φ)
    (hφ₀ : ∀ u, 0 < φ u) (hroot : PositiveRoot (p + ((l+1:ℕ):ℝ) - 1) φ)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    (hA : 0 < A) (hσ : ∀ t ∈ D, 0 ≤ t → ∀ u, dens (l+1) z t u ∈ Icc A d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  subst φ
  have hφ := (Spherical.Space.S n f).continuous
  have hlo := fun t ht ht₀ u => (hσ t ht ht₀ u).1
  have hhi := fun t ht ht₀ u => (hσ t ht ht₀ u).2
  obtain ⟨v⟩ := directions_nonempty n
  have hab := (hh _ h₀ le_rfl v).1.trans (hh _ h₀ le_rfl v).2
  have hb := ha.trans_le hab
  have hd' := hA.trans_le ((hlo _ h₀ le_rfl v).trans (hhi _ h₀ le_rfl v))
  obtain ⟨q,Q,hq,_,hw⟩ := weight_bounds (1-p) ha hab hφ hφ₀
  obtain ⟨_,_,_,_,hη⟩ := eta_from_bounds hk hφ hφ₀ hf ha hb hh
  have he : 0 < p + ((l+1:ℕ):ℝ) - 1 := by linarith [Nat.cast_nonneg (α:=ℝ) (l+1)]
  obtain ⟨c,hc₀,hcond⟩ := condition_2_3 f he hφ₀ hroot
  have hn := (Nat.succ_pos l).trans_le hk
  obtain ⟨δ,hδ,hl⟩ := uniform_product (Q:=Q*d) hn hp ha (mul_pos hq hA) hc₀ hD h₀ hi hc hf
    (fun s hst ht u => (hh s hst ht u).1)
    (fun s hst ht u => by
      obtain ⟨hw₁,hw₂⟩ := hw _ _ (hh s hst ht u)
      exact ⟨mul_le_mul hw₁ (hlo s hst ht u) hA.le (hq.le.trans hw₁),
        mul_le_mul hw₂ (hhi s hst ht u) (hA.le.trans (hlo s hst ht u)) (hq.le.trans (hw₁.trans hw₂))⟩)
    (fun s hst ht => (hη s hst ht).2) (lower_support_evolution hk f hφ₀ hcond hd hf)
  let L := b/δ
  have hL : 0 < L := div_pos hb hδ
  refine ⟨(((l+1:ℕ):ℝ)/n)*(L⁻¹)^(l+1-1)/d,L,by positivity,hL,?_⟩
  intro t ht ht₀ u r hr
  have hm' (i : Fin n) : (r i)⁻¹ ≤ L := by
    obtain ⟨x,hx⟩ := product_principal hr i
    have hu := (hl _ ht ht₀ x).trans_eq hx
    have hi' := hu.trans (mul_le_mul_of_nonneg_right (hh _ ht ht₀ u).2 (hr.1 i).le)
    rw [show L = b/δ by rfl,le_div_iff₀ hδ,inv_mul_eq_div]
    exact (div_le_iff₀ (hr.1 i)).mpr hi'
  have heq : sigma (l+1) r ≤ dens (l+1) z t u := by
    obtain ⟨R,hR,heR⟩ := (hf _ ht).1 u
    rw [← heR,sigma,sigma,← pk_perm (l+1) r (Tuple.sort r),← pk_perm (l+1) R (Tuple.sort R)]
    refine div_le_div_of_nonneg_right (pk_mono (l+1) (fun i => (hr.1 _).le) ?_) (by positivity)
    intro i
    simpa only [sub_self,add_zero] using hr.compare hR (fun w => by simp) i
  exact curvature_bounds (Nat.succ_pos l) hk hL hd' hr.1 hm' (heq.trans (hhi t ht ht₀ u))

end RadiiFlow.Estimates
