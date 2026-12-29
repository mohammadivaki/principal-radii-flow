module

public import RadiiFlow.FirstProofContact

/-! # The bound at the maximum in the first proof of Lemma 2.7 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.FirstProof

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Least Parabolic
variable {n l : ℕ} {z : ℝ → Spherical.Space n} {t p c T : ℝ}
    {D : Set ℝ} {w : Spherical.Space n}

theorem principal_maximum (hn : 0 < n) (B : WeakLimit.Support (Ambient n) n)
    (x : UnitTangent n) (hb : B.s = Spatial.extSupport (z t)) (hs : B.Strict) :
    quotient z (t,x) ≤ quotient z (t,principalAxis x.val.1 B ⟨0,hn⟩) := by
  let u := x.val.1
  let i : Fin n := ⟨0,hn⟩
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  rw [principal_value x.val.1 B _ hb]
  unfold quotient
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (mul_pos (B.positive u) (hs u i))
  change B.s u.val * B.radii u i ≤ supp z t u * directionalRadius (z t) x
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (B.positive u).le
  obtain ⟨e,he'⟩ := B.principal u
  have hh := radius_unique (WeakLimit.hasRadius_ambient _ _ x.property (B.smooth _)) (he' x.val.2 x.property)
  rw [hb] at hh
  unfold directionalRadius
  rw [hh]
  have hn : ‖WeakLimit.tangent u x.val.2 x.property‖ = 1 := norm_eq_of_mem_sphere x.val.2
  calc
    B.radii u i = ∑ j, B.radii u i * ⟪e j, WeakLimit.tangent u x.val.2 x.property⟫^2 := by
      rw [← Finset.mul_sum,e.sum_sq_inner_right,hn,one_pow,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (B.ordered u (show i ≤ j from Nat.zero_le _)) (sq_nonneg _)

/-- Rotate into the principal frame at a space-time maximum. We can
choose a least principal axis without any simplicity assumption. -/
theorem maximum_contact (hk : l+1 ≤ n) (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hcond : ∀ x, c ≤ rootCoefficient (p + ((l+1:ℕ):ℝ) - 1) f x)
    (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p (Spherical.Space.S n f) D (supp z) (dens (l+1) z))
    (ht : t ∈ interior D) (ht₀ : 0 < t) (x : UnitTangent n)
    (hm : ∀ a ∈ slab (UnitTangent n) t, quotient z a ≤ quotient z (t,x)) :
    ∃ d : ℝ, 0 ≤ d ∧ CurvatureContact (l+1:ℕ) p c (supp z t x.val.1)
      (rate p (Spherical.Space.S n f x.val.1) (supp z t x.val.1) (dens (l+1) z t x.val.1))
      (eta (Spherical.Space.S n f) (supp z t) (dens (l+1) z t)) (quotient z (t,x)) d := by
  obtain ⟨B,hB,hb,hσ⟩ := support_at_time hf (interior_subset ht)
  let i : Fin n := ⟨0,(Nat.succ_pos l).trans_le hk⟩
  let y := principalAxis x.val.1 B i
  have hxy : quotient z (t,x) = quotient z (t,y) :=
    le_antisymm (principal_maximum _ B x hb hB) (hm (t,y) ⟨⟨ht₀.le,le_rfl⟩,mem_univ _⟩)
  rw [hxy] at hm ⊢
  have hs : MaxAt (quotient z) t y := fun v => hm (t,v) ⟨⟨ht₀.le,le_rfl⟩,mem_univ _⟩
  obtain ⟨d,hder,hc⟩ := contact x.val.1 B i l f hφ hcond hk hB hb hσ
    (hd.differentiableAt (isOpen_interior.mem_nhds ht)).hasDerivAt hf ht hs
  exact ⟨d,max_derivative ht₀ (fun s hst => hm (s,y) ⟨hst,mem_univ _⟩) hder,hc⟩

theorem upper_at_max {k h S η m d a q Q E : ℝ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (ha : 0 < a) (hq : 0 < q) (hc : 0 < c)
    (hh : a ≤ h) (hs : S ∈ Icc q Q) (hη : η ≤ E)
    (hm : 0 < m) (hd : 0 ≤ d) (he : CurvatureContact k p c h S η m d) :
    m ≤ ((p+k-3)*Q+2*E)/(q*a^2*c) := by
  have hS := hq.trans_le hs.1
  have h := curvature_reaction (zero_lt_one.trans_le hk) hp (ha.trans_le hh) hS he
  have hq₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul hs.1 (pow_le_pow_left₀ ha.le hh 2) (sq_nonneg _) hS.le) hc.le
  have hq₂ : (p+k-3)*S + 2*η ≤ (p+k-3)*Q + 2*E :=
    add_le_add (mul_le_mul_of_nonneg_left hs.2 (by linarith only [hp,hk]))
      (mul_le_mul_of_nonneg_left hη (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hm
  linarith only [h,hd,mul_le_mul_of_nonneg_right hq₁ (sq_nonneg m),
    mul_le_mul_of_nonneg_right hq₂ hm.le]

end RadiiFlow.Estimates.FirstProof
