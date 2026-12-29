module

public import RadiiFlow.FirstProofMaximum

/-! # The first proof of Lemma 2.7 for a classical normalized solution -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ} {z : ℝ → Spherical.Space n} {p c : ℝ} {D : Set ℝ}

namespace FirstProof

/-- Apply the maximum principle to the largest eigenvalue of the inverse
form divided by h on each compact time interval. -/
theorem uniform_inverse {a q Q E : ℝ} (hk : l+1 ≤ n) (hp : 2 ≤ p)
    (ha : 0 < a) (hq : 0 < q) (hc : 0 < c)
    (f : Spherical.Space n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hcond : ∀ x, c ≤ rootCoefficient (p + ((l+1:ℕ):ℝ) - 1) f x)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hz : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p (Spherical.Space.S n f) D (supp z) (dens (l+1) z))
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, a ≤ supp z t u)
    (hs : ∀ t ∈ D, 0 ≤ t → ∀ u, rate p (Spherical.Space.S n f u) (supp z t u)
      (dens (l+1) z t u) ∈ Icc q Q)
    (hη : ∀ t ∈ D, 0 ≤ t → eta (Spherical.Space.S n f) (supp z t) (dens (l+1) z t) ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ D, 0 ≤ t → ∀ x, quotient z (t,x) ≤ C := by
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨r,hr,_⟩ := (hf _ h₀).1 u
  obtain ⟨x,_⟩ := product_principal hr ⟨0,(Nat.succ_pos l).trans_le hk⟩
  have hpQ (s) (hst : s ∈ D) (y) : 0 < quotient z (s,y) :=
    inv_pos.mpr (product_positive hf hst y)
  have hcQ : ContinuousOn (quotient z) (D ×ˢ univ) :=
    (product_continuous hz).inv₀ (fun x hx => (product_positive hf hx.1 x.2).ne')
  have hc₀ : Continuous (fun x => quotient z (0,x)) :=
    hcQ.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨h₀,mem_univ _⟩)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ x⟩ hc₀.continuousOn
  have hk₁ : 1 ≤ ((l+1:ℕ):ℝ) := by simp
  refine ⟨curvatureBound (l+1:ℕ) p a q Q c E (quotient z (0,y)),
    (hpQ _ h₀ y).trans_le (le_max_left _ _),?_⟩
  intro T hT hT₀ w
  have hsub := hD.ordConnected.out h₀ hT
  have hw : (T,w) ∈ slab (UnitTangent n) T := ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  obtain ⟨⟨t,v⟩,⟨ht,_⟩,hm⟩ := (slab_compact (UnitTangent n) T).exists_isMaxOn ⟨_,hw⟩
    (hcQ.mono (prod_mono_left hsub))
  refine (hm hw).trans ?_
  change t ∈ Icc 0 T at ht
  rcases ht.1.eq_or_lt with he | ht₀
  · subst t
    exact (hy (mem_univ v)).trans (le_max_left _ _)
  have hdt := hsub ht
  obtain ⟨d,hder,he⟩ := maximum_contact hk f hφ hcond hd hf (hi _ hdt ht₀) ht₀ v
    (fun s hst => hm ⟨⟨hst.1.1,hst.1.2.trans ht.2⟩,mem_univ _⟩)
  exact (upper_at_max hk₁ hp ha hq hc (hh t hdt ht₀.le _) (hs t hdt ht₀.le _)
    (hη t hdt ht₀.le) (hpQ t hdt v) hder he).trans (le_max_right _ _)

end FirstProof

/-- Lemma 2.7, first proof. The maximum of r¹¹/h gives an upper bound on
all principal curvatures. The upper bound on σₖ then gives the lower bound. -/
theorem classical_uniform_curvatures_first (hkn : l+1 ≤ n) (hp : ((l : ℝ)+1)+1 ≤ p)
    (f : Spherical.Space n) (hφ₀ : ∀ u, 0 < Spherical.Space.S n f u)
    (hroot : PositiveRoot (p + ((l+1:ℕ):ℝ) - 1) (Spherical.Space.S n f))
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p (Spherical.Space.S n f) D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) (Spherical.Space.S n f) p (supp z 0) =
      Entropy.mass (dω n) (Spherical.Space.S n f)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  have hq : 0 < p + ((l+1:ℕ):ℝ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) l]
  obtain ⟨c,hc₀,hcond⟩ := condition_2_3 f hq hφ₀ hroot
  obtain ⟨b,hb⟩ := gradient_bounded hφ₀
  have hφ₁ := gradient_to_log hφ₀ hb
  have hφ := (Spherical.Space.S n f).continuous
  obtain ⟨q,Q,hq,hs⟩ := uniform_rate hkn hp hφ hφ₀ hD h₀ hi hc hd hf hm
  obtain ⟨a,B,A,d,ha,hA,hh⟩ :=
    classical_uniform_support_density hkn hp hφ hφ₀ hφ₁ hD h₀ hi hc hd hf hm
  have hp' : 2 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hpath : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  obtain ⟨_,_,_,hη⟩ := Entropy.lemma_2_2 (Nat.succ_pos l) hkn hp' hφ hφ₀ hD h₀ hpath hf hm
  have hn := (Nat.succ_pos l).trans_le hkn
  obtain ⟨C,hC,hmax⟩ := FirstProof.uniform_inverse hkn hp' ha hq hc₀ f hφ₀ hcond hD h₀ hi hc hd hf
    (fun s hst ht u => (hh s hst ht u).1.1) hs (fun s hst ht => (hη s hst ht).2)
  obtain ⟨v⟩ := directions_nonempty n
  have hB := ha.trans_le ((hh _ h₀ le_rfl v).1.1.trans (hh _ h₀ le_rfl v).1.2)
  have hd' := hA.trans_le ((hh _ h₀ le_rfl v).2.1.trans (hh _ h₀ le_rfl v).2.2)
  let L := C*B
  have hL : 0 < L := mul_pos hC hB
  refine ⟨(((l+1:ℕ):ℝ)/n)*(L⁻¹)^(l+1-1)/d,L,by positivity,hL,?_⟩
  intro t ht ht₀ u r hr
  have hm' (i : Fin n) : (r i)⁻¹ ≤ L := by
    obtain ⟨x,hx⟩ := product_principal hr i
    have hu := hmax _ ht ht₀ x
    rw [FirstProof.quotient,hx,mul_inv_rev,← div_eq_mul_inv] at hu
    exact ((div_le_iff₀ (ha.trans_le (hh _ ht ht₀ u).1.1)).mp hu).trans
      (mul_le_mul_of_nonneg_left (hh _ ht ht₀ u).1.2 hC.le)
  have heq : sigma (l+1) r ≤ dens (l+1) z t u := by
    obtain ⟨R,hR,heR⟩ := (hf _ ht).1 u
    rw [← heR,sigma,sigma,← pk_perm (l+1) r (Tuple.sort r),← pk_perm (l+1) R (Tuple.sort R)]
    refine div_le_div_of_nonneg_right (pk_mono (l+1) (fun i => (hr.1 _).le) ?_) (by positivity)
    intro i
    simpa only [sub_self,add_zero] using hr.compare hR (fun w => by simp) i
  exact curvature_bounds (Nat.succ_pos l) hkn hL hd' hr.1 hm'
    (heq.trans (hh t ht ht₀ u).2.2)

end RadiiFlow.Estimates
