module

public import RadiiFlow.GaussMaximum

/-! # Uniform curvature estimates for Theorem 1.2 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Gauss

open Estimates Estimates.Least Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic

variable {n : ℕ} {z : ℝ → Spherical.Space n} {t p ξ α : ℝ}
    {D : Set ℝ} {φ : Profile n}

private theorem support_continuous :
    Continuous (fun w : Spherical.Space n × UnitTangent n =>
      Spherical.Space.S n w.1 w.2.val.1) := by
  have hu : Continuous (fun w : Spherical.Space n × UnitTangent n => w.2.val.1) :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  exact ((Spherical.Space.S n).continuous.comp continuous_fst).eval hu

private theorem test_continuous (hc : ContinuousOn z D)
    (hf : NormalizedOn n p φ D (supp z) (dens n z)) :
    ContinuousOn (test z α) (D ×ˢ univ) := by
  have hx' : ContinuousOn (fun a : ℝ × UnitTangent n => z a.1) (D ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hx : ContinuousOn (fun a : ℝ × UnitTangent n => (z a.1,a.2)) (D ×ˢ univ) :=
    hx'.prodMk continuous_snd.continuousOn
  have hh := support_continuous.comp_continuousOn hx
  have hr := directionalRadius_continuous.comp_continuousOn hx
  have h := hh.rpow_const (p:=α) (fun x hy => Or.inl (((hf x.1 hy.1).2 x.2.val.1).1.ne'))
  exact h.mul hr

private theorem test_principal {u : Sphere n} {r : Fin n → ℝ}
    (hr : PrincipalRadii (supp z t) u r) (i : Fin n) (α : ℝ) :
    ∃ x : UnitTangent n, test z α (t,x) = supp z t u ^ α * r i := by
  obtain ⟨_,e,he⟩ := hr
  let v : Sphere n := ⟨(e i).val,by rw [Metric.mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val,v.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).property
  have hv : tangentVector u v ho = e i := rfl
  have h := he v ho
  simp only [hv,OrthonormalBasis.inner_eq_ite] at h
  have h' := WeakLimit.hasRadius_ambient u v ho (Spherical.Space.smooth (z t) u)
  simp only [extend_dir] at h'
  refine ⟨⟨(u,v),ho⟩,congrArg (supp z t u ^ α * ·) ?_⟩
  simpa [directionalRadius] using radius_unique h' h

private theorem at_minimum (hn : 0 < n) (hp : 2 ≤ p) (hα : 1 ≤ α)
    (f : Spherical.Space n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (ha : ∀ x, 1 + (relativeFirst f x)^2 - relativeSecond f x ≤ α)
    (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn n p (Spherical.Space.S n f) D (supp z) (dens n z))
    (ht : t ∈ interior D) (ht₀ : 0 < t) (x : UnitTangent n)
    (hx : test z α (t,x) = ξ) (hm : ∀ a ∈ slab (UnitTangent n) t, ξ ≤ test z α a) :
    ∃ u r, 0 < r ∧ ξ = supp z t u ^ α * r ∧
      let S := rate p (Spherical.Space.S n f u) (supp z t u) (dens n z t u)
      let E := eta (Spherical.Space.S n f) (supp z t) (dens n z t)
      S * supp z t u ≤ ((p-2+α*n)*S + (α+1)*E)*r := by
  obtain ⟨B,hB,hb,hσ⟩ : ∃ B : WeakLimit.Support (Ambient n) n, B.Strict ∧ B.s = Spatial.extSupport (z t) ∧
      ∀ u, sigma n (B.radii u) = dens n z t u := by
    cases n with
    | zero => exact (lt_irrefl 0 hn).elim
    | succ l => exact support_at_time hf (interior_subset ht)
  let u := x.val.1
  let i : Fin n := ⟨0,hn⟩
  have he (v : Directions n) : B.s v.val = supp z t v := by rw [hb]; exact extend_dir _ _
  have hl (v : Directions n) (j : Fin n) : ξ ≤ B.s v.val ^ α * B.radii v j := by
    let y := principalAxis v B j
    have hu := hm (t,y) ⟨⟨ht₀.le,le_rfl⟩,mem_univ _⟩
    change ξ ≤ supp z t v ^ α * directionalRadius (z t) (principalAxis v B j) at hu
    rwa [radius_principal v B j hb, ← he] at hu
  have hax : ξ = B.s u.val ^ α * B.radii u i := by
    apply le_antisymm (hl u i)
    rw [← hx,he]
    change supp z t u ^ α * B.radii u i ≤ supp z t u ^ α * directionalRadius (z t) x
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (((hf _ (interior_subset ht)).2 u).1.le) _)
    obtain ⟨e,he'⟩ := B.principal u
    have hh := radius_unique (WeakLimit.hasRadius_ambient _ _ x.property (B.smooth _)) (he' x.val.2 x.property)
    rw [hb] at hh
    unfold directionalRadius
    rw [hh]
    have hn' : ‖WeakLimit.tangent u x.val.2 x.property‖ = 1 := norm_eq_of_mem_sphere x.val.2
    calc
      B.radii u i = ∑ j, B.radii u i * ⟪e j, WeakLimit.tangent u x.val.2 x.property⟫^2 := by
        rw [← Finset.mul_sum,e.sum_sq_inner_right,hn',one_pow,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (B.ordered u (show i ≤ j from Nat.zero_le _)) (sq_nonneg _)
  exact ⟨u,B.radii u i,hB u i,by rwa [← he],contact u B i f hφ ha hp hα hB
    (hd.differentiableAt (isOpen_interior.mem_nhds ht)).hasDerivAt hf ht ht₀ hb hσ hax hl hm⟩


theorem uniform_test {a q Q E : ℝ} (hn : 0 < n) (hp : 2 ≤ p) (hα : 1 ≤ α)
    (f : Spherical.Space n) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (ha : ∀ x, 1 + (relativeFirst f x)^2 - relativeSecond f x ≤ α)
    (ha₀ : 0 < a) (hq : 0 < q) (hD : Convex ℝ D) (h₀ : 0 ∈ D)
    (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hz : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn n p (Spherical.Space.S n f) D (supp z) (dens n z))
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, a ≤ supp z t u)
    (hs : ∀ t ∈ D, 0 ≤ t → ∀ u, rate p (Spherical.Space.S n f u)
      (supp z t u) (dens n z t u) ∈ Icc q Q)
    (hη : ∀ t ∈ D, 0 ≤ t → eta (Spherical.Space.S n f) (supp z t) (dens n z t) ≤ E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ D, 0 ≤ t → ∀ x, δ ≤ test z α (t,x) := by
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨r,hr,_⟩ := (hf _ h₀).1 u
  obtain ⟨x,_⟩ := product_principal hr ⟨0,hn⟩
  have hc := test_continuous (α:=α) hz hf
  have hc₀ : Continuous (fun x => test z α (0,x)) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨h₀,mem_univ _⟩)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ x⟩ hc₀.continuousOn
  have hy₀ : 0 < test z α (0,y) := by
    have hu := ((hf 0 h₀).2 y.val.1).1
    have hy' : 0 < productTest z (0,y) := by
      cases n with
      | zero => exact (lt_irrefl 0 hn).elim
      | succ l => exact product_positive hf h₀ y
    exact mul_pos (Real.rpow_pos_of_pos hu α) (pos_of_mul_pos_right hy' hu.le)
  let K := max 1 ((p-2+α*n)*Q + (α+1)*E)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hα₀ : 0 < α := zero_lt_one.trans_le hα
  refine ⟨min (test z α (0,y)) (a ^ α * (q*a/K)),by positivity,?_⟩
  intro T hT hT₀ w
  have hsub := hD.ordConnected.out h₀ hT
  have hw : (T,w) ∈ slab (UnitTangent n) T := ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  obtain ⟨⟨t,v⟩,ht,hv⟩ := (slab_compact _ _).exists_isMinOn ⟨_,hw⟩
    (hc.mono (prod_mono_left hsub))
  apply le_trans _ (hv hw)
  have htD : t ∈ D := hsub ht.1
  rcases (show 0 ≤ t from ht.1.1).eq_or_lt with he|ht₀
  · subst t
    exact (min_le_left _ _).trans (hy (mem_univ v))
  apply (min_le_right _ _).trans
  have hm : ∀ b ∈ slab (UnitTangent n) t, test z α (t,v) ≤ test z α b :=
    fun b hb => hv ⟨⟨hb.1.1,hb.1.2.trans ht.1.2⟩,hb.2⟩
  obtain ⟨a',r',hr',hx',he⟩ := at_minimum hn hp hα f hφ ha hd hf (hi _ htD ht₀) ht₀ v rfl hm
  obtain ⟨hs₁,hs₂⟩ := hs _ htD ht₀.le a'
  have hu := hh _ htD ht₀.le a'
  have hn' : 0 ≤ p-2+α*n :=
    add_nonneg (sub_nonneg.mpr hp) (mul_nonneg hα₀.le (Nat.cast_nonneg _))
  have hk := add_le_add (mul_le_mul_of_nonneg_left hs₂ hn')
    (mul_le_mul_of_nonneg_left (hη _ htD ht₀.le) (by linarith : 0 ≤ α+1))
  have h₁ := mul_le_mul hs₁ hu ha₀.le (hq.trans_le hs₁).le
  have h₂ : q*a/K ≤ r' := by
    rw [div_le_iff₀ hK,mul_comm r']
    exact h₁.trans (he.trans (mul_le_mul_of_nonneg_right (hk.trans (le_max_right _ _)) hr'.le))
  rw [hx']
  exact mul_le_mul (Real.rpow_le_rpow ha₀.le hu hα₀.le) h₂ (by positivity)
    (Real.rpow_nonneg (ha₀.le.trans hu) _)


/-- The curvature estimate used in Theorem 1.2. In the argument of [21,
Lemma 8] we use the largest principal curvature in place of the norm of
the second fundamental form. The lower support handles the multiplicity
of this curvature. -/
theorem classical_uniform_curvatures (hn : 0 < n) (hp : (n : ℝ)+1 ≤ p)
    (f : Spherical.Space n) (hφ₀ : ∀ u, 0 < Spherical.Space.S n f u)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn n p (Spherical.Space.S n f) D (supp z) (dens n z))
    (hm : Entropy.moment (dω n) (Spherical.Space.S n f) p (supp z 0) =
      Entropy.mass (dω n) (Spherical.Space.S n f)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  let g := Spherical.Space.S n f
  obtain ⟨α,hα,hα'⟩ := exponent f hφ₀
  obtain ⟨b,hb⟩ := gradient_bounded hφ₀
  have hφ₁ := gradient_to_log hφ₀ hb
  have hp' : 2 ≤ p := by
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpath : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  obtain ⟨e,E,_,hη⟩ := Entropy.lemma_2_2 hn le_rfl hp' g.continuous hφ₀ hD h₀ hpath hf hm
  obtain ⟨q,Q,hq,hs⟩ : ∃ q Q, 0 < q ∧ ∀ t ∈ D, 0 ≤ t → ∀ u,
      rate p (g u) (supp z t u) (dens n z t u) ∈ Icc q Q := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    push_cast at hp
    exact uniform_rate le_rfl hp g.continuous hφ₀ hD h₀ hi hc hd hf hm
  obtain ⟨a,B,A,d,ha,hA,hh⟩ : ∃ a B A d, 0 < a ∧ 0 < A ∧ ∀ t ∈ D, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a B ∧ dens n z t u ∈ Icc A d := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    push_cast at hp
    exact classical_uniform_support_density le_rfl hp g.continuous hφ₀ hφ₁ hD h₀ hi hc hd hf hm
  obtain ⟨δ,hδ,hl⟩ := uniform_test hn hp' hα f hφ₀ hα' ha hq hD h₀ hi hc hd hf
    (fun s hst ht u => (hh s hst ht u).1.1) hs (fun s hst ht => (hη s hst ht).2)
  obtain ⟨v⟩ := directions_nonempty n
  have hB := ha.trans_le ((hh _ h₀ le_rfl v).1.1.trans (hh _ h₀ le_rfl v).1.2)
  have hd' := hA.trans_le ((hh _ h₀ le_rfl v).2.1.trans (hh _ h₀ le_rfl v).2.2)
  let L := B^α/δ
  have hL : 0 < L := div_pos (Real.rpow_pos_of_pos hB α) hδ
  refine ⟨((n:ℝ)/n)*(L⁻¹)^(n-1)/d,L,by positivity,hL,?_⟩
  intro t ht ht₀ u r hr
  have hm' (i : Fin n) : (r i)⁻¹ ≤ L := by
    obtain ⟨x,hx⟩ := test_principal hr i α
    have hu := (hl _ ht ht₀ x).trans_eq hx
    have hv := (hh _ ht ht₀ u).1
    have he := Real.rpow_le_rpow (ha.le.trans hv.1) hv.2 (zero_le_one.trans hα)
    have hi' := hu.trans (mul_le_mul_of_nonneg_right he (hr.1 i).le)
    rw [show L = B^α/δ by rfl,le_div_iff₀ hδ,inv_mul_eq_div]
    exact (div_le_iff₀ (hr.1 i)).mpr hi'
  have heq : sigma n r ≤ dens n z t u := by
    obtain ⟨R,hR,heR⟩ := (hf _ ht).1 u
    rw [← heR,sigma,sigma,← pk_perm n r (Tuple.sort r),← pk_perm n R (Tuple.sort R)]
    refine div_le_div_of_nonneg_right (pk_mono n (fun i => (hr.1 _).le) ?_) (by positivity)
    intro i
    simpa only [sub_self,add_zero] using hr.compare hR (fun w => by simp) i
  exact curvature_bounds hn le_rfl hL hd' hr.1 hm' (heq.trans (hh t ht ht₀ u).2.2)

end RadiiFlow.Gauss

