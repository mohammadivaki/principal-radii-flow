module

public import RadiiFlow.RemarkRadius
public import RadiiFlow.RemarkCritical
public import RadiiFlow.EstimatesConstants

/-! # Remark 2.8(4)

For the first elementary symmetric function one can apply the maximum
principle directly to the largest principal curvature. We minimize its
reciprocal on the unit tangent bundle, allowing multiplicity. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Remark
open Estimates Estimates.Least Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic

variable {n : ℕ} {z : ℝ → Spherical.Space n} {t p c : ℝ} {D : Set ℝ}

def test (z : ℝ → Spherical.Space n) : ℝ × UnitTangent n → ℝ :=
  (fun w : Spherical.Space n × UnitTangent n => directionalRadius w.1 w.2) ∘
    (fun x => (z x.1,x.2))

theorem test_continuous (hc : ContinuousOn z D) :
    ContinuousOn (test z) (D ×ˢ univ) := by
  have hx : ContinuousOn (fun a : ℝ × UnitTangent n => z a.1) (D ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hy : ContinuousOn (fun a : ℝ × UnitTangent n => (z a.1,a.2)) (D ×ˢ univ) :=
    hx.prodMk continuous_snd.continuousOn
  exact directionalRadius_continuous.comp_continuousOn hy

theorem test_principal {u : Sphere n} {r : Fin n → ℝ}
    (hr : PrincipalRadii (supp z t) u r) (i : Fin n) :
    ∃ x : UnitTangent n, test z (t,x) = r i := by
  obtain ⟨_,e,he⟩ := hr
  let v : Sphere n := ⟨(e i).val,by rw [Metric.mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val,v.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).property
  have hv : tangentVector u v ho = e i := rfl
  have h := he v ho
  simp only [hv,OrthonormalBasis.inner_eq_ite] at h
  have h' := WeakLimit.hasRadius_ambient u v ho (Spherical.Space.smooth (z t) u)
  simp only [extend_dir] at h'
  refine ⟨⟨(u,v),ho⟩,?_⟩
  simpa [test,directionalRadius] using radius_unique h' h

theorem contact (hn : 1 ≤ n) (hp : 2 ≤ p) (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hcond : ∀ x, c ≤ rootCoefficient p f x)
    (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn 1 p (Spherical.Space.S n f) D (supp z) (dens 1 z))
    (ht : t ∈ interior D) (ht₀ : 0 < t) (x : UnitTangent n)
    (hm : ∀ w ∈ slab (UnitTangent n) t, test z (t,x) ≤ test z w) :
    let u := x.val.1
    let V := speed p (Spherical.Space.S n f u) (supp z t u) (dens 1 z t u)
    let E := eta (Spherical.Space.S n f) (supp z t) (dens 1 z t)
    V * c ≤ ((p-2)*(V/supp z t u) + E + V/dens 1 z t u) * test z (t,x) := by
  obtain ⟨B,hB,hb,hσ⟩ := support_at_time (l:=0) hf (interior_subset ht)
  let u := x.val.1
  let i : Fin n := ⟨0,hn⟩
  have hl (v : Directions n) (j : Fin n) : test z (t,x) ≤ B.radii v j := by
    have hu := hm (t,principalAxis v B j) ⟨⟨ht₀.le,le_rfl⟩,mem_univ _⟩
    change _ ≤ directionalRadius (z t) (principalAxis v B j) at hu
    rwa [radius_principal v B j hb] at hu
  have hax : test z (t,x) = B.radii u i := by
    apply le_antisymm (hl u i)
    change B.radii u i ≤ directionalRadius (z t) x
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
  have hz := (hd.differentiableAt (isOpen_interior.mem_nhds ht)).hasDerivAt
  have hvel : directionalRadius (deriv z t) (principalAxis u B i) ≤ 0 := by
    apply neg_nonneg.mp
    refine max_derivative (F:=-test z) (x:=principalAxis u B i) ht₀ ?_
      (radius_time _ hz).neg.hasDerivWithinAt
    intro r hr
    apply neg_le_neg
    change directionalRadius (z t) (principalAxis u B i) ≤ _
    rw [radius_principal u B i hb,← hax]
    exact hm (r,_) ⟨hr,mem_univ _⟩
  dsimp only
  rw [hax]
  exact radius_reaction u B i hn hp f hφ hcond hB hb hσ hz hf ht
    (fun v j => hax.ge.trans (hl v j)) hvel

private theorem lower {q a E d σ η h Θ r : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hE : 0 < E) (hd : 0 < d) (hp : 2 ≤ p)
    (hΘ : q ≤ Θ) (hσ : d ≤ σ) (hh : a ≤ h) (hη : η ≤ E) (hr : 0 < r)
    (ht : Θ*σ*c ≤ ((p-2)*(Θ*σ/h)+η+Θ*σ/σ)*r) :
    c / ((p-2)/a + E/(q*d) + 1/d) ≤ r := by
  have hV := mul_le_mul hΘ hσ hd.le (hq.trans_le hΘ).le
  have hV₀ := (mul_pos hq hd).trans_le hV
  have hp' := sub_nonneg.mpr hp
  have hE' : η ≤ E/(q*d)*(Θ*σ) := hη.trans <| by
    simpa only [div_mul_cancel₀ _ (mul_pos hq hd).ne'] using
      mul_le_mul_of_nonneg_left hV (div_nonneg hE.le (mul_pos hq hd).le)
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hV₀
  refine ht.trans ?_
  rw [show Θ*σ*(r*((p-2)/a+E/(q*d)+1/d)) =
      ((p-2)*(Θ*σ/a)+E/(q*d)*(Θ*σ)+Θ*σ/d)*r by ring]
  exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hV₀.le ha hh) hp') hE')
    (div_le_div_of_nonneg_left hV₀.le hd hσ)) hr.le


theorem uniform_radius {a b d : ℝ} (hn : 1 ≤ n) (hp : 2 ≤ p) (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v) (hc₀ : 0 < c)
    (hcond : ∀ x, c ≤ rootCoefficient p f x)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn 1 p (Spherical.Space.S n f) D (supp z) (dens 1 z))
    (ha : 0 < a) (hd₀ : 0 < d)
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    (hσ : ∀ t ∈ D, 0 ≤ t → ∀ u, d ≤ dens 1 z t u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ D, 0 ≤ t → ∀ x, δ ≤ test z (t,x) := by
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨r,hr,_⟩ := (hf _ h₀).1 u
  obtain ⟨x,_⟩ := test_principal hr ⟨0,hn⟩
  have hc' : Continuous (fun x => test z (0,x)) :=
    (test_continuous hc).comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨h₀,mem_univ _⟩)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ x⟩ hc'.continuousOn
  have hpos (t) (ht : t ∈ D) (w) : 0 < test z (t,w) :=
    pos_of_mul_pos_right (product_positive (l:=0) hf ht w) (((hf _ ht).2 _).1.le)
  have hy₀ := hpos 0 h₀ y
  have hab := (hh _ h₀ le_rfl u).1.trans (hh _ h₀ le_rfl u).2
  obtain ⟨q,_,hq,_,hw⟩ := weight_bounds (2-p) ha hab (Spherical.Space.S n f).continuous hφ
  let E := max 1 (b^(1+1:ℕ) * ((dω n).real univ / Entropy.mass (dω n) (Spherical.Space.S n f)))
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  have hp' := sub_nonneg.mpr hp
  refine ⟨min (test z (0,y)) (c / ((p-2)/a + E/(q*d) + 1/d)), by positivity, ?_⟩
  intro T hT hT₀ w
  have hsub := hD.ordConnected.out h₀ hT
  have hv : (T,w) ∈ slab (UnitTangent n) T := ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  obtain ⟨⟨t,v⟩,⟨ht,_⟩,hm⟩ := (slab_compact _ _).exists_isMinOn ⟨(T,w),hv⟩
    ((test_continuous hc).mono (prod_mono_left hsub))
  refine le_trans ?_ (hm hv)
  change t ∈ Icc 0 T at ht
  rcases ht.1.eq_or_lt with he|ht₀
  · subst t
    exact min_le_of_left_le (hy (mem_univ v))
  have htD := hsub ht
  have hη := Entropy.eta_comparison hn (Spherical.Space.S n f).continuous hφ ⟨z t,rfl⟩
    (hf t htD).1 ha (hh t htD ht₀.le)
  have hvel := contact hn hp f hφ hcond hd hf (hi _ htD ht₀) ht₀ v
    (fun _ hw => hm ⟨⟨hw.1.1,hw.1.2.trans ht.2⟩,hw.2⟩)
  have hu := hh t htD ht₀.le v.val.1
  exact min_le_of_right_le (lower hq ha hE hd₀ hp (hw _ _ hu).1 (hσ t htD ht₀.le _)
    hu.1 (hη.2.trans (le_max_right _ _)) (hpos _ htD v) hvel)

/-- The direct argument of Remark 2.8(4) yields both curvature bounds
under (2.3) when k = 1. -/
theorem remark_2_8_4 (hn : 1 ≤ n) (hp : 2 ≤ p) (f : Spherical.Space n)
    (hφ₀ : ∀ u, 0 < Spherical.Space.S n f u)
    (hroot : PositiveRoot p (Spherical.Space.S n f))
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn 1 p (Spherical.Space.S n f) D (supp z) (dens 1 z))
    (hm : Entropy.moment (dω n) (Spherical.Space.S n f) p (supp z 0) =
      Entropy.mass (dω n) (Spherical.Space.S n f)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  obtain ⟨c,hc₀,hcond⟩ := condition_2_3 f (by linarith : 0 < p) hφ₀ hroot
  obtain ⟨β,hβ⟩ := gradient_bounded hφ₀
  obtain ⟨a,b,d,e,ha,hd₀,hh⟩ := classical_uniform_support_density (l:=0) hn
    (by push_cast; linarith) (Spherical.Space.S n f).continuous hφ₀ (gradient_to_log hφ₀ hβ)
    hD h₀ hi hc hd hf hm
  obtain ⟨δ,hδ,hl⟩ := uniform_radius hn hp f hφ₀ hc₀ hcond hD h₀ hi hc hd hf ha hd₀
    (fun s hs hs₀ v => (hh s hs hs₀ v).1) (fun s hs hs₀ v => (hh s hs hs₀ v).2.1)
  obtain ⟨v⟩ := directions_nonempty n
  have he := hd₀.trans_le ((hh _ h₀ le_rfl v).2.1.trans (hh _ h₀ le_rfl v).2.2)
  let L := δ⁻¹
  have hL : 0 < L := inv_pos.mpr hδ
  refine ⟨((1:ℝ)/n)*(L⁻¹)^(1-1:ℕ)/e,L,by positivity,hL,?_⟩
  intro t ht ht₀ u r hr
  have hm' (i : Fin n) : (r i)⁻¹ ≤ L := by
    obtain ⟨x,hx⟩ := test_principal hr i
    exact (inv_le_inv₀ (hr.1 i) hδ).mpr ((hl _ ht ht₀ x).trans_eq hx)
  have heq : sigma 1 r ≤ dens 1 z t u := by
    obtain ⟨R,hR,heR⟩ := (hf _ ht).1 u
    rw [← heR,sigma,sigma,← pk_perm 1 r (Tuple.sort r),← pk_perm 1 R (Tuple.sort R)]
    refine div_le_div_of_nonneg_right (pk_mono 1 (fun i => (hr.1 _).le) ?_) (by positivity)
    intro i
    simpa only [sub_self,add_zero] using hr.compare hR (fun w => by simp) i
  simpa only [Nat.cast_one] using curvature_bounds (j:=1) one_pos hn hL he hr.1 hm'
    (heq.trans (hh t ht ht₀ u).2.2)

end RadiiFlow.Remark
