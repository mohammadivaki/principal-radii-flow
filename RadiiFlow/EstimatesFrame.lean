module

public import RadiiFlow.EstimatesUniform
public import RadiiFlow.EstimatesViscosity

/-! # The constant lower support on the unit tangent bundle -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ} {p t b : ℝ} {D : Set ℝ}
  {z : ℝ → Spherical.Space n} {φ : Profile n}

/-- Unit tangent vectors to the sphere. -/
def unitTangentSet (n : ℕ) : Set (Sphere n × Sphere n) :=
  {x | ⟪x.1.val,x.2.val⟫ = 0}

abbrev UnitTangent (n : ℕ) := ↥(unitTangentSet n)

instance compactUnitTangent (n : ℕ) : CompactSpace (UnitTangent n) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact isClosed_eq ((continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd)) continuous_const

def directionalRadius (f : Spherical.Space n) (x : UnitTangent n) :=
  WeakLimit.radius (Spherical.extend (Spherical.Space.S n f)) x.val.1 x.val.2.val

def productTest (z : ℝ → Spherical.Space n) (a : ℝ × UnitTangent n) :=
  supp z a.1 a.2.val.1 * directionalRadius (z a.1) a.2

theorem directionalRadius_continuous :
    Continuous (fun w : Spherical.Space n × UnitTangent n => directionalRadius w.1 w.2) := by
  have hc : Continuous (fun w : Spherical.Space n × UnitTangent n => w.2.val.1) :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  have hu := continuous_subtypeVal.comp hc
  have hv : Continuous (fun w : Spherical.Space n × UnitTangent n => w.2.val.2.val) :=
    continuous_subtypeVal.comp (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))
  have h₀ := ((Spherical.Space.S n).continuous.comp continuous_fst).eval hc
  have h₁ := ((Spherical.Space.first n).continuous.comp continuous_fst).eval hc
  have h₂ := ((Spherical.Space.second n).continuous.comp continuous_fst).eval hc
  simp only [directionalRadius,WeakLimit.radius,← Spherical.Space.second_apply,
    ← Spherical.Space.first_apply,extend_dir]
  exact (((h₂.clm_apply hv).clm_apply hv).sub (h₁.clm_apply hu)).add h₀

theorem support_radius_continuous :
    Continuous (fun w : Spherical.Space n × UnitTangent n =>
      Spherical.Space.S n w.1 w.2.val.1 * directionalRadius w.1 w.2) := by
  have hc : Continuous (fun w : Spherical.Space n × UnitTangent n => w.2.val.1) :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  exact (((Spherical.Space.S n).continuous.comp continuous_fst).eval hc).mul
    directionalRadius_continuous

theorem product_continuous (hc : ContinuousOn z D) :
    ContinuousOn (productTest z) (D ×ˢ univ) := by
  have hx' : ContinuousOn (fun a : ℝ × UnitTangent n => z a.1) (D ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hx : ContinuousOn (fun a : ℝ × UnitTangent n => (z a.1,a.2)) (D ×ˢ univ) :=
    hx'.prodMk continuous_snd.continuousOn
  exact support_radius_continuous.comp_continuousOn hx

theorem product_positive (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ht : t ∈ D) (x : UnitTangent n) : 0 < productTest z (t,x) := by
  obtain ⟨B,hB,he,_⟩ := support_at_time hf ht
  obtain ⟨r,hr,hv⟩ := B.strict_hessian hB x.val.1 x.val.2 x.property
  have h := radius_unique (WeakLimit.hasRadius_ambient _ _ x.property (B.smooth _)) hv
  rw [he] at h
  exact mul_pos (((hf _ ht).2 _).1) (hr.trans_eq h.symm)

theorem product_principal {u : Sphere n} {r : Fin n → ℝ}
    (hr : PrincipalRadii (supp z t) u r) (i : Fin n) :
    ∃ x : UnitTangent n, productTest z (t,x) = supp z t u * r i := by
  obtain ⟨_,e,he⟩ := hr
  let v : Sphere n := ⟨(e i).val,by rw [Metric.mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val,v.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).property
  have hv : tangentVector u v ho = e i := rfl
  have h := he v ho
  simp only [hv,OrthonormalBasis.inner_eq_ite] at h
  have h' := WeakLimit.hasRadius_ambient u v ho (Spherical.Space.smooth (z t) u)
  simp only [extend_dir] at h'
  refine ⟨⟨(u,v),ho⟩,congrArg (supp z t u * ·) ?_⟩
  simpa [directionalRadius] using radius_unique h' h

/-- For a constant lower support ξ of hλ₁, the local viscosity inequality
is required only where h times the directional radius first equals ξ. -/
def LowerSupportEvolution (j : ℕ) (p c : ℝ) (φ : Profile n) (D : Set ℝ)
    (z : ℝ → Spherical.Space n) : Prop :=
  ∀ t ∈ interior D, 0 < t → ∀ (x : UnitTangent n) (ξ : ℝ), productTest z (t,x) = ξ →
    (∀ a ∈ slab (UnitTangent n) t, ξ ≤ productTest z a) →
    ViscosityContact n j p c (supp z t x.val.1)
      (rate p (φ x.val.1) (supp z t x.val.1) (dens j z t x.val.1))
      (eta φ (supp z t) (dens j z t)) ξ

/-- The lower bound for hλ₁ is uniform in time. -/
theorem uniform_product {a q Q c E : ℝ} (hn : 0 < n) (hp : 2 ≤ p) (ha : 0 < a) (hq : 0 < q)
    (hc : 0 < c) (hD : Convex ℝ D) (h₀ : 0 ∈ D)
    (hi : ∀ s ∈ D, 0 < s → s ∈ interior D) (hz : ContinuousOn z D)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, a ≤ supp z t u)
    (hs : ∀ t ∈ D, 0 ≤ t → ∀ u, rate p (φ u) (supp z t u) (dens (l+1) z t u) ∈ Icc q Q)
    (hη : ∀ t ∈ D, 0 ≤ t → eta φ (supp z t) (dens (l+1) z t) ≤ E)
    (he : LowerSupportEvolution (l+1) p c φ D z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ D, 0 ≤ t → ∀ x, δ ≤ productTest z (t,x) := by
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨r,hr,_⟩ := (hf _ h₀).1 u
  obtain ⟨x,_⟩ := product_principal hr ⟨0,hn⟩
  have hc₀ : Continuous (fun x => productTest z (0,x)) :=
    (product_continuous hz).comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨h₀,mem_univ _⟩)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ x⟩ hc₀.continuousOn
  have hy₀ := product_positive hf h₀ y
  have hQ := hq.trans_le ((hs _ h₀ le_rfl u).1.trans (hs _ h₀ le_rfl u).2)
  have hk : 1 ≤ ((l+1:ℕ):ℝ) := by simp
  have hl : 0 ≤ p + ((l+1:ℕ):ℝ)-3 := by linarith
  have hE : 0 < max 1 E := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨lowerRadiusTest (l+1:ℕ) p a q Q c (max 1 E) (productTest z (0,y)),
    by unfold lowerRadiusTest; positivity,?_⟩
  intro T hT hT₀ w
  have hsub := hD.ordConnected.out h₀ hT
  exact (lemma_2_7_second (n:=n) (H:=fun x => supp z x.1 x.2.val.1)
    (S:=fun x => rateOn p φ (supp z) (dens (l+1) z) (x.1,x.2.val.1))
    (η:=fun t => eta φ (supp z t) (dens (l+1) z t)) hk hp ha hq hQ hc hE hy₀
    (fun x hx => hh _ (hsub hx.1) hx.1.1 _) (fun x hx => hs _ (hsub hx.1) hx.1.1 _)
    (fun s hst => (hη _ (hsub ⟨hst.1.le,hst.2⟩) hst.1.le).trans (le_max_right _ _))
    ((product_continuous hz).mono (prod_mono_left hsub)) (fun w => hy (mem_univ w))
    (fun s hst => he _ (hi _ (hsub ⟨hst.1.le,hst.2⟩) hst.1) hst.1)
    (T,w) ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩).le

/-- Uniform two-sided principal curvature estimates in the second proof
of Lemma 2.7. The local hypotheses are the ρ² equation in the frame used
in Lemma 2.5 and the lower-support calculation in Lemma 2.7. -/
theorem uniform_curvatures {c : ℝ} (hkn : l+1 ≤ n) (hp : ((l : ℝ) + 1)+1 ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ b)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) φ p (supp z 0) = Entropy.mass (dω n) φ)
    (he : ∀ t ∈ interior D, 0 < t → ∀ u, MaxAt (gradients z) t u → 1 < gradients z (t,u) →
      RhoContact (l+1) p φ (supp z) (dens (l+1) z) (gradients z) t u)
    (hc₀ : 0 < c) (hξ : LowerSupportEvolution (l+1) p c φ D z) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  obtain ⟨q,Q,hq,hs⟩ := uniform_rate hkn hp hφ hφ₀ hD h₀ hi hc hd hf hm
  obtain ⟨a,B,A,d,ha,hA,hh⟩ :=
    uniform_support_density hkn hp hφ hφ₀ hφ₁ hD h₀ hi hc hd hf hm he
  have hp' : 2 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hpath : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  obtain ⟨e,E,_,hη⟩ := Entropy.lemma_2_2 (Nat.succ_pos l) hkn hp' hφ hφ₀ hD h₀ hpath hf hm
  have hn := (Nat.succ_pos l).trans_le hkn
  obtain ⟨δ,hδ,hl⟩ := uniform_product hn hp' ha hq hc₀ hD h₀ hi hc hf
    (fun s hst ht u => (hh s hst ht u).1.1) hs
    (fun s hst ht => (hη s hst ht).2) hξ
  obtain ⟨v⟩ := directions_nonempty n
  have hB := ha.trans_le ((hh _ h₀ le_rfl v).1.1.trans (hh _ h₀ le_rfl v).1.2)
  have hd' := hA.trans_le ((hh _ h₀ le_rfl v).2.1.trans (hh _ h₀ le_rfl v).2.2)
  let L := B/δ
  have hL : 0 < L := div_pos hB hδ
  refine ⟨(((l+1:ℕ):ℝ)/n)*(L⁻¹)^(l+1-1)/d,L,by positivity,hL,?_⟩
  intro t ht ht₀ u r hr
  have hm' (i : Fin n) : (r i)⁻¹ ≤ L := by
    obtain ⟨x,hx⟩ := product_principal hr i
    have hu := (hl _ ht ht₀ x).trans_eq hx
    have hi' := hu.trans (mul_le_mul_of_nonneg_right (hh _ ht ht₀ u).1.2 (hr.1 i).le)
    rw [show L = B/δ by rfl,le_div_iff₀ hδ,inv_mul_eq_div]
    exact (div_le_iff₀ (hr.1 i)).mpr hi'
  have hs₀ := (hf _ ht).1
  have heq : sigma (l+1) r ≤ dens (l+1) z t u := by
    obtain ⟨R,hR,heR⟩ := hs₀ u
    rw [← heR,sigma,sigma,← pk_perm (l+1) r (Tuple.sort r),← pk_perm (l+1) R (Tuple.sort R)]
    refine div_le_div_of_nonneg_right (pk_mono (l+1) (fun i => (hr.1 _).le) ?_) (by positivity)
    intro i
    simpa only [sub_self,add_zero] using hr.compare hR (fun w => by simp) i
  exact curvature_bounds (Nat.succ_pos l) hkn hL hd' hr.1 hm'
    (heq.trans (hh t ht ht₀ u).2.2)

end RadiiFlow.Estimates
