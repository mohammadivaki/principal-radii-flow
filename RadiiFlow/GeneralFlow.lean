module

public import RadiiFlow.GeneralContact
public import RadiiFlow.GeneralBound
public import RadiiFlow.GeneralCriteria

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

variable {a b M α : ℝ} {y : ℝ → Spherical.Space n}

theorem continuous_value (hc : ContinuousOn z D) :
    ContinuousOn (fun a : ℝ × Directions n => supp z a.1 a.2) (D ×ˢ univ) := by
  have hx : ContinuousOn (fun a : ℝ × Sphere n => z a.1) (D ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  exact ((Spherical.Space.S n).continuous.comp_continuousOn hx).eval
    continuous_snd.continuousOn

/-- Remark 2.11. The time derivative of the support function is represented by y.
The constant is uniform on the interval of smooth strictly convex existence. -/
theorem speed_bound {c₀ : ℝ} (hn : 0 < n) (hF : Admissible F c₀) (hc₀ : 0 < c) (hq : 0 < q)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hφ₁ : LogGradient φ M)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hy : ContinuousOn y D)
    (hd : ∀ s ∈ interior D, HasDerivAt z (y s) s)
    (hbody : ∀ s ∈ D, (B s).s = extSupport (z s)) (hs : ∀ s ∈ D, (B s).Strict)
    (hlin : ∀ s ∈ D, ∀ u, ∃ L, Linearization F q c₀ ((B s).radii u) L ∧
      Linearization F q c ((B s).radii u) L)
    (he : ∀ s ∈ D, ∀ u, supp y s u = φ u * supp z s u ^ α * F (diag ((B s).radii u)) ^ q)
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ K : ℝ, ∀ t ∈ D, 0 ≤ t → ∀ u, supp y t u ≤ K := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨v⟩ := directions_nonempty n
  have hab := (hh _ h₀ le_rfl v).1.trans (hh _ h₀ le_rfl v).2
  have hb := ha.trans_le hab
  let p := 2-α
  let C := driftBound n p a b M
  have hC : 0 ≤ C := driftBound_nonneg _ _ _ ha hb
  have hpos (s) (hst : s ∈ D) (u) : 0 < supp z s u := by
    have hu := (B s).positive u
    rwa [hbody s hst,extSupport,extend_dir] at hu
  have hR := distance_continuous hc hpos
  have hr (t) (ht : t ∈ D) (ht₀ : 0 ≤ t) (u : Directions n) :=
    distance_bounds (hbody t ht) (hs t ht) ha (hh t ht ht₀) u
  let S := rateOn p φ (supp z) (density F q B)
  have he' (s) (hst : s ∈ D) (u) :
      supp y s u = speed p (φ u) (supp z s u) (density F q B s u) := by
    rw [he _ hst,speed,show 2-p = α by unfold p; ring]
    rfl
  have hid (s) (hst : s ∈ D) (u) : supp y s u = S (s,u) * supp z s u :=
    (he' s hst u).trans (speed_eq _ _ _ (hpos _ hst _))
  have hv : ContinuousOn S (D ×ˢ univ) := by
    apply ((continuous_value hy).div (continuous_value hc) (fun x hx =>
      (hpos _ hx.1 x.2).ne')).congr
    intro x hx
    exact (eq_div_iff (hpos _ hx.1 x.2).ne').mpr (hid _ hx.1 x.2).symm
  let ε := min (a^2) (1/b^2)
  have hε : 0 < ε := by unfold ε; positivity
  have hr' (s) (hst : s ∈ D) (hs : 0 ≤ s) (x) : distanceSq z (s,x) ∈ Icc ε (1/ε) := by
    refine ⟨(min_le_left _ _).trans (hr s hst hs x).1,(hr s hst hs x).2.trans ?_⟩
    rw [le_div_iff₀ hε,mul_comm]
    exact (le_div_iff₀ (pow_pos hb 2)).mp (min_le_right _ _)
  have hd' (s) (hst : s ∈ D) (hs : 0 ≤ s) (x) : 0 < 1 - ε*distanceSq z (s,x)/2 := by
    linarith only [(le_div_iff₀ hε).mp (hr' s hst hs x).2]
  let J := (D ∩ Ici 0) ×ˢ (univ : Set (Directions n))
  have hj : J ⊆ D ×ˢ univ := prod_mono_left inter_subset_left
  have hT : ContinuousOn (upperTest ε S (distanceSq z)) J :=
    (hv.mono hj).div (continuousOn_const.sub ((continuousOn_const.mul (hR.mono hj)).div_const 2))
      (fun x hx => (hd' _ hx.1.1 hx.1.2 x.2).ne')
  have hT' : Continuous (fun x => upperTest ε S (distanceSq z) (0,x)) :=
    hT.comp_continuous (continuous_const.prodMk continuous_id) (fun u => ⟨⟨h₀,le_rfl⟩,mem_univ _⟩)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hT'.continuousOn
  let I := upperTest ε S (distanceSq z) (0,x)
  obtain ⟨_,Q,_,hQ,hw⟩ := weight_bounds (1-p) ha hab hφ hφ₀
  refine ⟨limit q p ε a b Q C I c * b,?_⟩
  intro T hdt hT₀ y₀
  have hI := hD.ordConnected.out h₀ hdt
  let f (x : ℝ × Directions n) := F (diag ((B x.1).radii x.2))
  have hf (x) (hx : x ∈ slab (Sphere n) T) : 0 < f x :=
    hF.pos _ (hs _ (hI hx.1) x.2)
  have hS (x) (hx : x ∈ slab (Sphere n) T) : 0 < S x :=
    mul_pos (mul_pos (hφ₀ _) (Real.rpow_pos_of_pos (hpos _ (hI hx.1) _) _))
      (Real.rpow_pos_of_pos (hf _ hx) _)
  have hU (x) (hx : x ∈ slab (Sphere n) T) : S x ≤ Q * f x ^ q :=
    mul_le_mul_of_nonneg_right (hw _ _ (hh _ (hI hx.1) hx.1.1 x.2)).2
      (Real.rpow_pos_of_pos (hf _ hx) _).le
  have hty : (T,y₀) ∈ slab (Sphere n) T := ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  rw [hid T hdt]
  apply le_trans (mul_le_mul_of_nonneg_left (hh _ hdt hT₀ y₀).2 (hS _ hty).le)
  apply mul_le_mul_of_nonneg_right _ hb.le
  refine bound (p:=p) hq hc₀ hε ha hb hC hQ hf
    (fun q hq => hr' _ (hI hq.1) hq.1.1 q.2) hS hU
    (hT.mono (prod_mono_left (fun s hs => ⟨hI hs,hs.1⟩)))
    (fun w => hx (mem_univ w)) ?_ _ hty
  intro t ht u hu
  have hdt := hI (show t ∈ Icc 0 T from ⟨ht.1.le,ht.2⟩)
  have ht' := hi t hdt ht.1
  let e' := basis (B t) u
  choose L hL hL' using fun i => hφ₁ u (Spatial.axis u e' i) (Spatial.perp u e' i)
  have hG := drift_bound (u:=u) p (hbody _ hdt) (hs _ hdt) ha (hh t hdt ht.1.le) hL'
  obtain ⟨d,N,W,hd₁,hN,hW,heq⟩ := at_maximum u hn hF (hlin _ hdt u) hφ₀ hε hbody hs ht'
    (hd _ ht') hpos (he' _ hdt) hL (hd' t hdt ht.1.le) hu
  exact ⟨d,_,_,N,W,hd₁,hh t hdt ht.1.le u,hG,hN,hW,heq⟩

/-- The uniform upper bound for a positive elliptic homogeneous speed satisfying
the differential inequality in Remark 2.11. -/
theorem remark_2_11 (hn : 0 < n) (hF : Admissible F c) (hc₀ : 0 < c) (hq : 0 < q)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hφ₁ : LogGradient φ M)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hy : ContinuousOn y D)
    (hd : ∀ s ∈ interior D, HasDerivAt z (y s) s)
    (hbody : ∀ s ∈ D, (B s).s = extSupport (z s)) (hs : ∀ s ∈ D, (B s).Strict)
    (he : ∀ s ∈ D, ∀ u, supp y s u = φ u * supp z s u ^ α * F (diag ((B s).radii u)) ^ q)
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ K : ℝ, ∀ t ∈ D, 0 ≤ t → ∀ u, supp y t u ≤ K := by
  refine speed_bound hn hF hc₀ hq hφ hφ₀ hφ₁ hD h₀ hi hc hy hd hbody hs ?_ he ha hh
  intro t ht u
  obtain ⟨L,hL⟩ := linearize hF hq (hs t ht u)
  exact ⟨L,hL,hL⟩

theorem inverse_concave_speed_bound (hn : 0 < n) (hF : Elliptic F) (hinv : InverseConcave F) (hq : 0 < q)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hφ₁ : LogGradient φ M)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hy : ContinuousOn y D)
    (hd : ∀ s ∈ interior D, HasDerivAt z (y s) s)
    (hbody : ∀ s ∈ D, (B s).s = extSupport (z s)) (hs : ∀ s ∈ D, (B s).Strict)
    (he : ∀ s ∈ D, ∀ u, supp y s u = φ u * supp z s u ^ α * F (diag ((B s).radii u)) ^ q)
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ K : ℝ, ∀ t ∈ D, 0 ≤ t → ∀ u, supp y t u ≤ K := by
  obtain ⟨hc₀,hF'⟩ := hF.admissible_of_inverse_concave hinv
  exact remark_2_11 hn hF' hc₀ hq hφ hφ₀ hφ₁ hD h₀ hi hc hy hd hbody hs he ha hh

theorem pinched_speed_bound {K : ℝ} (hn : 0 < n) (hF : Elliptic F) (hK : 0 < K) (hq : 0 < q)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x) (hφ₁ : LogGradient φ M)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hy : ContinuousOn y D)
    (hd : ∀ s ∈ interior D, HasDerivAt z (y s) s)
    (hbody : ∀ s ∈ D, (B s).s = extSupport (z s)) (hs : ∀ s ∈ D, (B s).Strict)
    (hpin : ∀ s ∈ D, ∀ u, Pinched K ((B s).radii u))
    (he : ∀ s ∈ D, ∀ u, supp y s u = φ u * supp z s u ^ α * F (diag ((B s).radii u)) ^ q)
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ K : ℝ, ∀ t ∈ D, 0 ≤ t → ∀ u, supp y t u ≤ K := by
  have hc₀ : 0 < (K * F (diag 1))⁻¹ := inv_pos.mpr (mul_pos hK (hF.pos _ (fun _ => one_pos)))
  refine speed_bound hn hF.admissible_zero hc₀ hq hφ hφ₀ hφ₁ hD h₀ hi hc hy hd hbody hs ?_ he ha hh
  intro t ht u
  exact (hF.linearize_pinched hn hK hq (hs t ht u) (hpin t ht u)).2

end RadiiFlow.Estimates.General
