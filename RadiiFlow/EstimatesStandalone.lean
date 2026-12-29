module

public import RadiiFlow.EstimatesComparison

/-! # Lemmas 2.9 and 2.10 for (1.4) without fixing the initial moment -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ} {z : ℝ → Spherical.Space n} {p a b M : ℝ} {D : Set ℝ} {φ : Profile n}

/-- Use the minimum of log(Θ σₖ) − A ρ²/2 and the lower bound for η
from the comparison with the inscribed ball. -/
theorem classical_lower_no_moment (hk : l+1 ≤ n) (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hφ₁ : LogGradient φ M) (hD : Convex ℝ D) (h₀ : 0 ∈ D)
    (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ha : 0 < a) (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ D, 0 ≤ t → ∀ u, c ≤ dens (l+1) z t u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨v⟩ := directions_nonempty n
  have hab := (hh _ h₀ le_rfl v).1.trans (hh _ h₀ le_rfl v).2
  have hb := ha.trans_le hab
  let k := ((l+1:ℕ):ℝ)
  let C := Spatial.driftBound n p a b M
  have hk₀ : 0 < k := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hC : 0 ≤ C := Spatial.driftBound_nonneg _ _ _ ha hb
  obtain ⟨e,E,he,hE,hη⟩ := eta_from_bounds hk hφ hφ₀ hf ha hb hh
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have HE := Entropy.flow_of_normalized (Nat.succ_pos l) hk hφ hφ₀ hs hf
  have hR := distance_continuous hc HE.posh
  obtain ⟨B,hB⟩ := supports_on hf
  have hr (t) (ht : t ∈ D) (ht₀ : 0 ≤ t) (u : Directions n) :=
    Spatial.distance_bounds (hB t ht).2.1 (hB t ht).1 ha (hh t ht ht₀) u
  let V := speedOn p φ (supp z) (dens (l+1) z)
  have hv : ContinuousOn V (D ×ˢ univ) :=
    ((hφ.comp continuous_snd).continuousOn.mul (HE.conth.rpow_const
      (fun x hx => Or.inl (HE.posh _ hx.1 x.2).ne'))).mul HE.contσ
  have hv₀ (x) (hx : x ∈ D ×ˢ (univ : Set (Directions n))) : 0 < V x :=
    mul_pos (mul_pos (hφ₀ _) (Real.rpow_pos_of_pos (HE.posh _ hx.1 x.2) _))
      ((hf _ hx.1).1.pos hk _)
  let A := lowerWeight p k (a^2)
  have hA : 0 < A := by unfold A lowerWeight; positivity
  have hT : ContinuousOn (lowerTest A V (distanceSq z)) (D ×ˢ univ) :=
    (hv.log (fun x hx => (hv₀ x hx).ne')).sub ((continuousOn_const.mul hR).div_const 2)
  have hT' : Continuous (fun x => lowerTest A V (distanceSq z) (0,x)) :=
    hT.comp_continuous (continuous_const.prodMk continuous_id) (fun u => ⟨h₀,mem_univ _⟩)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hT'.continuousOn
  let I := lowerTest A V (distanceSq z) (0,x)
  let c := Real.exp (min I (Real.log (e/lowerLoss p k a b A C) - A*b^2/2))
  have hc' : 0 < c := Real.exp_pos _
  obtain ⟨_,Q,_,hQ,hw⟩ := weight_bounds (2-p) ha hab hφ hφ₀
  refine ⟨c/Q,div_pos hc' hQ,?_⟩
  intro T hdt hT₀ y
  have hI := hD.ordConnected.out h₀ hdt
  apply density_lower hc' (mul_pos (hφ₀ y) (Real.rpow_pos_of_pos (HE.posh T hdt y) (2-p)))
    (hw _ _ (hh T hdt hT₀ y)).2 (V:=V (T,y)) _ rfl
  refine lemma_2_9 (p:=p) hk₀ ha hb he (pow_pos ha 2) hC
    (fun q hq => hv₀ q ⟨hI hq.1,mem_univ _⟩)
    (fun q hq => hr _ (hI hq.1) hq.1.1 q.2)
    (hT.mono (prod_mono_left hI)) (fun w => hx (mem_univ w)) ?_ (T,y) ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  intro t ht u hu
  have hdt := hI (show t ∈ Icc 0 T from ⟨ht.1.le,ht.2⟩)
  have ht' := hi t hdt ht.1
  obtain ⟨hs',hb',hσ⟩ := hB t hdt
  let e' := Newton.basis (B t) u
  choose L hL hL' using fun i => hφ₁ u (Spatial.axis u e' i) (Spatial.perp u e' i)
  have hG := Spatial.drift_bound (u:=u) p hb' hs' ha (hh t hdt ht.1.le) hL'
  have hz := (hd.differentiableAt (isOpen_interior.mem_nhds ht')).hasDerivAt
  obtain ⟨d,N,hd',hN,heq⟩ := Spatial.at_minimum u (B t) hk hφ₀ hA hb' hs' hσ hL hz hf ht' hu
  exact ⟨d,_,_,N,_,hd',hh t hdt ht.1.le u,(hη t hdt ht.1.le).1,hN,hG,heq⟩

/-- Use the maximum of (Θ σₖ/h)/(1 − ε ρ²/2) with exactly the distance
bounds assumed in Lemma 2.10. -/
theorem classical_upper_no_moment {ε : ℝ} (hk : l+1 ≤ n) (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hφ₁ : LogGradient φ M) (hD : Convex ℝ D) (h₀ : 0 ∈ D)
    (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hε : 0 < ε) (hr' : ∀ t ∈ D, 0 ≤ t → ∀ u, distanceSq z (t,u) ∈ Icc ε (1/ε)) :
    ∃ c : ℝ, ∀ t ∈ D, 0 ≤ t → ∀ u, dens (l+1) z t u ≤ c := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨v⟩ := directions_nonempty n
  obtain ⟨B,hB⟩ := supports_on hf
  let a := Real.sqrt ε
  let b := Real.sqrt (1/ε)
  have ha : 0 < a := Real.sqrt_pos.mpr hε
  have hh (t) (ht : t ∈ D) (ht₀ : 0 ≤ t) (u : Directions n) : supp z t u ∈ Icc a b :=
    Spatial.support_of_distance (hB t ht).2.1 (fun _ => ((hf t ht).2 _).1) (hr' t ht ht₀) u
  have hab := (hh _ h₀ le_rfl v).1.trans (hh _ h₀ le_rfl v).2
  have hb := ha.trans_le hab
  let k := ((l+1:ℕ):ℝ)
  let C := Spatial.driftBound n p a b M
  have hC : 0 ≤ C := Spatial.driftBound_nonneg _ _ _ ha hb
  obtain ⟨e,E,he,hE,hη⟩ := eta_from_bounds hk hφ hφ₀ hf ha hb hh
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have HE := Entropy.flow_of_normalized (Nat.succ_pos l) hk hφ hφ₀ hs hf
  have hR := distance_continuous hc HE.posh
  let S := rateOn p φ (supp z) (dens (l+1) z)
  have hv : ContinuousOn S (D ×ˢ univ) :=
    ((hφ.comp continuous_snd).continuousOn.mul (HE.conth.rpow_const
      (fun x hx => Or.inl (HE.posh _ hx.1 x.2).ne'))).mul HE.contσ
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
  obtain ⟨q,Q,hq,hQ,hw⟩ := weight_bounds (1-p) ha hab hφ hφ₀
  refine ⟨upperBound k p ε a b Q C E I / q,?_⟩
  intro T hdt hT₀ y
  have hI := hD.ordConnected.out h₀ hdt
  let r (x : ℝ × Directions n) := (B x.1).radii x.2
  have hS (x) (hx : x ∈ slab (Sphere n) T) :
      S x ∈ Icc (q*sigma (l+1) (r x)) (Q*sigma (l+1) (r x)) := by
    have hu := hI hx.1
    rw [show sigma (l+1) (r x) = dens (l+1) z x.1 x.2 from (hB _ hu).2.2 x.2]
    have hσ := ((hf _ hu).1.pos hk x.2).le
    obtain ⟨hl,hh'⟩ := hw _ _ (hh _ hu hx.1.1 x.2)
    exact ⟨mul_le_mul_of_nonneg_right hl hσ,mul_le_mul_of_nonneg_right hh' hσ⟩
  rw [← (hB T hdt).2.2 y]
  refine lemma_2_10 (p:=p) (Nat.succ_pos l) hk hε ha hb hC hE.le hq hQ
    (fun q hq => (hB _ (hI hq.1)).1 q.2)
    (fun q hq => hr' _ (hI hq.1) hq.1.1 q.2) hS
    (hT.mono (prod_mono_left (fun s hs => ⟨hI hs,hs.1⟩)))
    (fun w => hx (mem_univ w)) ?_ (T,y) ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  intro t ht u hu
  have hdt := hI (show t ∈ Icc 0 T from ⟨ht.1.le,ht.2⟩)
  have ht' := hi t hdt ht.1
  obtain ⟨hs',hb',hσ⟩ := hB t hdt
  let e' := Newton.basis (B t) u
  choose L hL hL' using fun i => hφ₁ u (Spatial.axis u e' i) (Spatial.perp u e' i)
  have hG := Spatial.drift_bound (u:=u) p hb' hs' ha (hh t hdt ht.1.le) hL'
  have hz := (hd.differentiableAt (isOpen_interior.mem_nhds ht')).hasDerivAt
  obtain ⟨d,N,hd₁,hN,heq⟩ := Spatial.at_maximum u (B t) hk hφ₀ hε hb' hs' hσ hL hz hf ht'
    (hd' t hdt ht.1.le) hu
  obtain ⟨he₀,hE₀⟩ := hη t hdt ht.1.le
  exact ⟨d,_,_,_,N,hd₁,hh t hdt ht.1.le u,⟨he.le.trans he₀,hE₀⟩,hG,hN,heq⟩

end RadiiFlow.Estimates
