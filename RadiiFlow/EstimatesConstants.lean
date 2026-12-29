module

public import RadiiFlow.EstimatesPositionBounds

/-! # The uniform constants for the nonhomogeneous tests -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ} {u : Directions n} {B : WeakLimit.Support (Ambient n) n}
    {z : ℝ → Spherical.Space n} {t p a b M : ℝ} {D : Set ℝ} {φ : Profile n}

/-- Bounds on the coefficient of σₖ and the coefficient of σₖ/h. -/
theorem weight_bounds (d : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ q Q : ℝ, 0 < q ∧ 0 < Q ∧ ∀ u : Directions n, ∀ h ∈ Icc a b, φ u * h^d ∈ Icc q Q := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let K := (univ : Set (Directions n)) ×ˢ Icc a b
  let f (z : Directions n × ℝ) := φ z.1 * z.2 ^ d
  have hc : ContinuousOn f K := (hφ.comp continuous_fst).continuousOn.mul
    (continuous_snd.continuousOn.rpow_const (fun x hx => Or.inl (ha.trans_le hx.2.1).ne'))
  have hp (x) (hx : x ∈ K) : 0 < f x :=
    mul_pos (hφ₀ _) (Real.rpow_pos_of_pos (ha.trans_le hx.2.1) _)
  have he : K.Nonempty := univ_nonempty.prod (nonempty_Icc.mpr hab)
  obtain ⟨x,hx,hmin⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMinOn he hc
  obtain ⟨y,hy,hmax⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn he hc
  exact ⟨f x,f y,hp x hx,hp y hy,fun u _ hh =>
    ⟨hmin (a:=(u,_)) ⟨mem_univ _,hh⟩,hmax (a:=(u,_)) ⟨mem_univ _,hh⟩⟩⟩

/-- Remark 2.8(1). The upper estimate follows from the quermassintegral
comparison. The lower estimate follows from monotonicity of the entropy. -/
theorem eta_from_support (hk : l+1 ≤ n) (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) φ p (supp z 0) = Entropy.mass (dω n) φ)
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ≤ b) :
    ∃ e E : ℝ, 0 < e ∧ 0 < E ∧ ∀ t ∈ D, 0 ≤ t →
      eta φ (supp z t) (dens (l+1) z t) ∈ Icc e E := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have HE := Entropy.flow_of_normalized (Nat.succ_pos l) hk hφ hφ₀ hs hf
  let w := (dω n).real univ
  let c := Entropy.mass (dω n) φ
  have hw : 0 < w := Entropy.omega_pos _
  have hC : 0 < c := Entropy.mass_pos _ hφ hφ₀
  obtain ⟨v⟩ := directions_nonempty n
  have hb := (HE.posh _ h₀ v).trans_le (hh _ h₀ le_rfl v)
  refine ⟨eta φ (supp z 0) (dens (l+1) z 0), (w*b)^(l+1+1)/w^(l+1)/c, ?_,by positivity,?_⟩
  · exact div_pos (Entropy.mixed_pos (dω n) (Entropy.slice_cont HE.conth h₀) (HE.posh _ h₀)
      (Entropy.slice_cont HE.contσ h₀) ((hf _ h₀).1.pos hk)) hC
  intro t ht ht₀
  refine ⟨Entropy.initial_eta_le (Nat.succ_pos l) hk hφ hφ₀ hD h₀ hs hf hm ht ht₀,?_⟩
  obtain ⟨B,hB,he,hσ⟩ := Entropy.support_of_profile ⟨z t,rfl⟩ (HE.posh _ ht) (hf t ht).1
  have h := Entropy.mean_bound (Nat.succ_pos l) hk hB
  rw [he,hσ] at h
  have hu : (∫ x, supp z t x ∂dω n) ≤ w*b := by
    simpa only [integral_const,smul_eq_mul] using integral_mono
      (Entropy.int_of_cont (μ:=dω n) (Entropy.slice_cont HE.conth ht))
      (integrable_const b) (hh t ht ht₀)
  apply div_le_div_of_nonneg_right _ hC.le
  rw [le_div_iff₀ (pow_pos hw _),mul_comm]
  exact h.trans (pow_le_pow_left₀ (integral_nonneg (fun x => (HE.posh t ht x).le)) hu _)

theorem supports_on (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) :
    ∃ B : ℝ → WeakLimit.Support (Ambient n) n, ∀ t ∈ D, (B t).Strict ∧
      (B t).s = Spatial.extSupport (z t) ∧ ∀ u, sigma (l+1) ((B t).radii u) = dens (l+1) z t u := by
  refine Classical.axiomOfChoice
    (r:=fun t (B : WeakLimit.Support (Ambient n) n) => t ∈ D → B.Strict ∧
      B.s = Spatial.extSupport (z t) ∧ ∀ u, sigma (l+1) (B.radii u) = dens (l+1) z t u) ?_
  intro t
  by_cases ht : t ∈ D
  · obtain ⟨B,hs,hb,hσ⟩ := support_at_time hf ht
    exact ⟨B,fun _ => ⟨hs,hb,hσ⟩⟩
  · exact ⟨Entropy.unitSupport n,fun h => False.elim (ht h)⟩

end RadiiFlow.Estimates
