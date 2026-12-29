module

public import RadiiFlow.EstimatesSpeedJet

/-! # The uniform curvature bounds of Lemma 2.7 for the normalized flow -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ} {z : ℝ → Spherical.Space n} {p c : ℝ} {D : Set ℝ}

/-- The product attains its minimum in a least principal direction, including
at a multiple eigenvalue. The constant lower support gives (2.4) there. -/
theorem lower_support_evolution (hk : l+1 ≤ n) (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hcond : ∀ x, c ≤ rootCoefficient (p + ((l+1:ℕ):ℝ) - 1) f x)
    (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p (Spherical.Space.S n f) D (supp z) (dens (l+1) z)) :
    LowerSupportEvolution (l+1) p c (Spherical.Space.S n f) D z := by
  intro t ht ht₀ x ξ hx hm
  obtain ⟨B,hB,hb,hσ⟩ := support_at_time hf (interior_subset ht)
  let u := x.val.1
  let i : Fin n := ⟨0,(Nat.succ_pos l).trans_le hk⟩
  have he (v : Directions n) : B.s v.val = supp z t v := by rw [hb]; exact extend_dir _ _
  have hl (v : Directions n) (j : Fin n) : ξ ≤ B.s v.val * B.radii v j := by
    let y := Least.principalAxis v B j
    have hu := hm (t,y) ⟨⟨ht₀.le,le_rfl⟩,mem_univ _⟩
    change ξ ≤ supp z t v * directionalRadius (z t) (Least.principalAxis v B j) at hu
    rwa [Least.radius_principal v B j hb, ← he] at hu
  have hax : ξ = B.s u.val * B.radii u i := by
    apply le_antisymm (hl u i)
    rw [← hx,he]
    change supp z t u * B.radii u i ≤ supp z t u * directionalRadius (z t) x
    apply mul_le_mul_of_nonneg_left _ (((hf t (interior_subset ht)).2 u).1.le)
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
  exact Least.viscosity u B i l f hφ hcond hk hB hb hσ
    (hd.differentiableAt (isOpen_interior.mem_nhds ht)).hasDerivAt hf ht ht₀ hax hm hl

/-- Lemma 2.7, using the second proof, for a classical normalized solution. -/
theorem classical_uniform_curvatures (hkn : l+1 ≤ n) (hp : ((l : ℝ)+1)+1 ≤ p)
    (f : Spherical.Space n) (hφ₀ : ∀ u, 0 < Spherical.Space.S n f u)
    (hroot : PositiveRoot (p + ((l+1:ℕ):ℝ) - 1) (Spherical.Space.S n f))
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p (Spherical.Space.S n f) D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) (Spherical.Space.S n f) p (supp z 0) =
      Entropy.mass (dω n) (Spherical.Space.S n f)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  have hq : 0 < p + ((l+1:ℕ):ℝ) -1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) l]
  obtain ⟨c,hc₀,hcond⟩ := condition_2_3 f hq hφ₀ hroot
  obtain ⟨b,hb⟩ := gradient_bounded hφ₀
  have hφ₁ := gradient_to_log hφ₀ hb
  refine uniform_curvatures hkn hp (Spherical.Space.S n f).continuous hφ₀ hφ₁ hD h₀ hi hc hd hf hm ?_
    hc₀ (lower_support_evolution hkn f hφ₀ hcond hd hf)
  intro t ht _ u hu hg
  exact rho_contact hkn hφ₀ hφ₁ hf ht (hd.differentiableAt (isOpen_interior.mem_nhds ht)) hu hg

end RadiiFlow.Estimates
