module

public import RadiiFlow.EstimatesMotion
public import RadiiFlow.EstimatesFrame

/-! # Lemmas 2.5 and 2.6 for the classical normalized flow -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ} {u : Directions n} {z : ℝ → Spherical.Space n}
    {t p b : ℝ} {D : Set ℝ} {φ : Profile n}

/-- The differential identity in the rotated principal frame of Lemma 2.5. -/
theorem rho_contact (hk : l+1 ≤ n) (hφ : ∀ x, 0 < φ x) (hφ₁ : LogGradient φ b)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ht : t ∈ interior D) (hz : DifferentiableAt ℝ z t)
    (hm : MaxAt (gradients z) t u) (hg : 1 < gradients z (t,u)) :
    RhoContact (l+1) p φ (supp z) (dens (l+1) z) (gradients z) t u := by
  obtain ⟨B,hB,hb,hσ⟩ := support_at_time hf (interior_subset ht)
  have hh (v) := ((hf t (interior_subset ht)).2 v).1
  obtain ⟨e,i,hp,ha⟩ := Spatial.align u B hb hh hm (zero_lt_one.trans hg)
  let m := gradients z (t,u)
  obtain ⟨A,hA,_⟩ := hφ₁ u (Spatial.axis u e i) (Spatial.perp u e i)
  have hBu : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hi : Spatial.component B.s u e i = supp z t u*m := by rw [ha,axis,Pi.single_eq_same]
  refine ⟨Spatial.normalized u B, Spatial.distanceHessian u B e i m,i,A,
    Spatial.axis u e,Spatial.perp u e,Spatial.positive_normalized u B hB,?_,hA,
    Spatial.support_jet u B e i hb hp ha,Spatial.distance_jet u B e i hb hh hp ha,?_⟩
  · rw [← hσ,← hBu,funext (Spatial.normalized_mul u B)]
  have he : ∀ᶠ s in 𝓝 t, 0 < supp z s u := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    exact ((hf s hs).2 u).1
  have ha' (j) : Spatial.component (Spatial.extSupport (z t)) u e j =
      axis i (supp z t u * gradients z (t,u)) j := by
    rw [← show B.s = Spatial.extSupport (z t) from hb,ha]
  have hw := Spatial.distance_time u e i hz.hasDerivAt he ha'
  rw [Spatial.velocity_value u hz.hasDerivAt hf ht,
    Spatial.velocity_component u B e i hk hφ hb hB hp hσ hi hA hz.hasDerivAt hf ht] at hw
  unfold Dt
  apply (hw.congr_deriv ?_).hasDerivWithinAt
  rw [Spatial.contract_distance u B e i hk hB m,hBu,speed_eq _ _ _ (hh u)]
  unfold m halfSquare rateOn
  ring

theorem classical_uniform_gradient (hkn : l+1 ≤ n) (hp : ((l : ℝ) + 1)+1 ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ b)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) φ p (supp z 0) = Entropy.mass (dω n) φ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t ∈ D, 0 ≤ t → LogGradient (supp z t) γ := by
  apply uniform_gradient hkn hp hφ hφ₀ hφ₁ hD h₀ hi hc hd hf hm
  intro t ht _ u hu hg
  exact rho_contact hkn hφ₀ hφ₁ hf ht (hd.differentiableAt (isOpen_interior.mem_nhds ht)) hu hg

theorem classical_uniform_support_density (hkn : l+1 ≤ n) (hp : ((l : ℝ) + 1)+1 ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ b)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) φ p (supp z 0) = Entropy.mass (dω n) φ) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < c ∧ ∀ t ∈ D, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a b ∧ dens (l+1) z t u ∈ Icc c d := by
  apply uniform_support_density hkn hp hφ hφ₀ hφ₁ hD h₀ hi hc hd hf hm
  intro t ht _ u hu hg
  exact rho_contact hkn hφ₀ hφ₁ hf ht (hd.differentiableAt (isOpen_interior.mem_nhds ht)) hu hg

end RadiiFlow.Estimates
