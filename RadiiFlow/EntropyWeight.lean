module

public import RadiiFlow.EntropyComparison

/-! # The normalization of the support and of the weight -/

@[expose] public section
noncomputable section

open Set MeasureTheory ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Entropy

variable {n k : ℕ} {a b c p : ℝ} {D : Set ℝ} {φ h σ : Profile n}
    {H S : ℝ → Profile n}

private theorem integral_div_weight (g : Profile n) (φ : Profile n) (c : ℝ) :
    (∫ u, g u / (c * φ u) ∂dω n) = (∫ u, g u / φ u ∂dω n) / c := by
  rw [← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [div_div,mul_comm c])

theorem mass_weight (φ : Profile n) (c : ℝ) :
    mass (dω n) (fun u => c * φ u) = mass (dω n) φ / c :=
  integral_div_weight (fun _ => 1) _ _

/-- Multiplication of φ by a positive constant leaves the dilation (1.2)
unchanged, including the logarithmic case. -/
theorem scale_weight (hc : 0 < c) (φ h : Profile n) (p : ℝ) :
    scale (dω n) (fun u => c * φ u) p h = scale (dω n) φ p h := by
  unfold scale moment logMoment
  rw [mass_weight,integral_div_weight (fun u => Real.log (h u)),
    integral_div_weight (fun u => h u ^ p),← neg_div,
    div_div_div_cancel_right₀ hc.ne',div_div_div_cancel_right₀ hc.ne']

theorem eta_weight (φ h σ : Profile n) (c : ℝ) :
    RadiiFlow.eta (fun u => c * φ u) h σ = c * RadiiFlow.eta φ h σ := by
  change mixed (dω n) h σ / mass (dω n) (fun u => c * φ u) =
    c * (mixed (dω n) h σ / mass (dω n) φ)
  rw [mass_weight,div_div_eq_mul_div,mul_comm,← mul_div_assoc]

/-- For (1.4) this change of weight is a constant change of time. -/
theorem normalized_weight (c : ℝ) (hf : NormalizedOn k p φ D H S) :
    NormalizedOn k p (fun u => c * φ u) ((fun s : ℝ => c*s) ⁻¹' D)
      (fun s => H (c*s)) (fun s => S (c*s)) := by
  intro t ht
  obtain ⟨hd,hv⟩ := hf (c*t) ht
  refine ⟨hd,fun u => ⟨(hv u).1,?_⟩⟩
  have he : HasDerivWithinAt (fun s => c*s) c ((fun s => c*s) ⁻¹' D) t := by
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt
  have hh := (hv u).2.comp t he (fun _ hs => hs)
  apply hh.congr_deriv
  rw [eta_weight]
  unfold RadiiFlow.speed
  ring

/-- With this choice of weight, η is the spherical average of h σₖ. -/
def unitWeight (φ : Profile n) : Profile n :=
  fun u => (mass (dω n) φ / (dω n).real univ) * φ u

theorem unitWeight_mass (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    mass (dω n) (unitWeight φ) = (dω n).real univ := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) hφ hφ₀
  unfold unitWeight
  rw [mass_weight,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ hm.ne']

theorem eta_unitWeight (hkn : k ≤ n) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hy : ∃ y : Spherical.Space n,
      ⇑(Spherical.Space.S n y) = h)
    (hs : HasDensity k h σ) (ha : 0 < a) (hh : ∀ u, h u ∈ Icc a b) :
    RadiiFlow.eta (unitWeight φ) h σ ∈ Icc (a^(k+1)) (b^(k+1)) := by
  change mixed (dω n) h σ / mass (dω n) (unitWeight φ) ∈ _
  rw [unitWeight_mass hφ hφ₀]
  exact remark_2_8_1 hkn hy hs ha hh

end RadiiFlow.Entropy

