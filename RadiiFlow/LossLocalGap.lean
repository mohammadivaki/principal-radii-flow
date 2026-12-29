module

public import RadiiFlow.LossLocalData
public import RadiiFlow.LossLocalEvolution
public import ChristoffelMinkowski.SupportCriterion

/-! # Testing the equatorial radius by two nearby normal directions

The second derivative computed in Example 4.1 is strictly negative. The
corresponding centered difference has the same sign at some small angle.
This permits using the short-time classical solution directly, without
assuming fourth derivatives of that solution at initial time. -/

@[expose] public section
noncomputable section

namespace RadiiFlow.LossLocal
open Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical Spherical.Newton
open ChristoffelMinkowski.Short ChristoffelMinkowski.Homotopy
open RadiiFlow.Loss

variable {n j k : ℕ} {p : ℝ} {a : Directions n}

private theorem decreasing_right {f : ℝ → ℝ} {b c : ℝ}
    (hf : Equatorial f b c) (hc : c < 0) : ∀ᶠ θ in 𝓝[>] (0:ℝ), f θ < f 0 := by
  have hn := right_negative hf.second hc
  rw [hf.first.deriv] at hn
  obtain ⟨d,hd,h⟩ := (nhdsGT_basis _).mem_iff.mp
    (hn.and (hf.diff.filter_mono nhdsWithin_le_nhds))
  filter_upwards [show Ioo 0 d ∈ 𝓝[>] (0:ℝ) from (nhdsGT_basis _).mem_of_mem hd] with θ hθ
  have hh (t) (ht : t ∈ Ioo (0:ℝ) θ) := h (show t ∈ Ioo (0:ℝ) d from ⟨ht.1,ht.2.trans hθ.2⟩)
  have he : ContinuousOn f (Icc 0 θ) := by
    intro x hx
    rcases hx.1.eq_or_lt with h' | h'
    · subst x; exact hf.first.continuousAt.continuousWithinAt
    · exact (h (show x ∈ Ioo (0:ℝ) d from ⟨h',hx.2.trans_lt hθ.2⟩)).2.continuousAt.continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := exists_deriv_eq_slope f hθ.1 he
    (fun t ht => (hh t ht).2.differentiableWithinAt)
  have hp := (hh u hu).1
  rw [hu'] at hp
  exact lt_of_not_ge fun h' => hp.not_ge (div_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hθ.1.le))

def initialSpeed (n k : ℕ) (p : ℝ) :=
  Loss.speed n k p (Loss.weight (p+k-1)) profile

theorem speed_drop (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), initialSpeed n k p θ < cos θ * initialSpeed n k p 0 := by
  have ha := profile_pos (θ := 0) (by rw [abs_zero]; positivity)
  have hs := ((weight_at_zero (p+k-1)).mul (equatorial_profile.rpow ha (2 - p))).mul
    (symmetricRadius_at_zero n k hk)
  let f := initialSpeed n k p
  have h := hs.add (equatorial_cos.mul (Equatorial.const (-f 0)))
  have ht : meridian f 0 < 0 := meridian_speed_neg hk hkn hp
  have hx := hs.radius_value
  change meridian f 0 = _ at hx
  have hv := hs.value
  change f 0 = _ at hv
  have hh := decreasing_right h (by linarith)
  change ∀ᶠ θ in 𝓝[>] (0:ℝ), f θ + cos θ * -f 0 < f 0 + cos 0 * -f 0 at hh
  filter_upwards [hh] with θ hθ
  change f θ < cos θ * f 0
  rw [cos_zero] at hθ
  linarith

theorem speed_on_belt (n k : ℕ) (p : ℝ) {θ : ℝ} (hθ : |θ| ≤ π / 4) :
    initialSpeed n k p (-θ) = initialSpeed n k p θ := by
  have hn : |-θ| ≤ π / 4 := by rwa [abs_neg]
  have hc := (cos_pos_of_mem_Ioo (abs_lt.mp (show |θ| < π / 2 by linarith [pi_pos]))).ne'
  simp only [initialSpeed,Loss.speed,Loss.weight,Loss.base,cos_neg,profile_even,
    symmetricRadius,meridian_profile,radius_neg,parallelRadius,ite_eq_right hc,
    (profile_belt hθ).2,(profile_belt hn).2]

theorem speed_value (hj : j+1 < n) {φ : Ambient n → ℝ}
    (hφ : ∀ u : Directions n, φ u.val = rotational a (Loss.weight (p+↑(j+1)-1)) u)
    (u : Directions n) :
    baseSpeed (j+1) p φ (support a) u.val = rotational a (initialSpeed n (j+1) p) u := by
  let m : Fin n := ⟨j+1,hj⟩
  obtain ⟨e,he,h⟩ := frame m a u
  have hr : Newton.density (j+1) (support a) u / (n.choose (j+1) : ℝ) =
      symmetricRadius n (j+1) profile (latitude a u) := by
    rw [← polynomial_state,polynomial_diag j he h]
    exact spectrum_sigma m _ _ (j+1)
  rw [baseSpeed,Local.rhs_state,hr,hφ,support_value]
  rfl

def gap (x y z : Directions n) (c : ℝ) (f : Profile n) := f y + f z - 2 * c * f x

theorem gap_test (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Directions n) :
    ∃ (x y z : Directions n) (c : ℝ),
      gap x y z c (rotational a profile) = 0 ∧
      gap x y z c (rotational a (initialSpeed n k p)) < 0 ∧
      ∀ (f : Profile n) (K : Set (Ambient n)), Support.IsSupport K f → 0 ≤ gap x y z c f := by
  obtain ⟨θ,hθ,hd⟩ := ((belt_nhds.filter_mono nhdsWithin_le_nhds).and
    (speed_drop hk hkn hp)).exists
  obtain ⟨_,e,_⟩ := principal_constant a zero_lt_one
  let m : Fin n := ⟨k,hkn⟩
  let x : Directions n := ⟨e m, by rw [Metric.mem_sphere,dist_zero_right]; exact e.norm_eq_one m⟩
  have hx : ⟪a.val,x.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e m).prop
  have ho : ⟪x.val,a.val⟫ = 0 := by rw [real_inner_comm,hx]
  have ht : |θ| ≤ π/2 := by linarith [pi_pos]
  have hl (t : ℝ) (h : |t| ≤ π/2) : latitude a (circle x a ho t) = t := by
    simp only [latitude,circle,inner_add_right,real_inner_smul_right,hx,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,one_pow,mul_zero,zero_add,mul_one]
    exact arcsin_sin (abs_le.mp h).1 (abs_le.mp h).2
  have hx' : latitude a x = 0 := by rw [latitude,hx,arcsin_zero]
  have hn := hl (-θ) (by rwa [abs_neg])
  refine ⟨x,circle x a ho θ,circle x a ho (-θ),cos θ,?_,?_,?_⟩
  · rw [gap,rotational,rotational,rotational,hl θ ht,hn,hx',profile_even,
      (profile_belt hθ).1,profile_zero]
    ring
  · rw [gap,rotational,rotational,rotational,hl θ ht,hn,hx',speed_on_belt n k p hθ]
    linarith
  · intro f K hs
    obtain ⟨w,hw,he⟩ := (hs x).1
    have hu (t : ℝ) : ⟪w,(circle x a ho t).val⟫ ≤ f (circle x a ho t) :=
      (hs _).2 (mem_image_of_mem _ hw)
    have h₁ := hu θ
    have h₂ := hu (-θ)
    simp only [circle,inner_add_right,real_inner_smul_right,cos_neg,sin_neg,he] at h₁ h₂
    simp only [gap,circle,cos_neg,sin_neg]
    linarith

end RadiiFlow.LossLocal
