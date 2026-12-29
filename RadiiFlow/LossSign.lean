module

public import RadiiFlow.LossRadii
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The initial time derivative of the meridian radius at the equator -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss
open Real Set Filter Topology
open scoped ContDiff

/-- At the equator the functions in the differentiated equation are even. -/
structure Equatorial (f : ℝ → ℝ) (a c : ℝ) : Prop where
  value : f 0 = a
  diff : ∀ᶠ x in 𝓝 (0:ℝ), DifferentiableAt ℝ f x
  first : HasDerivAt f 0 0
  second : HasDerivAt (deriv f) c 0

namespace Equatorial
variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem congr (hf : Equatorial f a c) (h : g =ᶠ[𝓝 (0:ℝ)] f) : Equatorial g a c := by
  refine ⟨h.eq_of_nhds.trans hf.value, ?_, hf.first.congr_of_eventuallyEq h,
    hf.second.congr_of_eventuallyEq h.deriv⟩
  filter_upwards [h.eventually_nhds,hf.diff] with x hx hd
  exact hd.congr_of_eventuallyEq hx

theorem const (a : ℝ) : Equatorial (fun _ => a) a 0 := by
  refine ⟨rfl, Eventually.of_forall fun _ => differentiableAt_const _, hasDerivAt_const _ _, ?_⟩
  simp only [deriv_const']
  exact hasDerivAt_const _ _

theorem add (hf : Equatorial f a c) (hg : Equatorial g b d) :
    Equatorial (fun x => f x + g x) (a+b) (c+d) := by
  refine ⟨by rw [hf.value,hg.value], ?_, by simpa using hf.first.fun_add hg.first, ?_⟩
  · filter_upwards [hf.diff,hg.diff] with x hx hy using hx.add hy
  · apply (hf.second.fun_add hg.second).congr_of_eventuallyEq
    filter_upwards [hf.diff,hg.diff] with x hx hy
    exact (hx.hasDerivAt.fun_add hy.hasDerivAt).deriv

theorem mul (hf : Equatorial f a c) (hg : Equatorial g b d) :
    Equatorial (fun x => f x * g x) (a*b) (c*b+a*d) := by
  refine ⟨by rw [hf.value,hg.value], ?_, by simpa using hf.first.fun_mul hg.first, ?_⟩
  · filter_upwards [hf.diff,hg.diff] with x hx hy using hx.mul hy
  · have H := (hf.second.fun_mul hg.first).fun_add (hf.first.fun_mul hg.second)
    simp only [hf.value,hg.value, zero_mul,mul_zero,add_zero,zero_add] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [hf.diff,hg.diff] with x hx hy
    exact (hx.hasDerivAt.fun_mul hy.hasDerivAt).deriv

theorem rpow (hf : Equatorial f a c) (ha : 0 < a) (q : ℝ) :
    Equatorial (fun x => f x ^ q) (a^q) (c*q*a^(q-1)) := by
  have hp : 0 < f 0 := hf.value.symm ▸ ha
  have he : ∀ᶠ x in 𝓝 (0:ℝ), 0 < f x :=
    hf.first.continuousAt.eventually (lt_mem_nhds hp)
  refine ⟨by rw [hf.value], ?_, ?_, ?_⟩
  · filter_upwards [hf.diff,he] with x hx hx'
    exact (hx.hasDerivAt.rpow_const (Or.inl hx'.ne')).differentiableAt
  · simpa only [zero_mul] using hf.first.rpow_const (p := q) (Or.inl hp.ne')
  · have H := (hf.second.mul_const q).fun_mul
      (hf.first.rpow_const (p := q - 1) (Or.inl hp.ne'))
    simp only [hf.value,zero_mul,mul_zero,add_zero] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [hf.diff,he] with x hx hx'
    exact (hx.hasDerivAt.rpow_const (Or.inl hx'.ne')).deriv

theorem power (hf : Equatorial f a c) (ha : 0 < a) (q : ℕ) :
    Equatorial (fun x => f x ^ q) (a^q) (c*q*(a^q/a)) := by
  simpa only [rpow_sub_one ha.ne',rpow_natCast] using hf.rpow ha q

theorem radius_value (hf : Equatorial f a c) : meridian f 0 = c + a := by
  rw [meridian, hf.second.deriv, hf.value]

end Equatorial

theorem equatorial_cos : Equatorial cos 1 (-1) := by
  refine ⟨cos_zero, Eventually.of_forall fun x => differentiableAt_cos, ?_, ?_⟩
  · simpa using hasDerivAt_cos 0
  · rw [show deriv cos = -sin from funext fun _ => Real.deriv_cos]
    simpa using (hasDerivAt_sin 0).neg

/-- The example uses φ = (cos² θ + 1/2)^(p+k−1). -/
def base (θ : ℝ) : ℝ := cos θ ^ 2 + 1 / 2
def weight (q θ : ℝ) : ℝ := base θ ^ q

theorem base_pos (θ : ℝ) : 0 < base θ := by unfold base; positivity

theorem weight_pos (q θ : ℝ) : 0 < weight q θ := rpow_pos_of_pos (base_pos θ) q

theorem weight_smooth (q : ℝ) : ContDiff ℝ ∞ (weight q) := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  exact (contDiffAt_rpow_const_of_ne (p := q) (base_pos θ).ne').comp θ
    (by unfold base; fun_prop : ContDiffAt ℝ ∞ base θ)

theorem base_at_zero : Equatorial base (3/2) (-2) := by
  have hh := (equatorial_cos.power zero_lt_one 2).add (Equatorial.const (1/2))
  norm_num at hh
  exact hh

theorem weight_at_zero (q : ℝ) :
    Equatorial (weight q) ((3 / 2 : ℝ)^q) (-2*q*(3/2:ℝ)^(q-1)) :=
  base_at_zero.rpow (by norm_num) q

theorem weight_condition {q : ℝ} (hq : 0 < q) :
    deriv (weight q) 0 = 0 ∧ meridian (fun θ => weight q θ ^ (1 / q : ℝ)) 0 < 0 := by
  have h : (fun θ => weight q θ ^ (1 / q : ℝ)) = base := by
    funext θ
    rw [weight, ← rpow_mul (base_pos θ).le, mul_one_div_cancel hq.ne', rpow_one]
  rw [h, base_at_zero.radius_value, (weight_at_zero q).first.deriv]
  norm_num

theorem weight_sign {q : ℝ} (hq : 0 < q) :
    deriv (deriv (weight q)) 0 + q * weight q 0 < 0 := by
  rw [(weight_at_zero q).second.deriv, (weight_at_zero q).value,
    rpow_sub_one (by norm_num : (3/2:ℝ) ≠ 0)]
  have hp := mul_pos hq (rpow_pos_of_pos (by norm_num : (0:ℝ) < 3/2) q)
  linarith

theorem belt_nhds : ∀ᶠ θ in 𝓝 (0:ℝ), |θ| ≤ π / 4 := by
  filter_upwards [Icc_mem_nhds (by linarith [pi_pos] : -(π / 4) < 0)
    (by positivity : 0 < π / 4)] with θ hθ using abs_le.mpr hθ

theorem equatorial_profile : Equatorial profile (profile 0) (-profile 0) := by
  refine ⟨rfl, Eventually.of_forall fun x => (profile_deriv x).differentiableAt, ?_, ?_⟩
  · simpa using profile_deriv 0
  · have h := profile_second 0
    rw [radius_belt (by rw [abs_zero]; positivity : |(0:ℝ)| ≤ π / 4), zero_sub] at h
    exact h

theorem equatorial_meridian : Equatorial (meridian profile) 0 0 := by
  apply (Equatorial.const 0).congr
  filter_upwards [belt_nhds] with θ h
  exact (meridian_profile θ).trans (radius_belt h)

private theorem tan_deriv {θ : ℝ} (hc : cos θ ≠ 0) : HasDerivAt tan (1 + tan θ ^ 2) θ := by
  convert hasDerivAt_tan hc using 1
  rw [tan_eq_sin_div_cos]
  field_simp
  linarith [sin_sq_add_cos_sq θ]

/-- First latitude derivative of ζ₂ on p. 16. -/
theorem parallel_first {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {θ : ℝ} (hc : cos θ ≠ 0) :
    HasDerivAt (parallelRadius f)
      (tan θ * (parallelRadius f θ - meridian f θ)) θ := by
  have he : parallelRadius f =ᶠ[𝓝 θ] transverse f := by
    filter_upwards [continuous_cos.continuousAt.eventually_ne hc] with x hx
    rw [parallelRadius,ite_eq_right hx]
  have h₁ := (hf.differentiable (by simp) θ).hasDerivAt
  have h₂ := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) θ).hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h₁.fun_sub ((tan_deriv hc).fun_mul h₂) using 1
  · rfl
  rw [he.eq_of_nhds,transverse,meridian]
  ring

/-- Second latitude derivative of ζ₂ on p. 16. -/
theorem parallel_second {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {θ : ℝ} (hc : cos θ ≠ 0) :
    HasDerivAt (deriv (parallelRadius f))
      ((1 + 2 * tan θ ^ 2) * (parallelRadius f θ - meridian f θ) -
        tan θ * deriv (meridian f) θ) θ := by
  have he : deriv (parallelRadius f) =ᶠ[𝓝 θ]
      fun x => tan x * (parallelRadius f x - meridian f x) := by
    filter_upwards [continuous_cos.continuousAt.eventually_ne hc] with x hx
    exact (parallel_first hf hx).deriv
  have hm : ContDiff ℝ ∞ (meridian f) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.add hf
  have hd := (hm.differentiable (by simp) θ).hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (tan_deriv hc).fun_mul ((parallel_first hf hc).fun_sub hd) using 1
  ring

theorem equatorial_parallel : Equatorial (parallelRadius profile) (profile 0) (profile 0) := by
  have hc : cos 0 ≠ 0 := by simp
  have h₀ : parallelRadius profile 0 = profile 0 := by simp [parallelRadius,transverse]
  refine ⟨h₀,?_,?_,?_⟩
  · filter_upwards [continuous_cos.continuousAt.eventually_ne hc] with x hx
    exact (parallel_first profile_smooth hx).differentiableAt
  · simpa only [tan_zero,zero_mul] using parallel_first profile_smooth hc
  · simpa [h₀,equatorial_meridian.value] using parallel_second profile_smooth hc

def symmetricRadius (n k : ℕ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sigma n k (meridian f θ) (parallelRadius f θ)

/-- At the equator ζ₁ and its first two derivatives vanish, and ζ₂'' = ζ₂. -/
theorem symmetricRadius_at_zero (n k : ℕ) (hk : 0 < k) :
    Equatorial (symmetricRadius n k profile) (symmetricRadius n k profile 0)
      (k * symmetricRadius n k profile 0) := by
  have hp := profile_pos (θ := 0) (by rw [abs_zero]; positivity)
  have he := (Equatorial.const (((n-1).choose k : ℝ) / n.choose k)).mul
    (equatorial_parallel.power hp k)
  have h0 := equatorial_meridian.value
  have h₀ : symmetricRadius n k profile 0 =
      ((n-1).choose k : ℝ) / n.choose k * profile 0 ^ k := by
    rw [symmetricRadius,h0,sigma_zero_first n k hk,equatorial_parallel.value]
  rw [h₀]
  rw [show 0 * profile 0 ^ k + ((n-1).choose k : ℝ) / n.choose k *
      (profile 0 * (k : ℝ) * (profile 0 ^ k / profile 0)) =
      (k : ℝ) * (((n-1).choose k : ℝ) / n.choose k * profile 0 ^ k) by
        rw [mul_right_comm (profile 0) (k:ℝ),mul_div_cancel₀ _ hp.ne']; ring] at he
  apply he.congr
  filter_upwards [belt_nhds] with θ h
  rw [symmetricRadius,meridian_profile,radius_belt h,sigma_zero_first n k hk]


/-- Right-hand side of (4.1), in latitude coordinates. -/
def speed (n k : ℕ) (p : ℝ) (φ f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  φ θ * f θ ^ (2 - p) * symmetricRadius n k f θ

/-- Last displayed evolution identity of Example 4.1 evaluated at (0,0). -/
theorem meridian_speed (n k : ℕ) (hk : 0 < k) (p : ℝ) {φ : ℝ → ℝ} {a c : ℝ}
    (hφ : Equatorial φ a c) :
    meridian (speed n k p φ profile) 0 =
      symmetricRadius n k profile 0 * profile 0 ^ (2-p) * (c + (p+k-1) * a) := by
  have hp := profile_pos (θ := 0) (by rw [abs_zero]; positivity)
  have he := (hφ.mul (equatorial_profile.rpow hp (2 - p))).mul
    (symmetricRadius_at_zero n k hk)
  unfold speed
  rw [he.radius_value, rpow_sub_one hp.ne']
  field_simp
  ring

theorem meridian_speed_neg {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {p : ℝ} (hp : 0 < p+k-1) :
    meridian (speed n k p (weight (p+k-1)) profile) 0 < 0 := by
  let q := p + k - 1
  have hφ := weight_at_zero q
  have hneg := weight_sign hp
  change deriv (deriv (weight q)) 0 + q * weight q 0 < 0 at hneg
  rw [hφ.value, hφ.second.deriv] at hneg
  change meridian (speed n k p (weight q) profile) 0 < 0
  rw [meridian_speed n k hk p hφ]
  have hθ : |(0 : ℝ)| ≤ π / 2 := by rw [abs_zero]; positivity
  exact mul_neg_of_pos_of_neg (mul_pos (initial_sigma_pos hk hkn hθ)
    (rpow_pos_of_pos (profile_pos hθ) _)) hneg

end RadiiFlow.Loss
