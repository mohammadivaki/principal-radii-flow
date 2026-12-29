module

public import RadiiFlow.LossProfile
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # The rotational radii and their elementary symmetric functions -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

theorem near_pole : ∀ᶠ θ in 𝓝 (π / 2 : ℝ),
    profile θ = 1 + (axial (π / 2) - 1) * sin θ ∧ horizontal θ = cos θ := by
  obtain ⟨a,b,hp,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds radius_near_pole
  filter_upwards [hn] with θ hθ
  have hr : ∀ α ∈ uIcc θ (π / 2), radius α = 1 :=
    fun _ h => hs (uIcc_subset_Icc hθ hp h)
  have HI (g : ℝ → ℝ) :
      (∫ x in θ..(π / 2), radius x * g x) = ∫ x in θ..(π / 2), g x := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [hr x hx, one_mul]
  have hb : horizontal θ = cos θ := by
    rw [horizontal, HI sin, integral_sin, cos_pi_div_two, sub_zero]
  have hc : Continuous (fun x => radius x * cos x) := radius_smooth.continuous.mul continuous_cos
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 θ) (hc.intervalIntegrable θ (π / 2))
  rw [HI cos, integral_cos, sin_pi_div_two] at ha
  change axial θ + (1 - sin θ) = axial (π / 2) at ha
  refine ⟨?_,hb⟩
  rw [profile, hb, ← ha]
  linear_combination sin_sq_add_cos_sq θ

/-- Smoothness up to the two poles in the height coordinate z = sin θ. -/
theorem profile_height_smooth :
    ContDiffOn ℝ ∞ (fun z => profile (arcsin z)) (Icc (-1 : ℝ) 1) := by
  intro z hz
  have hline (c : ℝ) : ContDiffWithinAt ℝ ∞ (fun v => 1 + c * v) (Icc (-1 : ℝ) 1) z :=
    (by fun_prop : ContDiff ℝ ∞ (fun v : ℝ => 1 + c * v)).contDiffAt.contDiffWithinAt
  rcases hz.1.eq_or_lt with he | hlo
  · have hh : Tendsto (fun v => arcsin (-v)) (𝓝[Icc (-1 : ℝ) 1] z) (𝓝 (π / 2)) := by
      have hh := (continuous_arcsin.comp continuous_neg).continuousWithinAt
        (x := z) (s := Icc (-1 : ℝ) 1)
      simpa only [ContinuousWithinAt, Function.comp_def, ← he, neg_neg, arcsin_one] using hh
    refine (hline (-(axial (π/2) - 1))).congr_of_eventuallyEq ?_ (by
      rw [← he, arcsin_neg, arcsin_one, profile_even, profile,sin_pi_div_two,cos_pi_div_two]; ring)
    filter_upwards [hh.eventually near_pole, self_mem_nhdsWithin] with x hx h
    have H := hx.1
    rw [arcsin_neg,profile_even,sin_neg,sin_arcsin h.1 h.2] at H
    rw [H]
    ring
  rcases hz.2.eq_or_lt with he | hhi
  · have hh : Tendsto arcsin (𝓝[Icc (-1 : ℝ) 1] z) (𝓝 (π / 2)) := by
      rw [he,← arcsin_one]
      exact continuous_arcsin.continuousWithinAt
    refine (hline (axial (π/2) - 1)).congr_of_eventuallyEq ?_ (by
      rw [he, arcsin_one, profile, sin_pi_div_two, cos_pi_div_two]; ring)
    filter_upwards [hh.eventually near_pole, self_mem_nhdsWithin] with x hx h
    exact hx.1.trans (by rw [sin_arcsin h.1 h.2])
  exact (profile_smooth.contDiffAt.comp z
    (contDiffAt_arcsin hlo.ne' hhi.ne)).contDiffWithinAt

/-- At the poles all radii agree. -/
def parallelRadius (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if cos θ = 0 then meridian f θ else transverse f θ

theorem parallelRadius_pos {θ : ℝ} (h : |θ| ≤ π / 2) :
    0 < parallelRadius profile θ := by
  rw [parallelRadius]
  rcases h.eq_or_lt with he | ht
  · have hc : cos θ = 0 := by rw [← cos_abs, he, cos_pi_div_two]
    rw [ite_eq_left hc, meridian_profile]
    exact radius_off_belt (by linarith [pi_pos]) h
  · rw [ite_eq_right (cos_pos_of_mem_Ioo (abs_lt.mp ht)).ne']
    exact transverse_pos ht

/-- Strictly convex perturbations, obtained by adding a small ball. -/
def perturbed (ε θ : ℝ) : ℝ := profile θ + ε

theorem perturbed_deriv (ε : ℝ) : deriv (perturbed ε) = deriv profile := by
  funext θ
  rw [(profile_deriv θ).deriv]
  exact ((profile_deriv θ).add_const ε).deriv

theorem perturbed_meridian (ε θ : ℝ) : meridian (perturbed ε) θ = radius θ + ε := by
  rw [meridian,perturbed_deriv,perturbed, (profile_second θ).deriv]
  ring

theorem perturbed_parallel (ε θ : ℝ) :
    parallelRadius (perturbed ε) θ = parallelRadius profile θ + ε := by
  rw [parallelRadius, parallelRadius, perturbed_meridian, meridian_profile]
  split
  · rfl
  · rw [transverse,transverse,perturbed_deriv,perturbed]; ring

theorem strict_perturbation {ε : ℝ} (he : 0 < ε) :
    ContDiff ℝ ∞ (perturbed ε) ∧
    ContDiffOn ℝ ∞ (fun z => perturbed ε (arcsin z)) (Icc (-1:ℝ) 1) ∧
    ∀ θ : ℝ, |θ| ≤ π / 2 → 0 < perturbed ε θ ∧
      0 < meridian (perturbed ε) θ ∧ 0 < parallelRadius (perturbed ε) θ := by
  refine ⟨profile_smooth.add contDiff_const, profile_height_smooth.add contDiffOn_const, ?_⟩
  intro θ hθ
  rw [perturbed_meridian, perturbed_parallel]
  exact ⟨add_pos (profile_pos hθ) he, add_pos_of_nonneg_of_pos (radius_nonneg _) he,
    add_pos (parallelRadius_pos hθ) he⟩

/-- Normalized elementary symmetric polynomial, with the transverse eigenvalue
repeated n − 1 times. -/
def sigma (n k : ℕ) (u v : ℝ) : ℝ :=
  (u ::ₘ Multiset.replicate (n - 1) v).esymm k / (n.choose k : ℝ)

private theorem repeated_subsets (m k : ℕ) (v : ℝ) :
    (Multiset.replicate m v).powersetCard k =
      Multiset.replicate (m.choose k) (Multiset.replicate k v) := by
  apply Multiset.eq_replicate.mpr
  refine ⟨by rw [Multiset.card_powersetCard,Multiset.card_replicate],?_⟩
  intro s hs
  obtain ⟨hle,he⟩ := Multiset.mem_powersetCard.mp hs
  exact Multiset.eq_replicate.mpr ⟨he, fun _ hx =>
    Multiset.eq_of_mem_replicate (Multiset.subset_of_le hle hx)⟩

theorem sigma_formula (n k : ℕ) (hk : 0 < k) (u v : ℝ) :
    sigma n k u v = ((n-1).choose k * v ^ k +
      (n-1).choose (k-1) * (u * v ^ (k-1))) / (n.choose k : ℝ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [sigma, Multiset.esymm, Multiset.powersetCard_cons, repeated_subsets,
    Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    Multiset.prod_cons, Multiset.prod_replicate, nsmul_eq_mul, Nat.succ_sub_one]

theorem sigma_zero_first (n k : ℕ) (hk : 0 < k) (v : ℝ) :
    sigma n k 0 v = ((n-1).choose k : ℝ) / n.choose k * v ^ k := by
  rw [sigma_formula n k hk]
  ring

theorem sigma_pos {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : 0 < sigma n k u v := by
  have hc : 0 < ((n-1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n-1)
  have hd : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  rw [sigma_formula n k hk]
  positivity

theorem initial_sigma_pos {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {θ : ℝ} (hθ : |θ| ≤ π / 2) :
    0 < sigma n k (meridian profile θ) (parallelRadius profile θ) := by
  rw [meridian_profile]
  exact sigma_pos hk hkn (radius_nonneg _) (parallelRadius_pos hθ)

theorem top_sigma_zero {n : ℕ} (hn : 0 < n) :
    sigma n n (meridian profile 0) (parallelRadius profile 0) = 0 := by
  rw [meridian_profile, radius_belt (by rw [abs_zero]; positivity : |(0:ℝ)| ≤ π / 4),
    sigma_zero_first n n hn, Nat.choose_eq_zero_of_lt (by omega : n-1 < n)]
  simp

end RadiiFlow.Loss
