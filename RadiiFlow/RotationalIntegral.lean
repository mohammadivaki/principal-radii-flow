module

public import RadiiFlow.RotationalRadii
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The integral identity in Firey's conditions

Writing the primitive with the factor h cos θ − h' sin θ removes the
apparent singularity at the poles. The identity also holds for k = n. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real MeasureTheory
open scoped ContDiff

namespace RadiiFlow.Rotational
open Loss

variable {n k : ℕ} {θ : ℝ} {f σ : ℝ → ℝ}

def weight (n : ℕ) (θ : ℝ) := cos θ ^ (n-1) * sin θ

def integral (n : ℕ) (σ : ℝ → ℝ) (θ : ℝ) :=
  ∫ α in θ..(π/2), weight n α * σ α

def gap (n k : ℕ) (σ : ℝ → ℝ) (θ : ℝ) :=
  σ θ - ((n:ℝ)-k) / cos θ ^ n * integral n σ θ

def primitive (n k : ℕ) (f : ℝ → ℝ) (θ : ℝ) :=
  cos θ ^ (n-k) * (cos θ * f θ - sin θ * deriv f θ) ^ k

theorem primitive_eq (hkn : k ≤ n) (f : ℝ → ℝ) (hc : cos θ ≠ 0) :
    primitive n k f θ = cos θ ^ n * parallelRadius f θ ^ k := by
  have he : cos θ * f θ - sin θ * deriv f θ = cos θ * parallelRadius f θ := by
    rw [parallelRadius,ite_eq_right hc,transverse,tan_eq_sin_div_cos]
    field_simp
  rw [primitive,he,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hkn]

theorem Slice.pole (hs : Slice n k f σ) (hk : 0 < k) (hc : cos θ = 0) :
    primitive n k f θ = 0 := by
  rw [primitive,hs.poles θ hc,hc,zero_mul,mul_zero,sub_zero,zero_pow hk.ne',mul_zero]

theorem Slice.primitive_cont (hs : Slice n k f σ) : Continuous (primitive n k f) :=
  (continuous_cos.pow _).mul (((continuous_cos.mul hs.smooth.continuous).sub
    (continuous_sin.mul (contDiff_infty_iff_deriv.mp hs.smooth).2.continuous)).pow _)

theorem Slice.derivative (hs : Slice n k f σ) (hk : 0 < k) (hkn : k ≤ n)
    (hθ : |θ| < π / 2) :
    HasDerivAt (primitive n k f) (-(n:ℝ) * (weight n θ * σ θ)) θ := by
  have hc := (cos_pos_of_mem_Ioo (abs_lt.mp hθ)).ne'
  have he : primitive n k f =ᶠ[𝓝 θ] fun x => cos x ^ n * parallelRadius f x ^ k :=
    (continuous_cos.continuousAt.eventually_ne hc).mono (fun _ hx => primitive_eq hkn f hx)
  have hd := ((hasDerivAt_cos θ).pow n).fun_mul ((parallel_first hs.smooth hc).pow k)
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  have hn := hk.trans_le hkn
  have h₁ : cos θ ^ n = cos θ ^ (n-1) * cos θ := by rw [← pow_succ,Nat.sub_add_cancel hn]
  have h₂ : parallelRadius f θ ^ (k-1) * parallelRadius f θ = parallelRadius f θ ^ k := by
    rw [← pow_succ,Nat.sub_add_cancel hk]
  simp only [Pi.pow_apply]
  rw [weight,tan_eq_sin_div_cos,h₁]
  field_simp
  linear_combination sin θ * hs.formula θ hθ +
    k * sin θ * h₂

/-- The factor 1/n comes from the normalization of σₖ. -/
theorem Slice.integral_eq (hs : Slice n k f σ) (hk : 0 < k) (hkn : k ≤ n)
    (hθ : |θ| ≤ π / 2) :
    (n:ℝ) * integral n σ θ = primitive n k f θ := by
  have hd (x) (hx : x ∈ Ioo θ (π/2)) :
      HasDerivAt (primitive n k f) (-(n:ℝ) * (weight n x * σ x)) x :=
    hs.derivative hk hkn (abs_lt.mpr ⟨(abs_le.mp hθ).1.trans_lt hx.1,hx.2⟩)
  have hi : Continuous (fun x => -(n:ℝ) * (weight n x * σ x)) :=
    continuous_const.mul (((continuous_cos.pow _).mul continuous_sin).mul hs.continuous)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f':=fun x => -(n:ℝ) * (weight n x * σ x)) (abs_le.mp hθ).2
    hs.primitive_cont.continuousOn hd (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,hs.pole hk cos_pi_div_two,zero_sub,neg_mul] at hh
  exact neg_injective hh

theorem Slice.left_zero (hs : Slice n k f σ) (hk : 0 < k) (hkn : k ≤ n) :
    integral n σ (-(π/2)) = 0 := by
  have hh := hs.integral_eq hk hkn (θ:=-(π/2)) (by rw [abs_neg,abs_of_pos (by positivity)])
  rw [hs.pole hk (by rw [cos_neg,cos_pi_div_two])] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (hk.trans_le hkn).ne')

theorem Slice.integral_pos (hs : Slice n k f σ) (hk : 0 < k) (hkn : k ≤ n)
    (hθ : |θ| < π / 2) : 0 < integral n σ θ := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hkn)
  apply pos_of_mul_pos_right _ hn.le
  rw [hs.integral_eq hk hkn hθ.le]
  rcases le_total θ 0 with ht|ht
  · have hm : StrictMonoOn (primitive n k f) (Icc (-(π/2)) 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hs.primitive_cont.continuousOn
      rw [interior_Icc]
      intro x hx
      have hh := abs_lt.mpr ⟨hx.1,hx.2.trans (half_pos pi_pos)⟩
      rw [(hs.derivative hk hkn hh).deriv]
      have hcos := cos_pos_of_mem_Ioo (abs_lt.mp hh)
      have hsin := sin_neg_of_neg_of_neg_pi_lt hx.2 (by linarith [(abs_lt.mp hh).1,pi_pos])
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hn) (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (pow_pos hcos _) hsin) (hs.positive x))
    have hh := hm (left_mem_Icc.mpr (by linarith [pi_pos]))
      ⟨(abs_lt.mp hθ).1.le,ht⟩ (abs_lt.mp hθ).1
    rwa [hs.pole hk (by rw [cos_neg,cos_pi_div_two])] at hh
  · have hm : StrictAntiOn (primitive n k f) (Icc 0 (π/2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hs.primitive_cont.continuousOn
      rw [interior_Icc]
      intro x hx
      have hh := abs_lt.mpr ⟨(neg_lt_zero.mpr (half_pos pi_pos)).trans hx.1,hx.2⟩
      rw [(hs.derivative hk hkn hh).deriv]
      have hcos := cos_pos_of_mem_Ioo (abs_lt.mp hh)
      have hsin := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self pi_pos))
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hn) (mul_pos
        (mul_pos (pow_pos hcos _) hsin) (hs.positive x))
    have hh := hm ⟨ht,(abs_lt.mp hθ).2.le⟩ (right_mem_Icc.mpr (half_pos pi_pos).le)
      (abs_lt.mp hθ).2
    rwa [hs.pole hk cos_pi_div_two] at hh

theorem Slice.gap_eq (hs : Slice n k f σ) (hk : 0 < k) (hkn : k ≤ n) (hθ : |θ| < π/2) :
    gap n k σ θ = ((k:ℝ)/n) * (meridian f θ * parallelRadius f θ ^ (k-1)) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hkn)
  have hc := (cos_pos_of_mem_Ioo (abs_lt.mp hθ)).ne'
  have he := hs.integral_eq hk hkn hθ.le
  rw [primitive_eq hkn f hc] at he
  rw [gap]
  field_simp
  linear_combination cos θ ^ n * hs.formula θ hθ - ((n:ℝ)-k) * he

theorem Slice.gap_pos (hs : Slice n k f σ) (hk : 0 < k) (hkn : k ≤ n)
    (hθ : |θ| < π/2) : 0 < gap n k σ θ := by
  rw [hs.gap_eq hk hkn hθ]
  exact mul_pos (div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (hk.trans_le hkn)))
    (hs.strict _ hθ)

end RadiiFlow.Rotational
