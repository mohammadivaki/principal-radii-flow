module

public import RadiiFlow.Basic
public import RadiiFlow.EstimatesGradient
public import ChristoffelMinkowski.SupportCriterion

/-! # The passage from the log-gradient estimate to Lemma 2.6 -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric Real
open scoped RealInnerProductSpace
open ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy

namespace RadiiFlow.Estimates

variable {n : ℕ} {p γ a b A B : ℝ} {h σ φ : Profile n}

/-- The gradient estimate evaluated on all unit tangent vectors. -/
def LogGradient (h : Profile n) (γ : ℝ) : Prop :=
  ∀ (u v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0), ∃ d : ℝ,
    HasDerivAt (fun t => log (h (circle u v ho t))) d 0 ∧ |d| ≤ γ

theorem LogGradient.along (hg : LogGradient h γ) (u v : Sphere n)
    (ho : ⟪u.val,v.val⟫ = 0) (t : ℝ) :
    ∃ d, HasDerivAt (fun s => log (h (circle u v ho s))) d t ∧ |d| ≤ γ := by
  let a := circle u v ho t
  let b := circle u v ho (t + π/2)
  have hab : ⟪a.val,b.val⟫ = 0 := by
    simp [a,b,circle,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,ho,show ⟪v.val,u.val⟫ = 0 by rw [real_inner_comm,ho],
      cos_add_pi_div_two,sin_add_pi_div_two]
    ring
  obtain ⟨d,hd,hγ⟩ := hg a b hab
  refine ⟨d,?_,hγ⟩
  have he (s : ℝ) : circle a b hab s = circle u v ho (s+t) := by
    apply Subtype.ext
    simp only [a,b,circle,cos_add,sin_add,sin_pi_div_two,cos_pi_div_two]
    module
  have hd' : HasDerivAt (fun s => log (h (circle a b hab s))) d (t-t) := by
    rwa [sub_self]
  simpa [Function.comp_def,he] using! hd'.comp (h:=fun s => s-t) t ((hasDerivAt_id' t).sub_const t)

theorem LogGradient.arc (hg : LogGradient h γ) (hγ : 0 ≤ γ) (u v : Sphere n)
    (ho : ⟪u.val,v.val⟫ = 0) {t : ℝ} (ht : t ∈ Icc 0 π) :
    log (h (circle u v ho t)) - log (h u) ≤ π*γ := by
  let f := fun s => log (h (circle u v ho s))
  have hf : Differentiable ℝ f := fun s => by
    obtain ⟨_,hd,_⟩ := hg.along u v ho s
    exact hd.differentiableAt
  have h₀ : circle u v ho 0 = u := Subtype.ext (by simp [circle])
  rcases eq_or_lt_of_le ht.1 with hzero | ht'
  · rw [← hzero,h₀,sub_self]
    positivity
  obtain ⟨s,_,he⟩ := exists_deriv_eq_slope f ht' hf.continuous.continuousOn hf.differentiableOn
  obtain ⟨d,hd,hb⟩ := hg.along u v ho s
  change HasDerivAt f d s at hd
  rw [hd.deriv,sub_zero] at he
  have hdiff := (div_le_iff₀ ht').mp (he.ge.trans ((le_abs_self d).trans hb))
  unfold f at hdiff
  rw [h₀,mul_comm γ] at hdiff
  exact hdiff.trans (mul_le_mul_of_nonneg_right ht.2 hγ)

theorem LogGradient.ratio (hg : LogGradient h γ) (hn : 0 < n) (hγ : 0 ≤ γ)
    (hh : ∀ u, 0 < h u) (u w : Sphere n) :
    h w ≤ exp (π*γ) * h u := by
  have hle : log (h w) - log (h u) ≤ π*γ := by
    rcases ChristoffelMinkowski.Approximation.circle_or_parallel u w with
      hu | hu | ⟨v,ho,t,ht,hv⟩
    · rw [hu,sub_self]
      positivity
    · let e := stdOrthonormalBasis ℝ (Tangent u)
      have hd : 0 < Module.finrank ℝ (Tangent u) := by
        let : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp [Ambient]⟩
        have hdim : Module.finrank ℝ (Tangent u) = n :=
          Submodule.finrank_orthogonal_span_singleton (n:=n) (norm_ne_zero_iff.mp (by simp))
        exact hn.trans_eq hdim.symm
      let z := e ⟨0,hd⟩
      let v : Sphere n := ⟨z.val,mem_sphere_zero_iff_norm.mpr (e.norm_eq_one _)⟩
      have ho : ⟪u.val,v.val⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.prop
      have hp : w = circle u v ho π := hu.trans (Subtype.ext (by simp [circle]))
      rw [hp]
      exact hg.arc hγ u v ho ⟨pi_pos.le,le_rfl⟩
    · rw [hv]
      exact hg.arc hγ u v ho ht
  have he := exp_le_exp.mpr (sub_le_iff_le_add.mp hle)
  rwa [exp_log (hh w),exp_add,exp_log (hh u)] at he

/-- By the normalization, a positive constant lying below h is at most 1,
and a constant lying above h is at least 1. -/
theorem moment_comparison (hp : 0 < p) (hφ : ∀ u, 0 < φ u) (hh : ∀ u, 0 < h u)
    (hm : 0 < ∫ u, 1 / φ u ∂dω n)
    (hnorm : (∫ u, h u ^ p / φ u ∂dω n) = ∫ u, 1 / φ u ∂dω n)
    {l L : ℝ} (hl : 0 < l) (hL : 0 < L) (hb : ∀ u, h u ∈ Icc l L) :
    l ≤ 1 ∧ 1 ≤ L := by
  have hi : Integrable (fun u => 1 / φ u) (dω n) := by
    by_contra hn
    exact hm.ne' (integral_undef hn)
  have hi' : Integrable (fun u => h u ^ p / φ u) (dω n) := by
    by_contra hn
    exact hm.ne' (hnorm.symm.trans (integral_undef hn))
  have h₁ := integral_mono (hi.const_mul (l^p)) hi' (fun u => by
    change l^p * (1/φ u) ≤ h u ^ p / φ u
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (rpow_le_rpow hl.le (hb u).1 hp.le) (hφ u).le)
  have h₂ := integral_mono hi' (hi.const_mul (L^p)) (fun u => by
    change h u ^ p / φ u ≤ L^p * (1/φ u)
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (rpow_le_rpow (hh u).le (hb u).2 hp.le) (hφ u).le)
  rw [integral_const_mul,hnorm] at h₁ h₂
  constructor
  · apply (rpow_le_rpow_iff hl.le zero_le_one hp).mp
    rw [one_rpow]
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact h₁) hm
  · apply (rpow_le_rpow_iff zero_le_one hL.le hp).mp
    rw [one_rpow]
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact h₂) hm

theorem support_bound (hg : LogGradient h γ) (hn : 0 < n) (hγ : 0 ≤ γ)
    (hp : 0 < p) (hφ : ∀ u, 0 < φ u) (hh : ∀ u, 0 < h u)
    (hm : 0 < ∫ u, 1 / φ u ∂dω n)
    (hnorm : (∫ u, h u ^ p / φ u ∂dω n) = ∫ u, 1 / φ u ∂dω n)
    (u : Sphere n) : h u ∈ Icc (exp (π*γ))⁻¹ (exp (π*γ)) := by
  let K := exp (π*γ)
  have hK : 0 < K := exp_pos _
  have hx := hh u
  have hb (v : Sphere n) : h v ∈ Icc (h u / K) (K * h u) :=
    ⟨(div_le_iff₀ hK).mpr (by rw [mul_comm]; exact hg.ratio hn hγ hh v u),
      hg.ratio hn hγ hh u v⟩
  obtain ⟨h₁,h₂⟩ := moment_comparison hp hφ hh hm hnorm
    (div_pos hx hK) (mul_pos hK hx) hb
  exact ⟨(inv_le_iff_one_le_mul₀ hK).mpr (by rwa [mul_comm]), by simpa using (div_le_iff₀ hK).mp h₁⟩

/-- Lemma 2.6, on each time slice. The constants are independent of time. -/
theorem lemma_2_6 (hg : LogGradient h γ) (hn : 0 < n) (hγ : 0 ≤ γ)
    (hp : 1 ≤ p) (ha : 0 < a) (hφ : ∀ u, φ u ∈ Icc a b) (hh : ∀ u, 0 < h u)
    (hm : 0 < ∫ u, 1 / φ u ∂dω n)
    (hnorm : (∫ u, h u ^ p / φ u ∂dω n) = ∫ u, 1 / φ u ∂dω n)
    (hσ : ∀ u, 0 < σ u) (hr : ∀ u, rate p (φ u) (h u) (σ u) ∈ Icc A B)
    (u : Sphere n) :
    h u ∈ Icc (exp (π*γ))⁻¹ (exp (π*γ)) ∧
    σ u ∈ Icc (A/(b*((exp (π*γ))⁻¹)^(1-p))) (B/(a*(exp (π*γ))^(1-p))) := by
  have hp' := sub_nonpos.mpr hp
  have hu := support_bound hg hn hγ (zero_lt_one.trans_le hp)
    (fun v => ha.trans_le (hφ v).1) hh hm hnorm u
  have hb := ha.trans_le ((hφ u).1.trans (hφ u).2)
  have he := exp_pos (π*γ)
  obtain ⟨hl,hh'⟩ := hr u
  unfold rate at hl hh'
  refine ⟨hu, (div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ (by positivity)).mpr ?_⟩
  · rw [mul_comm (σ u)]
    exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul (hφ u).2
      (rpow_le_rpow_of_nonpos (inv_pos.mpr he) hu.1 hp')
      (rpow_pos_of_pos (hh u) _).le hb.le) (hσ u).le)
  · rw [mul_comm (σ u)]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (hφ u).1
      (rpow_le_rpow_of_nonpos (hh u) hu.2 hp')
      (rpow_pos_of_pos he _).le (ha.trans_le (hφ u).1).le) (hσ u).le) hh'

end RadiiFlow.Estimates
