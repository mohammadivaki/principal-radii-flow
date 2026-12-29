module

public import RadiiFlow.Basic
public import RadiiFlow.LossCrossing

/-! # The eigenvalues in the first display on p. 16

The angle θ is the latitude. Restrict a rotational profile to a great circle
and differentiate sin θ along it. This gives both eigenvalues, with the
transverse eigenvalue of multiplicity n − 1. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Homotopy ChristoffelMinkowski.Spherical

variable {n : ℕ}

def latitude (a u : Sphere n) : ℝ := arcsin ⟪a.val,u.val⟫

def rotational (a : Sphere n) (f : ℝ → ℝ) : Profile n :=
  fun u => f (latitude a u)

theorem latitude_bound (a u : Sphere n) : |latitude a u| ≤ π / 2 :=
  abs_le.mpr ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩

theorem sin_latitude (a u : Sphere n) : sin (latitude a u) = ⟪a.val,u.val⟫ := by
  have hh := abs_real_inner_le_norm a.val u.val
  rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,one_mul] at hh
  exact sin_arcsin (abs_le.mp hh).1 (abs_le.mp hh).2

theorem latitude_cos_pos {a u : Sphere n} (h : |latitude a u| < π / 2) :
    0 < cos (latitude a u) := cos_pos_of_mem_Ioo (abs_lt.mp h)

theorem latitude_circle (a u v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) (t : ℝ) :
    sin (latitude a (circle u v ho t)) =
      cos t * sin (latitude a u) + sin t * ⟪a.val,v.val⟫ := by
  rw [sin_latitude,sin_latitude]
  simp only [circle,inner_add_right,real_inner_smul_right]

theorem latitude_circle_zero (a u v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) :
    latitude a (circle u v ho 0) = latitude a u := by
  have h : circle u v ho 0 = u := by ext; simp [circle]
  rw [h]

private theorem circle_derivatives {b : ℝ → ℝ} {a c : ℝ}
    (hs : ContDiffAt ℝ 2 b 0) (ha : b 0 = a) (hc : 0 < cos a)
    (he : ∀ t, sin (b t) = cos t * sin a + sin t * c) :
    deriv b 0 = c / cos a ∧ deriv (deriv b) 0 = tan a * ((deriv b 0)^2 - 1) := by
  have hb := (hs.differentiableAt (by simp)).hasDerivAt
  have h₂ := ((hs.derivWithin (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero).hasDerivAt
  have hsin (t : ℝ) : HasDerivAt (fun x => sin (b x)) (-sin t * sin a + cos t * c) t := by
    simp_rw [he]
    exact ((hasDerivAt_cos t).mul_const _).fun_add ((hasDerivAt_sin t).mul_const _)
  have heq : (fun t => cos (b t) * deriv b t) =ᶠ[𝓝 (0:ℝ)]
      (fun t => -sin t * sin a + cos t * c) := by
    filter_upwards [hs.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt.sin.unique (hsin t)
  constructor
  · have hh := heq.eq_of_nhds
    simp only [ha,sin_zero,cos_zero,neg_zero,zero_mul,zero_add,one_mul] at hh
    exact (eq_div_iff hc.ne').mpr (by rwa [mul_comm])
  · have hd := (hb.cos.fun_mul h₂).unique
      ((((hasDerivAt_sin 0).fun_neg.mul_const (sin a)).fun_add
        ((hasDerivAt_cos 0).mul_const c)).congr_of_eventuallyEq heq)
    rw [tan_eq_sin_div_cos]
    simp only [ha,sin_zero,cos_zero] at hd
    field_simp
    linarith

theorem radius_away_poles {a u : Sphere n} (h : |latitude a u| < π / 2)
    (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    HasRadius u v ho (rotational a f) (transverse f (latitude a u) +
      (meridian f (latitude a u) - transverse f (latitude a u)) *
      (⟪a.val,v.val⟫ / cos (latitude a u)) ^ 2) := by
  let θ := latitude a u
  let b := fun t => latitude a (circle u v ho t)
  have hc : 0 < cos θ := latitude_cos_pos h
  have ha : b 0 = θ := latitude_circle_zero a u v ho
  have hs : ContDiffAt ℝ 2 b 0 := by
    let g : ℝ → ℝ := fun t => cos t * ⟪a.val,u.val⟫ + sin t * ⟪a.val,v.val⟫
    have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
    have hl := neg_pi_div_two_lt_arcsin.mp (abs_lt.mp h).1
    have hu := arcsin_lt_pi_div_two.mp (abs_lt.mp h).2
    have gh : g 0 = ⟪a.val,u.val⟫ := by simp [g]
    have ge : b = arcsin ∘ g := by
      funext t
      simp only [Function.comp_apply,b,g,latitude,circle,inner_add_right,real_inner_smul_right]
    rw [ge]
    exact (contDiffAt_arcsin (by rw [gh]; exact hl.ne') (by rw [gh]; exact hu.ne)).comp 0
      ((hg.of_le (by simp)).contDiffAt)
  obtain ⟨h₁,h₂⟩ := circle_derivatives hs ha hc (latitude_circle a u v ho)
  refine ⟨fun t => deriv f (b t) * deriv b t, ?_, ?_⟩
  · filter_upwards [hs.eventually (by simp)] with t ht
    exact (hf.differentiable (by simp) (b t)).hasDerivAt.comp t
      (ht.differentiableAt (by simp)).hasDerivAt
  · have hb := (hs.differentiableAt (by simp)).hasDerivAt
    have hb' := ((hs.derivWithin (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasDerivAt
    have hd := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) (b 0)).hasDerivAt
    have hh := (hd.comp 0 hb).fun_mul hb'
    simp only [Function.comp_apply,ha,h₂,h₁] at hh
    convert hh using 1
    dsimp only [rotational,meridian,transverse,θ]
    ring


theorem profile_affine_at_pole {θ : ℝ} (h : |θ| = π / 2) :
    ∃ c : ℝ, ∀ᶠ b in 𝓝 θ, profile b = 1 + c * sin b := by
  rcases le_total 0 θ with ht | ht
  · rw [abs_of_nonneg ht] at h
    rw [h]
    exact ⟨_,near_pole.mono fun _ hx => hx.1⟩
  · rw [abs_of_nonpos ht] at h
    refine ⟨-(axial (π/2) - 1),?_⟩
    have hh : Tendsto (fun b : ℝ => -b) (𝓝 θ) (𝓝 (π / 2)) := by
      rw [← h]
      exact continuous_neg.continuousAt
    filter_upwards [hh.eventually near_pole] with b hb
    have hb' := hb.1
    rw [profile_even,sin_neg] at hb'
    rw [hb']
    ring

theorem radius_at_poles {a u : Sphere n} (h : |latitude a u| = π / 2)
    (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) (ε : ℝ) :
    HasRadius u v ho (rotational a (perturbed ε)) (1 + ε) := by
  obtain ⟨c,hc⟩ := profile_affine_at_pole h
  let A := sin (latitude a u)
  let B := ⟪a.val,v.val⟫
  let b := fun t => latitude a (circle u v ho t)
  have he : b = fun t => arcsin (cos t * A + sin t * B) := by
    funext t
    simp only [b, A, B, sin_latitude,latitude,circle,inner_add_right,real_inner_smul_right]
  have hb : Tendsto b (𝓝 0) (𝓝 (latitude a u)) := by
    have : Continuous b := by rw [he]; fun_prop
    have hb' : b 0 = latitude a u := latitude_circle_zero a u v ho
    exact hb' ▸ this.continuousAt (x := 0)
  have heq : (fun t => rotational a (perturbed ε) (circle u v ho t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => 1 + c * (cos t * A + sin t * B) + ε := by
    filter_upwards [hb.eventually hc] with t ht
    change profile (b t) + ε = _
    rw [ht,latitude_circle]
  refine ⟨fun t => c * (-sin t * A + cos t * B), ?_, ?_⟩
  · filter_upwards [heq.eventually_nhds] with t ht
    exact (((((hasDerivAt_cos t).mul_const A).fun_add
      ((hasDerivAt_sin t).mul_const B)).const_mul c).const_add 1 |>.add_const ε).congr_of_eventuallyEq ht
  · have hd := (((hasDerivAt_sin 0).fun_neg.mul_const A).fun_add
      ((hasDerivAt_cos 0).mul_const B)).const_mul c
    convert hd using 1
    rw [rotational,perturbed,hc.self_of_nhds,sin_zero,cos_zero]
    unfold A
    ring

end RadiiFlow.Loss
