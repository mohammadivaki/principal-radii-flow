module

public import RadiiFlow.LossContinuation

/-! # Initial values of the rotational equation in height coordinates -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff

private theorem anti {f d : ℝ → ℝ} (hd : ∀ θ, HasDerivAt f (d θ) θ)
    (hp : ∀ θ, d (θ + π) = -d θ) (h0 : f (π / 2) + f (-(π / 2)) = 0)
    (θ : ℝ) : f (θ + π) = -f θ := by
  let g (x : ℝ) := f (x + π) + f x
  have he (x : ℝ) : HasDerivAt g 0 x := by
    have h := ((hd (x + π)).comp x ((hasDerivAt_id' x).add_const π)).fun_add (hd x)
    rw [hp,mul_one,neg_add_cancel] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun x => (he x).differentiableAt)
    (fun x => (he x).deriv) θ (-(π/2))
  unfold g at h
  rw [show -(π/2)+π = π/2 by ring,h0] at h
  exact eq_neg_of_add_eq_zero_left h

theorem profile_periodic : Function.Periodic profile π := by
  have ha := anti axial_deriv (by
    intro θ; rw [radius_periodic θ,cos_add_pi,mul_neg]) (by rw [axial_neg,add_neg_cancel])
  have hb := anti horizontal_deriv (by
    intro θ; rw [radius_periodic θ,sin_add_pi,mul_neg]) (by
      rw [horizontal_neg,horizontal]; simp)
  intro θ
  rw [profile,sin_add_pi,cos_add_pi,ha,hb,profile]
  ring

theorem profile_of_sin_eq {x y : ℝ} (h : sin x = sin y) : profile y = profile x := by
  obtain ⟨m,he | he⟩ := Real.sin_eq_sin_iff.mp h
  · have hy : y = x + ((2 * m : ℤ) : ℝ) * π := by rw [he]; push_cast; ring
    rw [hy,profile_periodic.int_mul (2*m) x]
  · have hy : y = -x + ((2 * m + 1 : ℤ) : ℝ) * π := by rw [he]; push_cast; ring
    rw [hy,profile_periodic.int_mul (2*m+1) (-x),profile_even]

theorem initial_inLatitude {G : Plane → ℝ} {ε : ℝ}
    (hi : ∀ z ∈ Icc (-1:ℝ) 1, G (z,0) = profile (arcsin z) + ε) :
    slice (inLatitude G) 0 = perturbed ε := by
  funext θ
  have h : sin θ ∈ Icc (-1:ℝ) 1 := ⟨neg_one_le_sin _,sin_le_one _⟩
  rw [slice,inLatitude,hi _ h,profile_of_sin_eq (sin_arcsin h.1 h.2).symm,perturbed]

variable {n k : ℕ} {a : Sphere n} {p T : ℝ} {G : Plane → ℝ}

theorem strictly_convex_interval (a : Sphere n) (j : Fin n) (hs : ContDiff ℝ ∞ G)
    (he : RotationalEquation n k p T (inLatitude G)) {ε : ℝ} (hε : 0 < ε)
    (hi : slice (inLatitude G) 0 = perturbed ε) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ r ∈ Ioo 0 t, ExpandsOn k p (rotational a (weight (p+k-1))) (Icc 0 r)
      (solution a G) (density a G k) := by
  have h₀ : Strict a G j 0 := by
    intro u
    have hu := (strict_perturbation hε).2.2 (latitude a u) (latitude_bound a u)
    simp only [solution,rotational,eigenvalues,hi]
    refine ⟨hu.1,fun i => ?_⟩
    unfold spectrum
    split
    · exact hu.2.1
    · exact hu.2.2
  obtain ⟨d,hd,hdr⟩ := (nhdsGT_basis _).mem_iff.mp
    (show {s | Strict a G j s} ∈ 𝓝[>] (0:ℝ) from
      mem_nhdsWithin_of_mem_nhds ((strict_open a hs j).mem_nhds h₀))
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd ht.1)
  obtain ⟨hrd,hrt⟩ := lt_min_iff.mp hr'
  refine ⟨r,⟨hr,hrt⟩,expands_before_contact (j := j) hs he (hrt.trans ht.2) ?_⟩
  intro s h
  rcases h.1.eq_or_lt with h' | h'
  · rwa [← h']
  · exact hdr ⟨h',h.2.trans_lt hrd⟩

end RadiiFlow.Loss
