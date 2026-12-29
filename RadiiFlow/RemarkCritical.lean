module

public import RadiiFlow.RemarkSupport
public import RadiiFlow.EstimatesClassical

/-! # Remark 2.8(3) for p = k + 1

The reaction in the evolution of φ h^(1−p) σₖ vanishes identically.
The upper bound follows from the initial maximum. We can therefore
apply the gradient estimate before bounding η. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Remark
open Estimates Parabolic

variable {n k l : ℕ} {p t T b : ℝ} {D : Set ℝ} {φ : Profile n} {H S : ℝ → Profile n}
  {z : ℝ → Spherical.Space n}

private theorem rate_upper (hk : k+1 ≤ n) (hp : ((k:ℝ)+1) + 1 = p)
    (hφ : ∀ u, 0 < φ u) (F : NormalizedOn (k+1) p φ (Icc 0 T) H S)
    (hc : ContinuousOn (rateOn p φ H S) (slab (Sphere n) T))
    (h₀ : ∀ u, rateOn p φ H S (0,u) ≤ b)
    (hj : ∀ t ∈ Ioc 0 T, ∀ u,
    ∃ (r w : Fin n → ℝ), (∀ i, 0 < r i) ∧ S t u = sigma (k+1) r ∧
      HasDerivAt (fun s => S s u)
        (fderiv ℝ (pk (k+1)) r w / (n.choose (k+1) : ℝ)) t ∧
      ∀ i, ∃ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
        Homotopy.HasRadius u v ho (H t) (r i) ∧
        Homotopy.HasRadius u v ho (fun z => speed p (φ z) (H t z) (S t z))
          (w i + eta φ (H t) (S t) * r i)) :
    ∀ z ∈ slab (Sphere n) T, rateOn p φ H S z ≤ b := by
  refine upper_barrier hc h₀ ?_
  intro t ht u hm _
  let V := fun z => speed p (φ z) (H t z) (S t z)
  let q := rateOn p φ H S (t,u)
  let E := eta φ (H t) (S t)
  have hH := (F t ⟨ht.1.le,ht.2⟩).2
  obtain ⟨r,w,hr,hσ,hd,hv⟩ := hj t ht u
  have hdH := (hH u).2.mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (Ico_mem_nhdsLT ht.1) fun _ hx => ⟨hx.1,hx.2.le.trans ht.2⟩)
  have he (z) : V z = rateOn p φ H S (t,z) * H t z := speed_eq _ _ _ (hH z).1
  have heq : V u = q * H t u := he u
  have hfac := (mul_pos (hφ u) (Real.rpow_pos_of_pos (hH u).1 (1-p))).le
  have hden : 0 ≤ (n.choose (k+1) : ℝ) := by positivity
  have hdq := rate_derivative (h:=fun s => H s u) (p:=p) (f:=φ u) (E:=E) (K:=(k:ℝ)+1)
    (hH u).1 hdH hd
  refine ⟨_,hdq,?_⟩
  have hrx (m : ℝ) : reaction ((k:ℝ)+1) p E m = 0 := by rw [reaction,← hp]; ring
  rw [hrx,add_zero]
  apply mul_nonpos_of_nonneg_of_nonpos hfac
  apply sub_nonpos.mpr
  rw [hσ,← radial_derivative,← hσ]
  apply div_le_div_of_nonneg_right _ hden
  apply derivative_mono hk hr
  intro i
  obtain ⟨v,ho,hrv,hwv⟩ := hv i
  have hle (z) : V z - q * H t z ≤ V u - q * H t u := by
    rw [heq,sub_self,he]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (hm z) (hH z).1.le)
  have h := radius_difference hwv (radius_scale q hrv) hle
  change w i + E * r i ≤ q * r i + (V u - q * H t u) at h
  change w i ≤ (q-E)*r i
  rw [heq] at h
  linarith

theorem critical_gradient (hkn : l+1 ≤ n) (hp : ((l : ℝ) + 1)+1 = p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ b)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t ∈ D, 0 ≤ t → LogGradient (supp z t) γ := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have he := Entropy.flow_of_normalized (Nat.succ_pos l) hkn hφ hφ₀ hs hf
  let q := rateOn p φ (supp z) (dens (l+1) z)
  have hq : ContinuousOn q (D ×ˢ univ) :=
    ((hφ.comp continuous_snd).continuousOn.mul (he.conth.rpow_const
      (fun x hx => Or.inl (he.posh _ hx.1 x.2).ne'))).mul he.contσ
  have hq₀ : Continuous (fun u => q (0,u)) :=
    hq.comp_continuous (continuous_const.prodMk continuous_id) (fun u => ⟨h₀,mem_univ _⟩)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hq₀.continuousOn
  let C := q (0,y)
  have hC : 0 < C :=
    mul_pos (mul_pos (hφ₀ y) (Real.rpow_pos_of_pos (he.posh _ h₀ y) _)) ((hf _ h₀).1.pos hkn y)
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
  obtain ⟨V,hV⟩ := gradient_bounded (f:=z 0) (fun u => ((hf 0 h₀).2 u).1)
  have hh (t) (ht : t ∈ D) (u) := ((hf t ht).2 u).1
  have hp' : ((l+1:ℕ):ℝ)+1 ≤ p := by simpa using hp.le
  refine ⟨gradientBound (l+1:ℕ) p (C/φ v) b V,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro T hT hT₀
  apply gradient_to_log (hh T hT)
  have hsub := hD.ordConnected.out h₀ hT
  have H : NormalizedOn (l+1) p φ (Icc 0 T) (supp z) (dens (l+1) z) :=
    fun s hst => ⟨(hf s (hsub hst)).1, fun w =>
      ⟨hh s (hsub hst) w, ((hf s (hsub hst)).2 w).2.mono hsub⟩⟩
  have hg (x) (hx : x ∈ slab (Sphere n) T) : 0 ≤ gradients z x :=
    div_nonneg (norm_nonneg _) (hh _ (hsub hx.1) _).le
  have hu : ∀ x ∈ slab (Sphere n) T, q x ≤ C := by
    refine rate_upper hkn hp hφ₀ H (hq.mono (prod_mono_left hsub)) (fun w => hy (mem_univ w)) ?_
    intro r hr
    have hr' := hi r (hsub ⟨hr.1.le,hr.2⟩) hr.1
    exact variation hf hr' (hd.differentiableAt (isOpen_interior.mem_nhds hr'))
  intro u
  apply lemma_2_5_normalized (g:=gradients z) hkn hp' (hφ₀ v) (fun w => hv (mem_univ w))
    hφ₁ H hC hu hg ((gradient_continuous hc hh).mono (prod_mono_left hsub)) hV _
    (T,u) ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  intro t ht w hw hw'
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  have hI := hi _ (hsub ht') ht.1
  exact (rho_contact hkn hφ₀ hφ₁ hf hI (hd.differentiableAt
    (isOpen_interior.mem_nhds hI)) hw hw').gradient hkn ht H hw
    (fun y => hg (t,y) ⟨ht',mem_univ _⟩) (zero_lt_one.trans hw')

/-- The alternative argument for Lemma 2.2, with both support and η
bounded. The geometric comparison carries the factor ωₙ / ∫ 1/φ. -/
theorem remark_2_8_3 (hkn : l+1 ≤ n) (hp : ((l : ℝ) + 1)+1 ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ b)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) φ p (supp z 0) = Entropy.mass (dω n) φ) :
    let c := (dω n).real univ / Entropy.mass (dω n) φ
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ D, 0 ≤ t → (∀ u, supp z t u ∈ Icc a b) ∧
      eta φ (supp z t) (dens (l+1) z t) ∈ Icc (a^(l+1+1)*c) (b^(l+1+1)*c) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  rcases hp.eq_or_lt with hp|hp
  · obtain ⟨γ,hγ,hg⟩ := critical_gradient hkn hp hφ hφ₀ hφ₁ hD h₀ hi hc hd hf
    have hflow := Entropy.flow_of_normalized (Nat.succ_pos l) hkn hφ hφ₀ hs hf
    let K := Real.exp (Real.pi*γ)
    have hK : 0 < K := Real.exp_pos _
    refine ⟨K⁻¹,K,inv_pos.mpr hK,fun t ht ht₀ => ?_⟩
    have hcst := Entropy.moment_conserved hflow ht₀ (hD.ordConnected.out h₀ ht) hm
    have hh := support_bound (hg t ht ht₀) ((Nat.succ_pos l).trans_le hkn) hγ.le
      (by linarith [Nat.cast_nonneg (α:=ℝ) l] : 0 < p) hφ₀ (hflow.posh t ht)
      (Entropy.mass_pos (dω n) hφ hφ₀) hcst
    exact ⟨hh,Entropy.eta_comparison hkn hφ hφ₀ ⟨z t,rfl⟩ (hf t ht).1 (inv_pos.mpr hK) hh⟩
  · exact supercritical (Nat.succ_pos l) hkn (by simpa using hp) hφ hφ₀ hD h₀ hs hf hm

/-- Lemma 2.2 for smooth positive φ, using only the alternative argument
when p ≥ k + 1. -/
theorem lemma_2_2_alternative (hk : 0 < k) (hkn : k ≤ n) (hp : (k : ℝ)+1 ≤ p)
    (f : Spherical.Space n) (hφ : ∀ u, 0 < Spherical.Space.S n f u)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn k p (Spherical.Space.S n f) D (supp z) (dens k z))
    (hm : Entropy.moment (dω n) (Spherical.Space.S n f) p (supp z 0) =
      Entropy.mass (dω n) (Spherical.Space.S n f)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ D, 0 ≤ t →
      eta (Spherical.Space.S n f) (supp z t) (dens k z t) ∈ Icc a b := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hφ' := (Spherical.Space.S n f).continuous
  obtain ⟨β,hβ⟩ := gradient_bounded hφ
  obtain ⟨a,b,ha,hh⟩ := remark_2_8_3 hkn (by simpa using hp) hφ' hφ
    (gradient_to_log hφ hβ) hD h₀ hi hc hd hf hm
  let c := (dω n).real univ / Entropy.mass (dω n) (Spherical.Space.S n f)
  have hc' : 0 < c := div_pos (Entropy.omega_pos _) (Entropy.mass_pos _ hφ' hφ)
  exact ⟨a^(l+1+1)*c,b^(l+1+1)*c,mul_pos (pow_pos ha _) hc',fun t ht ht₀ =>
    (hh t ht ht₀).2⟩

end RadiiFlow.Remark
