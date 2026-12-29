module

public import RadiiFlow.UniformRate
public import RadiiFlow.EstimatesRho

/-! # Uniform estimates for the normalized support function in Lemmas 2.4–2.6 -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow.Estimates

open Parabolic
variable {n l : ℕ} {p t b : ℝ} {D : Set ℝ}
  {z : ℝ → Spherical.Space n} {φ : Profile n}

/-- Subtract the radial component from the derivative of the homogeneous extension. -/
def logGradientNorm (f : Spherical.Space n) (u : Sphere n) : ℝ :=
  ‖Spherical.Space.first n f u - Spherical.Space.S n f u • innerSL ℝ u.val‖ /
    Spherical.Space.S n f u

theorem gradient_continuous (hc : ContinuousOn z D)
    (hp : ∀ t ∈ D, ∀ u, 0 < supp z t u) :
    ContinuousOn (fun a : ℝ × Sphere n => logGradientNorm (z a.1) a.2) (D ×ˢ univ) := by
  have hx : ContinuousOn (fun a : ℝ × Sphere n => z a.1) (D ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have he := ((Spherical.Space.S n).continuous.comp_continuousOn hx).eval
    continuous_snd.continuousOn
  have hd := ((Spherical.Space.first n).continuous.comp_continuousOn hx).eval
    continuous_snd.continuousOn
  have hu : Continuous (fun a : ℝ × Sphere n => innerSL ℝ a.2.val) :=
    (innerSL ℝ).continuous.comp (continuous_subtypeVal.comp continuous_snd)
  exact (hd.sub (he.smul hu.continuousOn)).norm.div he (fun a ha => (hp _ ha.1 _).ne')

theorem gradient_to_log {f : Spherical.Space n} (hp : ∀ u, 0 < Spherical.Space.S n f u)
    (hb : ∀ u, logGradientNorm f u ≤ b) : LogGradient (Spherical.Space.S n f) b := by
  intro u v ho
  let F := Spherical.Space.S n f
  let c := Homotopy.circle u v ho
  have hd : HasDerivAt (fun s => (c s).val) v.val 0 := by
    simpa [c,Homotopy.circle] using!
      (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
  have he : c 0 = u := Subtype.ext (by simp [c,Homotopy.circle])
  have hf : HasFDerivAt (extend F) (Spherical.Space.first n f u) (c 0).val := by
    rw [he,Spherical.Space.first_apply]
    exact ((Spherical.Space.smooth f u).differentiableAt (by simp)).hasFDerivAt
  have h : HasDerivAt (fun s => F (c s)) (Spherical.Space.first n f u v.val) 0 := by
    exact (hf.comp_hasDerivAt (f:=fun s => (c s).val) 0 hd).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (extend_dir F (c s)).symm)
  have hh : 0 < F (c 0) := hp _
  refine ⟨_,h.log hh.ne',?_⟩
  let L := Spherical.Space.first n f u - F u • innerSL ℝ u.val
  have hl : |Spherical.Space.first n f u v.val| ≤ ‖L‖ := by
    have hw := L.le_opNorm v.val
    rw [norm_eq_of_mem_sphere v,mul_one] at hw
    simpa [L,ho,Real.norm_eq_abs] using hw
  rw [abs_div,abs_of_pos hh,he]
  exact (div_le_div_of_nonneg_right hl (hp u).le).trans (hb u)

theorem gradient_bounded {f : Spherical.Space n} (hp : ∀ u, 0 < Spherical.Space.S n f u) :
    ∃ B, ∀ u, logGradientNorm f u ≤ B := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hc : Continuous (logGradientNorm f) := by
    have hu : Continuous (fun u : Sphere n => innerSL ℝ u.val) :=
      (innerSL ℝ).continuous.comp continuous_subtypeVal
    have he := (Spherical.Space.S n f).continuous
    exact ((Spherical.Space.first n f).continuous.sub (he.smul hu)).norm.div he
      (fun u => (hp u).ne')
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨_,fun w => hu (mem_univ w)⟩

def gradients (z : ℝ → Spherical.Space n) (x : ℝ × Sphere n) :=
  logGradientNorm (z x.1) x.2

/-- Apply the gradient argument on all compact subintervals of the flow
using a single constant. The remaining differential input is the equation
for ρ²/2 in the frame used in Lemma 2.5. -/
theorem uniform_gradient (hkn : l+1 ≤ n) (hp : ((l : ℝ) + 1)+1 ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ b)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) φ p (supp z 0) = Entropy.mass (dω n) φ)
    (he : ∀ t ∈ interior D, 0 < t → ∀ u, MaxAt (gradients z) t u → 1 < gradients z (t,u) →
      RhoContact (l+1) p φ (supp z) (dens (l+1) z) (gradients z) t u) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t ∈ D, 0 ≤ t → LogGradient (supp z t) γ := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨a,C,ha,hQ⟩ := uniform_rate hkn hp hφ hφ₀ hD h₀ hi hc hd hf hm
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
  obtain ⟨V,hV⟩ := gradient_bounded (f:=z 0) (fun u => ((hf 0 h₀).2 u).1)
  have hh (t) (ht : t ∈ D) (u) := ((hf t ht).2 u).1
  have hC : 0 < C := ha.trans_le ((hQ 0 h₀ le_rfl v).1.trans (hQ 0 h₀ le_rfl v).2)
  have hp' : ((l+1:ℕ):ℝ)+1 ≤ p := by simpa using hp
  refine ⟨gradientBound (l+1:ℕ) p (C/φ v) b V,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro T hT hT₀
  apply gradient_to_log (hh T hT)
  have hsub := hD.ordConnected.out h₀ hT
  have H : NormalizedOn (l+1) p φ (Icc 0 T) (supp z) (dens (l+1) z) :=
    fun s hst => ⟨(hf s (hsub hst)).1, fun w =>
      ⟨hh s (hsub hst) w, ((hf s (hsub hst)).2 w).2.mono hsub⟩⟩
  have hg (x) (hx : x ∈ slab (Sphere n) T) : 0 ≤ gradients z x :=
    div_nonneg (norm_nonneg _) (hh _ (hsub hx.1) _).le
  intro u
  apply lemma_2_5_normalized (g:=gradients z) hkn hp' (hφ₀ v) (fun w => hv (mem_univ w))
    hφ₁ H hC (fun x hx => (hQ _ (hsub hx.1) hx.1.1 _).2) hg
    ((gradient_continuous hc hh).mono (prod_mono_left hsub)) hV _ (T,u)
    ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  intro t ht w hw hw'
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  exact (he t (hi _ (hsub ht') ht.1) ht.1 w hw hw').gradient hkn ht H hw
    (fun y => hg (t,y) ⟨ht',mem_univ _⟩) (zero_lt_one.trans hw')

/-- Lemma 2.6 along the classical flow. The constants depend only on the
bounds from Lemmas 2.4 and 2.5 and on the extrema of φ. -/
theorem uniform_support_density (hkn : l+1 ≤ n) (hp : ((l : ℝ) + 1)+1 ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hφ₁ : LogGradient φ b)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) φ p (supp z 0) = Entropy.mass (dω n) φ)
    (he : ∀ t ∈ interior D, 0 < t → ∀ u, MaxAt (gradients z) t u → 1 < gradients z (t,u) →
      RhoContact (l+1) p φ (supp z) (dens (l+1) z) (gradients z) t u) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < c ∧ ∀ t ∈ D, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a b ∧ dens (l+1) z t u ∈ Icc c d := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨A,B,hA,hQ⟩ := uniform_rate hkn hp hφ hφ₀ hD h₀ hi hc hd hf hm
  obtain ⟨γ,hγ,hg⟩ := uniform_gradient hkn hp hφ hφ₀ hφ₁ hD h₀ hi hc hd hf hm he
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.continuousOn
  have hφ' (u) : φ u ∈ Icc (φ v) (φ w) := ⟨hv (mem_univ _),hw (mem_univ _)⟩
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have hflow := Entropy.flow_of_normalized (Nat.succ_pos l) hkn hφ hφ₀ hs hf
  have hp' : 1 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) l]
  let K := Real.exp (Real.pi*γ)
  have hK : 0 < K := Real.exp_pos _
  have hw₀ := hφ₀ w
  refine ⟨K⁻¹,K,A/(φ w*(K⁻¹)^(1-p)),B/(φ v*K^(1-p)),
    inv_pos.mpr hK,by positivity,?_⟩
  · intro t ht ht₀ u
    have hcst := Entropy.moment_conserved hflow ht₀ (hD.ordConnected.out h₀ ht) hm
    exact lemma_2_6 (hg t ht ht₀) ((Nat.succ_pos l).trans_le hkn) hγ.le hp' (hφ₀ v) hφ'
      (hflow.posh t ht) (Entropy.mass_pos (dω n) hφ hφ₀) hcst ((hf _ ht).1.pos hkn)
      (hQ _ ht ht₀) u

end RadiiFlow.Estimates
