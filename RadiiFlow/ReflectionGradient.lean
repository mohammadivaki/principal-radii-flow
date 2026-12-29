module

public import RadiiFlow.ReflectionBarrier
public import RadiiFlow.EstimatesSupport

/-! # Chow–Gulliver gradient estimates for the constant weight

The chordal Lipschitz constant is preserved by (1.3). For (1.4) the
translation may be taken proportional to the support in a fixed direction.
Division by this support gives a uniform log-gradient estimate. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Reflection

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy
open RadiiFlow.Estimates

variable {n k : ℕ} {p T L : ℝ} {D : Set ℝ} {h s : Profile n} {H S : ℝ → Profile n}

theorem directional_derivative (hs : HasDensity k h s)
    (hl : ∀ x y, h x ≤ h y + L * dist x y)
    (u v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) :
    ∃ d : ℝ, HasDerivAt (fun t => h (circle u v ho t)) d 0 ∧ |d| ≤ L := by
  obtain ⟨_,⟨_,_,he⟩,_⟩ := hs u
  obtain ⟨f,hf,_⟩ := he v ho
  have hd := hf.self_of_nhds
  refine ⟨f 0,hd,?_⟩
  let c := circle u v ho
  have hc : HasDerivAt (fun t => (c t).val) v.val 0 := by
    simpa [c,circle] using!
      (((hasDerivAt_cos 0).smul_const u.val).add ((hasDerivAt_sin 0).smul_const v.val))
  have hg (x y) : |h x - h y| ≤ L * dist x y := by
    apply abs_le.mpr
    constructor
    · have h' := hl y x
      rw [dist_comm] at h'
      linarith
    · linarith [hl x y]
  have hlim : Tendsto (fun t => L * ‖slope (fun x => (c x).val) 0 t‖) (𝓝[≠] (0:ℝ)) (𝓝 L) := by
    simpa only [norm_eq_of_mem_sphere,mul_one] using! (hc.tendsto_slope.norm.const_mul L)
  apply le_of_tendsto_of_tendsto hd.tendsto_slope.norm hlim
  filter_upwards with t
  simp only [slope,norm_smul,Real.norm_eq_abs]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he' := hg (c t) (c 0)
  rw [show dist (c t) (c 0) = ‖(c t).val - (c 0).val‖ from dist_eq_norm (c t).val (c 0).val] at he'
  exact he'

theorem unnormalized (hkn : k ≤ n) (hp : 2 ≤ p) (hL : 0 ≤ L)
    (hf : ExpandsOn k p (fun _ => 1) (Icc 0 T) H S)
    (ch : ContinuousOn H.uncurry (slab (Sphere n) T))
    (cs : ContinuousOn S.uncurry (slab (Sphere n) T))
    (hi : ∀ x y, H 0 x ≤ H 0 y + L * dist x y) :
    ∀ t ∈ Icc 0 T, ∀ x y, H t x ≤ H t y + L * dist x y := by
  have he : Evolves k p T H S (fun _ => 0) := by
    intro t ht
    obtain ⟨hd,h⟩ := hf t ht
    exact ⟨hd,fun u => ⟨(h u).1,by simpa only [mul_zero,sub_zero] using (h u).2⟩⟩
  refine comparison (A := fun _ => L) (B := fun _ => 0) hkn hp he ch cs continuousOn_const
    (fun _ _ => hL) (fun _ _ => le_rfl) ?_ hi
  intro t _
  simpa only [mul_zero,sub_zero] using (hasDerivAt_const t L).hasDerivWithinAt (s := Icc 0 T)

theorem normalized (hkn : k ≤ n) (hp : 2 ≤ p) (hL : 0 ≤ L)
    (hf : NormalizedOn k p (fun _ => 1) D H S)
    (ch : ContinuousOn H.uncurry (D ×ˢ univ))
    (cs : ContinuousOn S.uncurry (D ×ˢ univ))
    (hi : ∀ x y w, H 0 x ≤ H 0 y + L * H 0 w * dist x y)
    (ht : Icc 0 T ⊆ D) :
    ∀ t ∈ Icc 0 T, ∀ x y w, H t x ≤ H t y + L * H t w * dist x y := by
  let η (t) := eta (fun _ => 1) (H t) (S t)
  have he : Evolves k p T H S η := by
    intro t h
    obtain ⟨hd,h'⟩ := hf t (ht h)
    exact ⟨hd,fun u => ⟨(h' u).1,(h' u).2.mono ht⟩⟩
  have hsub : slab (Sphere n) T ⊆ D ×ˢ univ := prod_mono_left ht
  intro t ht' x y w
  let A (b : ℝ) := L * H b w
  let B (b : ℝ) := L * speed p 1 (H b w) (S b w)
  have ca : ContinuousOn A (Icc 0 T) := continuousOn_const.mul
    (ch.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨ht h,mem_univ _⟩))
  have ha (b) (h : b ∈ Icc (0:ℝ) T) : 0 ≤ A b :=
    mul_nonneg hL ((he b h).2 w).1.le
  have hb (b) (h : b ∈ Ioc (0:ℝ) T) : 0 ≤ B b := by
    have hu := he b ⟨h.1.le,h.2⟩
    exact mul_nonneg hL (mul_nonneg (mul_nonneg zero_le_one
      (rpow_nonneg ((hu.2 w).1.le) _)) ((hu.1.pos hkn w).le))
  have hd (b) (h : b ∈ Ioc (0:ℝ) T) : HasDerivWithinAt A (B b - A b * η b) (Icc 0 T) b := by
    apply ((((he b ⟨h.1.le,h.2⟩).2 w).2.const_mul L)).congr_deriv
    unfold B A
    ring
  exact comparison hkn hp he (ch.mono hsub) (cs.mono hsub) ca ha hb hd
    (fun x y => hi x y w) t ht' x y

theorem log_gradient (hs : HasDensity k h s) (hh : ∀ x, 0 < h x)
    (hl : ∀ x y w, h x ≤ h y + L * h w * dist x y) : LogGradient h L := by
  intro u v ho
  obtain ⟨d,hd,hb⟩ := directional_derivative hs (fun x y => hl x y u) u v ho
  have hc : circle u v ho 0 = u := by ext; simp [circle]
  refine ⟨_, hd.log (hh _).ne', ?_⟩
  rw [hc,abs_div,abs_of_pos (hh _)]
  exact (div_le_iff₀ (hh _)).mpr hb

end RadiiFlow.Reflection
