module

public import RadiiFlow.EntropyComparison
public import RadiiFlow.EntropyEta
public import RadiiFlow.Estimates

/-! # Remark 2.8(3) for p > k + 1

At a maximum of h the radii do not exceed h, and at a minimum they
are at least h. We apply these inequalities at a contact on a compact
time interval. The entropy gives the initial lower bound for η. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Remark
open Estimates

variable {n k : ℕ} {a b p t T : ℝ} {D : Set ℝ} {φ : Profile n} {H S : ℝ → Profile n}

private theorem round_rate (k : ℕ) (p f : ℝ) (ha : 0 < a) :
    rate p f a (a^k) = f * a ^ (1+(k:ℝ)-p) := by
  rw [rate,mul_assoc,← rpow_natCast,← rpow_add ha,show 1-p+(k:ℝ) = 1+k-p by ring]

private theorem extrema (hkn : k ≤ n) (hφ : ∀ u, 0 < φ u)
    (hf : NormalizedOn k p φ D H S) (ht : t ∈ Ioc 0 T) (hsub : Icc 0 T ⊆ D)
    (u : Sphere n) :
    ∃ d, Dt H.uncurry t u d ∧
      (MaxAt H.uncurry t u → d ≤ H t u *
        (φ u * H t u ^ (1+(k:ℝ)-p) - eta φ (H t) (S t))) ∧
      (MinAt H.uncurry t u → H t u *
        (φ u * H t u ^ (1+(k:ℝ)-p) - eta φ (H t) (S t)) ≤ d) := by
  obtain ⟨hd,h⟩ := hf t (hsub ⟨ht.1.le,ht.2⟩)
  obtain ⟨hh,h'⟩ := h u
  have hc := HasDensity.constant hkn hh
  have hr : 0 ≤ φ u * H t u ^ (1-p) := mul_nonneg (hφ _).le (rpow_nonneg hh.le _)
  refine ⟨_,(h'.mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ht),?_⟩
  rw [← round_rate k p _ hh,speed_eq _ _ _ hh,mul_comm (rate _ _ _ _),← mul_sub]
  exact ⟨fun hm => mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (hd.contact hc hm (u:=u) rfl) hr) le_rfl) hh.le,
    fun hm => mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left (hc.contact hd hm (u:=u) rfl) hr) le_rfl) hh.le⟩

/-- The factor c is the area of the sphere divided by the integral of 1/φ. -/
theorem supercritical (hk : 0 < k) (hkn : k ≤ n) (hp : (k:ℝ)+1 < p)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hy : Entropy.SmoothPath D H)
    (hf : NormalizedOn k p φ D H S)
    (hm : Entropy.moment (dω n) φ p (H 0) = Entropy.mass (dω n) φ) :
    let c := (dω n).real univ / Entropy.mass (dω n) φ
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ D, 0 ≤ t →
      (∀ u, H t u ∈ Icc a b) ∧ eta φ (H t) (S t) ∈ Icc (a^(k+1)*c) (b^(k+1)*c) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have HE := Entropy.flow_of_normalized hk hkn hφ hφ₀ hy hf
  let q := 1 + (k:ℝ) - p
  have hq : q < 0 := by unfold q; linarith
  let c := (dω n).real univ / Entropy.mass (dω n) φ
  have hc : 0 < c := div_pos (Entropy.omega_pos _) (Entropy.mass_pos _ hφ hφ₀)
  let e := eta φ (H 0) (S 0)
  have he : 0 < e := div_pos (Entropy.mixed_pos (dω n) (Entropy.slice_cont HE.conth h₀)
    (HE.posh _ h₀) (Entropy.slice_cont HE.contσ h₀) ((hf _ h₀).1.pos hkn))
    (Entropy.mass_pos (dω n) hφ hφ₀)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.continuousOn
  obtain ⟨y,_,hy'⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
  have hC : ContinuousOn (H 0) univ := (Entropy.slice_cont HE.conth h₀).continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hC
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMinOn univ_nonempty hC
  let b := max (H 0 v) ((e / φ x) ^ q⁻¹)
  have hb : 0 < b := (HE.posh _ h₀ v).trans_le (le_max_left _ _)
  have upper (T) (hT : T ∈ D) (hT₀ : 0 ≤ T) (u) : H T u ≤ b := by
    have hsub := hD.ordConnected.out h₀ hT
    refine upper_barrier (F:=H.uncurry) (HE.conth.mono (prod_mono_left hsub))
      (fun z => (hv (mem_univ z)).trans (le_max_left _ _)) ?_
      (T,u) ⟨right_mem_Icc.mpr hT₀,mem_univ _⟩
    intro t ht z hmax hgt
    have ht' := hsub ⟨ht.1.le,ht.2⟩
    have hz := HE.posh t ht' z
    obtain ⟨d,hd,hd',_⟩ := extrema hkn hφ₀ hf ht hsub z
    have hh := (rpow_inv_le_iff_of_neg (div_pos he (hφ₀ x)) hz hq).mp
      ((le_max_right _ _).trans hgt.le)
    have hη := Entropy.initial_eta_le hk hkn hφ hφ₀ hD h₀ hy hf hm ht' ht.1.le
    refine ⟨d,hd,(hd' hmax).trans (mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.mpr ?_))⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hx (mem_univ z)) (rpow_nonneg hz.le _)).trans
      (((le_div_iff₀ (hφ₀ x)).mp hh).trans hη)
  obtain ⟨z,_,_,hz⟩ := hy
  let E := b^(k+1) * c
  have hE : 0 < E := by unfold E; positivity
  have hη (t) (ht : t ∈ D) (ht₀ : 0 ≤ t) : eta φ (H t) (S t) ≤ E := by
    obtain ⟨m,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (Entropy.slice_cont HE.conth ht).continuousOn
    exact (Entropy.eta_comparison hkn hφ hφ₀ ⟨z t,hz t ht⟩ (hf t ht).1 (HE.posh _ ht m)
      (fun u => ⟨hmin (mem_univ u),upper _ ht ht₀ u⟩)).2
  let a := min (H 0 w) ((E / φ y) ^ q⁻¹)
  have ha : 0 < a := lt_min (HE.posh _ h₀ w) (rpow_pos_of_pos (div_pos hE (hφ₀ y)) _)
  refine ⟨a,b,ha,fun T hT hT₀ => ?_⟩
  have lower (u) : a ≤ H T u := by
    have hsub := hD.ordConnected.out h₀ hT
    refine lower_barrier (F:=H.uncurry) (HE.conth.mono (prod_mono_left hsub))
      (fun z => (min_le_left _ _).trans (hw (mem_univ z))) ?_
      (T,u) ⟨right_mem_Icc.mpr hT₀,mem_univ _⟩
    intro t ht z hmin hlt
    have ht' := hsub ⟨ht.1.le,ht.2⟩
    have hz := HE.posh t ht' z
    obtain ⟨d,hd,_,hd'⟩ := extrema hkn hφ₀ hf ht hsub z
    have hh := (le_rpow_inv_iff_of_neg hz (div_pos hE (hφ₀ y)) hq).mp
      (hlt.le.trans (min_le_right _ _))
    refine ⟨d,hd,le_trans (mul_nonneg hz.le (sub_nonneg.mpr ?_)) (hd' hmin)⟩
    rw [mul_comm]
    exact ((hη t ht' ht.1.le).trans ((div_le_iff₀ (hφ₀ y)).mp hh)).trans
      (mul_le_mul_of_nonneg_left (hy' (mem_univ z)) (rpow_nonneg hz.le _))
  have hh (u) : H T u ∈ Icc a b := ⟨lower u,upper T hT hT₀ u⟩
  exact ⟨hh,Entropy.eta_comparison hkn hφ hφ₀ ⟨z T,hz T hT⟩ (hf T hT).1 ha hh⟩

end RadiiFlow.Remark
