module

public import RadiiFlow.LossLocalNegative

/-! # The first vanishing radius for the classical support equation -/

@[expose] public section
noncomputable section
namespace RadiiFlow.LossLocal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime

variable {n j k : ℕ} {α : ℝ≥0} {p c T δ t : ℝ} {a : Directions n} {φ s : Ambient n → ℝ}
    {D : Setup α j p φ s T c}

private theorem radius_pos {h s : Profile n} (hd : HasDensity k h s)
    {u v : Sphere n} {ho : ⟪u.val,v.val⟫ = 0} {r : ℝ} (hr : HasRadius u v ho h r) :
    0 < r := by
  obtain ⟨b,⟨hb,e,he⟩,_⟩ := hd u
  rw [radius_unique hr (he v ho)]
  have hn := e.sum_sq_inner_right (tangentVector u v ho)
  rw [show ‖tangentVector u v ho‖ = 1 from norm_eq_of_mem_sphere v,one_pow] at hn
  obtain ⟨i,hi,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn ▸ one_ne_zero :
    ∑ i, ⟪e i,tangentVector u v ho⟫ ^ 2 ≠ 0)
  exact Finset.sum_pos' (fun l _ => mul_nonneg (hb l).le (sq_nonneg _))
    ⟨i,hi,mul_pos (hb i) (lt_of_le_of_ne (sq_nonneg _) hne.symm)⟩

namespace Path
variable (P : Path D δ)

def radius (t : ℝ) (u v : Directions n) := form (P.u t) u.val v.val v.val

def Strict (t : ℝ) := ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < P.radius t u v

theorem has_radius (t : ℝ) (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    HasRadius u v ho (P.h t) (P.radius t u v) := by
  have he : P.radius t u v = WeakLimit.radius (P.u t) u v.val := by
    rw [radius,form,WeakLimit.radius,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    ring
  rw [he]
  exact ClassicalRadii.ambient_radius u v ho (P.spatial t u)

theorem strict_of_density {S : Profile n} (hd : HasDensity k (P.h t) S) : P.Strict t :=
  fun u v ho => radius_pos hd (P.has_radius t u v ho)

theorem negative_of_failure (ht : t ∈ Icc 0 T)
    (hno : ¬ ∃ K : Set (Ambient n), Support.IsSupport K (P.h t)) :
    ∃ u v : Directions n, ⟪u.val,v.val⟫ = 0 ∧ P.radius t u v < 0 := by
  by_contra! h
  have hf : ∀ u : Directions n, DifferentiableAt ℝ (P.u t) u.val :=
    fun u => (P.spatial t u).differentiableAt (by simp)
  have hp := fun u => P.positive u ⟨t,ht⟩
  exact hno ⟨_,Approximation.isSupport_of_radius hf hp
    (fun u v ho => ⟨_,h u v ho,P.has_radius t u v ho⟩)⟩

private abbrev CylPair (n : ℕ) (T : ℝ) :=
  Icc (0:ℝ) T × Directions n × Directions n

private def formValue (w : CylPair n T) :=
  ⟪w.2.2.val,(P.Y (slabMk w.2.1 w.1)).2.2 w.2.2.val⟫

private theorem formValue_continuous : Continuous P.formValue := by
  have h : Continuous (fun w : CylPair n T => P.Y (slabMk w.2.1 w.1)) :=
    P.Y.continuous.comp (continuous_slabMk.comp
      (continuous_snd.fst.prodMk continuous_fst))
  have hv : Continuous (fun w : CylPair n T => w.2.2.val) :=
    continuous_subtypeVal.comp continuous_snd.snd
  exact hv.inner (h.snd.snd.clm_apply hv)

private theorem formValue_eq (r : Icc (0:ℝ) T) (u v : Directions n)
    (ho : ⟪u.val,v.val⟫ = 0) : P.formValue (r,u,v) = P.radius r u v := by
  simp only [formValue,P.trace,state_form _ _ _ _ ho ho,radius]

theorem closed_failure : IsCompact {t : ℝ | t ∈ Icc 0 T ∧ ¬ P.Strict t} := by
  let B := {w : CylPair n T | ⟪w.2.1.val,w.2.2.val⟫ = 0 ∧ P.formValue w ≤ 0}
  have hh : Continuous (fun w : CylPair n T => ⟪w.2.1.val,w.2.2.val⟫) :=
    (continuous_subtypeVal.comp continuous_snd.fst).inner
      (continuous_subtypeVal.comp continuous_snd.snd)
  have hB : IsCompact B :=
    ((isClosed_eq hh continuous_const).inter
      (isClosed_le P.formValue_continuous continuous_const)).isCompact
  have he : {t : ℝ | t ∈ Icc 0 T ∧ ¬ P.Strict t} =
      (fun w : CylPair n T => w.1.val) '' B := by
    ext t
    constructor
    · rintro ⟨ht,h⟩
      unfold Strict at h
      push Not at h
      obtain ⟨u,v,ho,hv⟩ := h
      let r : Icc (0:ℝ) T := ⟨t,ht⟩
      exact ⟨(r,u,v),⟨ho,(P.formValue_eq r u v ho).trans_le hv⟩,rfl⟩
    · rintro ⟨⟨r,u,v⟩,⟨ho,hv⟩,rfl⟩
      exact ⟨r.prop,fun hs => (hs u v ho).not_ge ((P.formValue_eq r u v ho).symm.trans_le hv)⟩
  rw [he]
  exact hB.image (continuous_subtypeVal.comp continuous_fst)

theorem radius_continuous {u v : Directions n} (ho : ⟪u.val,v.val⟫ = 0) :
    ContinuousOn (fun t => P.radius t u v) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (P.formValue_continuous.comp (continuous_id.prodMk
    (continuous_const (y := (u,v))))).congr (fun t => P.formValue_eq t u v ho)

theorem first_contact (hpos : P.Strict 0) (ht : t ∈ Ioo 0 T)
    (hneg : ∃ u v : Directions n, ⟪u.val,v.val⟫ = 0 ∧ P.radius t u v < 0) :
    ∃ r ∈ Ioo 0 t, (∀ s ∈ Ico 0 r, P.Strict s) ∧
      ∃ u v : Directions n, ⟪u.val,v.val⟫ = 0 ∧ P.radius r u v = 0 := by
  obtain ⟨x,y,hxy,hn⟩ := hneg
  have hbad : t ∈ {r | r ∈ Icc 0 T ∧ ¬ P.Strict r} :=
    ⟨⟨ht.1.le,ht.2.le⟩,fun h => hn.not_ge (h x y hxy).le⟩
  obtain ⟨r,⟨hr,hr'⟩,hmin⟩ := P.closed_failure.exists_isLeast ⟨t,hbad⟩
  have h₀ : 0 < r := hr.1.lt_of_ne (by intro h; subst r; exact hr' hpos)
  have hstrict : ∀ s ∈ Ico 0 r, P.Strict s := by
    intro b hb
    by_contra h
    exact hb.2.not_ge (hmin ⟨⟨hb.1,hb.2.le.trans hr.2⟩,h⟩)
  have hweak (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) : 0 ≤ P.radius r u v := by
    have hc := (P.radius_continuous ho).mono (Icc_subset_Icc_right hr.2)
    by_contra! h
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' h₀.le hc
      (show (0:ℝ) ∈ _ from ⟨h.le,(hpos u v ho).le⟩)
    have hw'' := hw.2.lt_of_ne (by intro e; subst w; exact h.ne hw')
    exact (hstrict w ⟨hw.1,hw''⟩ u v ho).ne' hw'
  have hrt : r < t := (hmin hbad).lt_of_ne (by
    intro h; subst r; exact hn.not_ge (hweak x y hxy))
  unfold Strict at hr'
  push Not at hr'
  obtain ⟨u,v,ho,h⟩ := hr'
  exact ⟨r,⟨h₀,hrt⟩,hstrict,u,v,ho,h.antisymm (hweak u v ho)⟩

end Path
end RadiiFlow.LossLocal
