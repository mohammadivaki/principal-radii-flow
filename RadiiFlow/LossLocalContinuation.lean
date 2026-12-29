module

public import RadiiFlow.LossLocalStrict

/-! # The obstruction to continuation at the first contact time -/

@[expose] public section
noncomputable section
namespace RadiiFlow.LossLocal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open RadiiFlow.Estimates

variable {n j : ℕ} {α : ℝ≥0} {p c T δ r : ℝ} {a : Directions n} {φ s : Ambient n → ℝ}
    {D : Setup α j p φ s T c}

namespace Path
variable (P : Path D δ)

theorem expands_before (hr : r ≤ T) (hpos : ∀ t ∈ Ico 0 r, P.Strict t) :
    ExpandsOn (j+1) p (fun u => φ u.val) (Ico 0 r) P.h P.σ := by
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.le.trans hr⟩
  refine ⟨fun x => ClassicalRadii.at_normal x (P.spatial t x) (hpos t ht x) _,
    fun x => ⟨P.positive x ⟨t,ht'⟩,?_⟩⟩
  exact (P.equation x ⟨t,ht'⟩).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hr))

theorem no_continuation (hr : r ∈ Ioo 0 T) (hpos : ∀ t ∈ Ico 0 r, P.Strict t)
    (hz : ∃ u v : Directions n, ⟪u.val,v.val⟫ = 0 ∧ P.radius r u v = 0) :
    ¬ ∃ F S : ℝ → Profile n, F 0 = P.h 0 ∧
        ExpandsOn (j+1) p (fun u => φ u.val) (Icc 0 r) F S ∧
        ContinuousOn F.uncurry (slab (Sphere n) r) ∧ ContinuousOn S.uncurry (slab (Sphere n) r) := by
  rintro ⟨F,S,hi,hF,cf,cs⟩
  have hP := P.expands_before hr.2.le hpos
  have cp : Continuous (fun u : Directions n => φ u.val) :=
    D.datum.continuous.comp continuous_subtypeVal
  have heq : EqOn P.h F (Ico 0 r) := by
    intro b hb
    have hsb : Icc (0:ℝ) b ⊆ Ico 0 r := Icc_subset_Ico_right hb.2
    have hsr : Icc (0:ℝ) b ⊆ Icc 0 r := Icc_subset_Icc_right hb.2.le
    have hst : slab (Sphere n) b ⊆ slab (Sphere n) T :=
      prod_mono_left (Icc_subset_Icc_right (hb.2.trans hr.2).le)
    have hsr' : slab (Sphere n) b ⊆ slab (Sphere n) r := prod_mono_left hsr
    have he : ExpandsOn (j+1) p (fun u => φ u.val) (Icc 0 b) P.h P.σ := by
      intro t ht
      obtain ⟨hd,hv⟩ := hP t (hsb ht)
      exact ⟨hd,fun u => ⟨(hv u).1,(hv u).2.mono hsb⟩⟩
    have hf : ExpandsOn (j+1) p (fun u => φ u.val) (Icc 0 b) F S := by
      intro t ht
      obtain ⟨hd,hv⟩ := hF t (hsr ht)
      exact ⟨hd,fun u => ⟨(hv u).1,(hv u).2.mono hsr⟩⟩
    exact (he.unique D.dim D.posφ cp hf (P.joint.1.mono hst) (cf.mono hsr')
      (P.joint.2.mono hst) (cs.mono hsr') hi.symm).1 (right_mem_Icc.mpr hb.1)
  have he : P.h r = F r := by
    funext u
    have hf : ContinuousOn (fun s => F s u) (Icc 0 r) :=
      cf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨h,mem_univ _⟩)
    have hg : ContinuousOn (fun s => P.h s u) (Icc 0 r) :=
      P.joint.1.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨Icc_subset_Icc_right hr.2.le h,mem_univ _⟩)
    have h : EqOn (fun s => P.h s u) (fun s => F s u) (Ico 0 r) :=
      fun _ ht => congrFun (heq ht) u
    exact h.of_subset_closure hg hf Ico_subset_Icc_self (by rw [closure_Ico hr.1.ne])
      (right_mem_Icc.mpr hr.1.le)
  have hd := (hF r (right_mem_Icc.mpr hr.1.le)).1
  rw [← he] at hd
  obtain ⟨u,v,ho,h⟩ := hz
  exact (P.strict_of_density hd u v ho).ne' h

end Path
end RadiiFlow.LossLocal
