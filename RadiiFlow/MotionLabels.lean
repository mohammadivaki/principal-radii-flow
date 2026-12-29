module

public import RadiiFlow.MotionField
import TauCeti.Analysis.ODE.ExistUnique

/-! # The moving normals on the full interval

The equation for the normal is solved on each compact interval.
Uniqueness for the time-dependent vector field identifies the labels
on overlaps and gives a single parametrization. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.LabelFlow ChristoffelMinkowski.Continuation
open TauCeti

namespace RadiiFlow.Motion

variable {n : ℕ} {t T : ℝ} {D : Set ℝ} {s : ℝ → Ambient n → ℝ}
  {F : ℝ → Sphere n → Ambient n} {ν μ : ℝ → Sphere n → Sphere n}
  {f : Ambient n → Ambient n} {ν₀ : Sphere n → Sphere n}

def SmoothAlong (D : Set ℝ) (F : ℝ → Sphere n → Ambient n) : Prop :=
  ∀ T ∈ D, ∃ Y : ℝ → Ambient n → Ambient n, ∀ t ∈ Icc 0 T,
    ∀ y : Sphere n, Y t y.val = F t y ∧ ContDiffAt ℝ ∞ Y.uncurry (t,y.val)

theorem SmoothAlong.derivative (h : SmoothAlong D F) (hD : Window D)
    (ht : t ∈ D) (y : Sphere n) :
    ∃ v, HasDerivWithinAt (fun r => F r y) v D t := by
  obtain ⟨T,hT,ht',_⟩ := hD.later _ ht
  obtain ⟨Y,hY⟩ := h T hT
  obtain ⟨he,hc⟩ := hY t ⟨hD.nonneg _ ht,ht'.le⟩ y
  refine ⟨_,(Spherical.Space.has_dt (hc.differentiableAt (by simp))).hasDerivWithinAt.congr_of_eventuallyEq
    ?_ he.symm⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')] with r hr hh
  exact (hY r ⟨hD.nonneg _ hr, le_of_lt hh⟩ y).1.symm

def Follows (D : Set ℝ) (s : ℝ → Ambient n → ℝ) (ν : ℝ → Sphere n → Sphere n) : Prop :=
  ∀ t ∈ D, ∀ y, HasDerivWithinAt (fun r => (ν r y).val) (field s t (ν t y).val) D t

theorem Geometry.cutoff (h : Geometry D s) (hD : Window D) (ht : t ∈ D) :
    Nonempty (Cutoff (field s) t 0) :=
  cutoff_exists (field_tangent s) (fun _ hr => h.field_smooth (hD.slab ht hr)) 0

theorem Follows.unique (h : Geometry D s) (hD : Window D) (hn : Follows D s ν)
    (hm : Follows D s μ) (hi : ν 0 = μ 0) : EqOn ν μ D := by
  intro t ht
  obtain ⟨A⟩ := h.cutoff hD ht
  funext y
  have H (N : ℝ → Sphere n → Sphere n) (hN : Follows D s N) (r) (hr : r ∈ Icc 0 t) :
      HasDerivWithinAt (fun q => (N q y).val) (A.V r (N r y).val) (Icc 0 t) r := by
    apply ((hN r (hD.slab ht hr) y).mono (hD.slab ht)).congr_deriv
    exact (A.agrees r hr (N r y)).eq_of_nhds.symm
  have he : EqOn (fun r => (ν r y).val) (fun r => (μ r y).val) (Icc 0 t) := by
    refine isPreconnected_Icc.ode_eqOn (V := A.V.uncurry)
      (fun _ _ => ⟨A.K,univ,univ_mem,fun τ =>
        (lipschitzWith_of_lipschitzWith_timeDependentSuspension A.V A.lip τ).lipschitzOnWith⟩)
      (left_mem_Icc.mpr (hD.nonneg t ht)) ?_ (H ν hn) (H μ hm)
    rw [hi]
  exact Subtype.ext (he (right_mem_Icc.mpr (hD.nonneg _ ht)))

structure Transport (D : Set ℝ) (s : ℝ → Ambient n → ℝ)
    (ν : ℝ → Sphere n → Sphere n) : Prop where
  labels : ∀ t ∈ D, ∃ g, Labels g (ν t)
  smooth : SmoothAlong D (fun r y => (ν r y).val)
  equation : Follows D s ν

theorem Geometry.transport (h : Geometry D s) (hD : Window D) (hf : Labels f ν₀) :
    ∃ ν, ν 0 = ν₀ ∧ Transport D s ν := by
  classical
  let A (t : ℝ) (ht : t ∈ D) := Classical.choice (h.cutoff hD ht)
  let ν (t : ℝ) := if ht : t ∈ D then (A t ht).sphereFlow 0 t ∘ ν₀ else ν₀
  have hs (T) (hT : T ∈ D) : ∀ t ∈ Icc 0 T, ∀ u : Sphere n,
      ContDiffAt ℝ ∞ (field s).uncurry (t,u.val) :=
    fun t ht => h.field_smooth (hD.slab hT ht)
  have he (T) (hT : T ∈ D) (r) (hr : r ∈ Icc 0 T) (y : Sphere n) :
      ν r y = (A T hT).sphereFlow 0 r (ν₀ y) := by
    have hr' := hD.slab hT hr
    simp only [ν,dite_eq_left hr',Function.comp_apply]
    apply Subtype.ext
    let hb : Cutoff (field s) r 0 := { A T hT with
      agrees := fun t ht => (A T hT).agrees t (Icc_subset_Icc_right hr.2 ht) }
    exact ((A r hr').flow_eventuallyEq hb (right_mem_Icc.mpr hr.1) (ν₀ y)).eq_of_nhds
  refine ⟨ν,?_,?_,?_,?_⟩
  · funext y
    rw [he 0 hD.start 0 ⟨le_rfl,le_rfl⟩]
    exact Subtype.ext ((A 0 hD.start).start 0 _)
  · intro t ht
    simp only [ν,dite_eq_left ht]
    exact ⟨_,hf.comp ((A t ht).labels (hs t ht) (field_tangent s)
      (right_mem_Icc.mpr (hD.nonneg _ ht)))⟩
  · intro T hT
    refine ⟨fun t => (A T hT).flow 0 t ∘ f,fun t ht y => ⟨?_,?_⟩⟩
    · simp only [Function.comp_apply,hf.value,he T hT t ht]
      rfl
    · have hg : ContDiffAt ℝ ∞ ((A T hT).flow 0).uncurry (t,f y.val) := by
        rw [hf.value]
        exact (A T hT).smooth_at (hs T hT) (field_tangent s) ht _
      exact hg.comp (f := fun p : ℝ × Ambient n => (p.1, f p.2)) (t,y.val)
        (contDiffAt_fst.prodMk ((hf.smooth y).comp (f := Prod.snd) (t,y.val) contDiffAt_snd))
  · intro t ht y
    obtain ⟨T,hT,ht',_⟩ := hD.later _ ht
    have ht'' : t ∈ Icc 0 T := ⟨hD.nonneg _ ht, ht'.le⟩
    rw [he T hT t ht'']
    apply ((A T hT).solves ht'' (ν₀ y)).hasDerivWithinAt.congr_of_eventuallyEq _ _
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')] with r hr hh
      exact congrArg Subtype.val (he T hT r ⟨hD.nonneg _ hr,le_of_lt hh⟩ y)
    · exact congrArg Subtype.val (he T hT t ht'' y)

theorem Transport.smooth_position (h : Geometry D s) (hD : Window D) (P : Transport D s ν) :
    SmoothAlong D (fun r y => G s r (ν r y).val) := by
  intro T hT
  obtain ⟨M,hM⟩ := P.smooth T hT
  refine ⟨fun t x => G s t (M t x), fun t ht y => ?_⟩
  have he := (hM t ht y).1
  have hg : ContDiffAt ℝ ∞ (G s).uncurry (t,M t y.val) := by
    rw [he]
    exact h.smooth_G (hD.slab hT ht) _
  exact ⟨congrArg (G s t) he,hg.comp (f := fun p : ℝ × Ambient n => (p.1,M.uncurry p))
    (t,y.val) (contDiffAt_fst.prodMk (hM t ht y).2)⟩

end RadiiFlow.Motion
