module

public import RadiiFlow.MotionLabels
public import ChristoffelMinkowski.InitialHypersurface

/-! # The geometric equation and the support of a smooth motion

A solution of (1.1) is given by smooth embeddings of the sphere and
their outward normals. At each time the image bounds a strictly convex
body and the second fundamental form is positive. We obtain the smooth
support function by maximizing the height, also at the initial time. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.LabelFlow ChristoffelMinkowski.Continuation

namespace RadiiFlow.Motion

abbrev Surface (n : ℕ) := C(Sphere n, Ambient n)

variable {n k : ℕ} {p t T : ℝ} {D : Set ℝ} {s : ℝ → Ambient n → ℝ}
  {φ : Profile n} {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}

def support (X : ℝ → Surface n) (t : ℝ) : Profile n := Embedding.support (X t)

/-- Equation (1.1) with fixed material labels. In normal coordinates
the principal radii are the reciprocals of the principal curvatures. -/
structure Solves (k : ℕ) (p : ℝ) (φ : Profile n) (D : Set ℝ) (X : ℝ → Surface n)
    (ν : ℝ → Sphere n → Sphere n) : Prop where
  surface : ∀ t ∈ D, InitialHypersurface (X t)
  outward : ∀ t ∈ D, Embedding.Outward (X t) (ν t)
  positive : ∀ t ∈ D, ∀ u, 0 < support X t u
  smooth : SmoothAlong D (fun t y => X t y)
  normal : SmoothAlong D (fun t y => (ν t y).val)
  equation : ∀ t ∈ D, ∀ y, ∃ κ : Fin n → ℝ, (∀ i, 0 < κ i) ∧
    PrincipalRadii (support X t) (ν t y) (fun i => (κ i)⁻¹) ∧
    HasDerivWithinAt (fun r => X r y)
      ((φ (ν t y) * ⟪X t y,(ν t y).val⟫ ^ (2-p) * (sigma (n-k) κ / sigma n κ))
        • (ν t y).val) D t

theorem Solves.surjective (h : Solves k p φ D X ν) (ht : t ∈ D) :
    Function.Surjective (ν t) := by
  intro u
  let _ : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max (X t) u).1
  exact ⟨y,(h.outward t ht).unique u y (fun w => ((Embedding.support_max _ u).2
    (mem_range_self w)).trans_eq hy.symm)⟩

private def height (Y : ℝ → Ambient n → Ambient n) (t : ℝ) (w : Ambient n) :=
  sSup ((fun z : Sphere n => ⟪Y t z.val,w⟫) '' univ)

open InitialHypersurface in
private theorem smooth_height {Y : ℝ → Ambient n → Ambient n}
    (h : InitialHypersurface (X t))
    (hY : ∀ y : Sphere n, Y t y.val = X t y ∧ ContDiffAt ℝ ∞ Y.uncurry (t,y.val))
    (u : Sphere n) : ContDiffAt ℝ ∞ (height Y).uncurry (t,u.val) := by
  let _ : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max (X t) u).1
  have ho : Embedding.Contact (X t) u y := fun z =>
    ((Embedding.support_max (X t) u).2 (mem_range_self z)).trans_eq hy.symm
  let f := fun (p : ℝ × Ambient n) z => ⟪Y p.1 z,p.2⟫
  have he (z) := (hY z).1
  have hn : SmoothMaximum.Nondegenerate (f (t,u.val)) y := by
    intro c hc hs d hd a ha ha'
    refine h.nondegenerate ho c hc hs d hd a ?_ ha'
    simpa only [f,he,radial_value] using ha
  apply SmoothMaximum.smooth (f := f) (y := y) _ _ hn
  · intro z
    have hh := (hY z).2.comp (f := fun q : (ℝ × Ambient n) × Ambient n => (q.1.1,q.2))
      ((t,u.val),z.val) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact hh.inner ℝ (contDiffAt_snd.comp _ contDiffAt_fst)
  · intro z hz
    simpa only [f,he] using h.strict_maximum ho z hz

private theorem Solves.local_height (h : Solves k p φ D X ν) (hD : Window D) (hT : T ∈ D) :
    ∃ b : ℝ → Ambient n → ℝ, ∀ t ∈ Icc 0 T,
      b t = extend (Embedding.support (X t)) ∧
      ∀ u : Sphere n, ContDiffAt ℝ ∞ b.uncurry (t,u.val) := by
  obtain ⟨Y,hY⟩ := h.smooth T hT
  refine ⟨fun t => rawExtend (fun u : Sphere n => height Y t u.val),fun t ht => ⟨?_,?_⟩⟩
  · rw [← rawExtend_eq_extend]
    apply congrArg rawExtend
    funext u
    simp only [height,fun y => (hY t ht y).1]
    rfl
  · intro u
    exact rawExtend_smooth (f:=height Y) (u:=u)
      (smooth_height (h.surface _ (hD.slab hT ht)) (hY t ht) u)

theorem Solves.geometry (h : Solves k p φ D X ν) (hD : Window D) :
    ∃ s, Geometry D s ∧ ∀ t ∈ D, ∀ u : Sphere n, s t u.val = support X t u := by
  obtain ⟨T,hT,hT₀,_⟩ := hD.later _ hD.start
  obtain ⟨b,hb⟩ := h.local_height hD hT
  let s := fun t => if 0 ≤ t then extend (Embedding.support (X t)) else b t
  have he (t) (ht : t ∈ D) (u : Sphere n) : s t u.val = support X t u := by
    rw [show s t = _ from ite_eq_left (hD.nonneg _ ht),extend_dir]
    rfl
  refine ⟨s,⟨?_,fun t ht u => (h.positive _ ht u).trans_eq (he _ ht u).symm,?_⟩,he⟩
  · intro t ht u
    rcases (hD.nonneg _ ht).eq_or_lt with ht'|ht'
    · subst t
      apply ((hb 0 ⟨le_rfl,hT₀.le⟩).2 u).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto ((0:ℝ),u.val)).eventually
        (gt_mem_nhds hT₀)] with q hq
      by_cases h₀ : 0 ≤ q.1
      · exact congrFun ((show s q.1 = _ from ite_eq_left h₀).trans (hb q.1 ⟨h₀,hq.le⟩).1.symm) _
      · exact congrFun (show s q.1 = b q.1 from ite_eq_right h₀) _
    · obtain ⟨r,hr,ht'',_⟩ := hD.later _ ht
      obtain ⟨b',hb'⟩ := h.local_height hD hr
      apply ((hb' t ⟨ht'.le,ht''.le⟩).2 u).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto (t,u.val)).eventually
        (Icc_mem_nhds ht' ht'')] with q hq
      exact congrFun ((show s q.1 = _ from ite_eq_left hq.1).trans (hb' q.1 hq).1.symm) _
  · intro t ht u
    simp_rw [he _ ht]
    exact (h.surface _ ht).radii _

theorem Geometry.gauss {Z : Surface n} {w : Sphere n → Sphere n}
    (h : Geometry D s) (ht : t ∈ D) (ho : Embedding.Outward Z w)
    (he : ∀ u : Sphere n, s t u.val = Embedding.support Z u) (y : Sphere n) :
    Z y = G s t (w y).val := by
  let _ : Nonempty (Directions n) := ⟨y⟩
  obtain ⟨B,h₀,hB⟩ := h.model ht
  rw [gauss_eq h₀]
  apply B.eq_gauss (B.body_support hB)
  · intro u
    change ⟪Z y,u.val⟫ ≤ B.s u.val
    rw [h₀,he]
    exact (Embedding.support_max _ _).2 (mem_range_self y)
  · rw [h₀,he,Embedding.contact_value (ho.supporting y)]

end RadiiFlow.Motion
