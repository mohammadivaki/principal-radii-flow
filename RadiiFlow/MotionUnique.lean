module

public import RadiiFlow.MotionSurface
public import RadiiFlow.Comparison

/-! # Uniqueness with the initial parametrization fixed

The normal component of the velocity gives (1.3). Comparison first
identifies the supports. The tangential component gives the same
equation for the moving normals of both parametrizations. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.LabelFlow ChristoffelMinkowski.Continuation
open ChristoffelMinkowski.Spherical.Space

namespace RadiiFlow.Motion

variable {n k : ℕ} {p t T : ℝ} {D : Set ℝ} {s : ℝ → Ambient n → ℝ}
  {φ : Profile n} {X Y : ℝ → Surface n} {ν μ : ℝ → Sphere n → Sphere n}

def density (k : ℕ) (s : ℝ → Ambient n → ℝ) (t : ℝ) : Profile n :=
  fun u => Newton.density k (s t) u / (n.choose k : ℝ)

theorem Geometry.continuous (h : Geometry D s) (k : ℕ) :
    ContinuousOn (fun q : ℝ × Sphere n => s q.1 q.2.val) (D ×ˢ univ) ∧
    ContinuousOn (density k s).uncurry (D ×ˢ univ) := by
  let f := fun q : ℝ × Sphere n => (q.1,q.2.val)
  have hc : Continuous f := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  refine ⟨fun q hq => ((h.smooth _ hq.1 q.2).continuousAt.comp (x:=q) (f:=f)
    hc.continuousAt).continuousWithinAt,?_⟩
  have hh : ContinuousOn (fun q : ℝ × Sphere n =>
      Newton.ambientDensity k (s q.1) q.2.val / (n.choose k : ℝ)) (D ×ˢ univ) := by
    refine ContinuousOn.div_const ?_ _
    exact fun q hq => ((Newton.smooth_ambientDensity k (h.smooth _ hq.1 q.2)).continuousAt.comp
      (x:=q) (f:=f) hc.continuousAt).continuousWithinAt
  simpa only [Function.uncurry,density,Newton.ambientDensity_dir] using! hh

theorem Geometry.hasDensity (h : Geometry D s) (ht : t ∈ D) (k : ℕ) :
    HasDensity k (fun u => s t u.val) (density k s t) := by
  intro u
  obtain ⟨r,hr⟩ := h.radii _ ht u
  exact ⟨r,hr,by rw [sigma,density,Newton.density_eq k (h.spatial ht) hr]⟩

theorem Solves.components (h : Solves k p φ D X ν) (hD : Window D)
    (hkn : k ≤ n) (hg : Geometry D s)
    (he : ∀ t ∈ D, ∀ u : Sphere n, s t u.val = support X t u)
    (ht : t ∈ D) (y : Sphere n) :
    dt s t (ν t y).val =
        speed p (φ (ν t y)) (support X t (ν t y)) (density k s t (ν t y)) ∧
      HasDerivWithinAt (fun r => (ν r y).val) (field s t (ν t y).val) D t := by
  let _ : Nonempty (Sphere n) := ⟨y⟩
  obtain ⟨κ,hκ,hr,hx⟩ := h.equation t ht y
  have hr' : PrincipalRadii (fun u => s t u.val) (ν t y) (fun i => (κ i)⁻¹) := by
    simp_rw [he _ ht]
    exact hr
  have hc : ⟪X t y,(ν t y).val⟫ = support X t (ν t y) :=
    (Embedding.contact_value ((h.outward _ ht).supporting y)).symm
  rw [hc,curvature_ratio hkn hκ,sigma,← Newton.density_eq k (hg.spatial ht) hr'] at hx
  have he' (r) (hr : r ∈ D) : G s r (ν r y).val = X r y :=
    (hg.gauss hr (h.outward r hr) (he r hr) y).symm
  obtain ⟨v,hv⟩ := h.normal.derivative hD ht y
  have hd := hg.recover hD ht (ν:=fun r => ν r y) hv (hx.congr he' (he' t ht))
  exact ⟨hd.1,hv.congr_deriv hd.2⟩

theorem Solves.expands (h : Solves k p φ D X ν) (hD : Window D)
    (hkn : k ≤ n) (hg : Geometry D s)
    (he : ∀ t ∈ D, ∀ u : Sphere n, s t u.val = support X t u) :
    ExpandsOn k p φ D (support X) (density k s) := by
  intro t ht
  have hd := hg.hasDensity ht k
  simp_rw [he _ ht] at hd
  refine ⟨hd,fun u => ⟨h.positive t ht u,?_⟩⟩
  obtain ⟨y,rfl⟩ := h.surjective ht u
  have hh := has_dt ((hg.smooth t ht (ν t y)).differentiableAt (by simp))
  rw [(h.components hD hkn hg he ht y).1] at hh
  exact hh.hasDerivWithinAt.congr (fun r hr => (he r hr _).symm) (he t ht _).symm

theorem Solves.support_flow (h : Solves k p φ D X ν) (hD : Window D)
    (hkn : k ≤ n) :
    ∃ S, ExpandsOn k p φ D (support X) S ∧ ContinuousOn (support X).uncurry (D ×ˢ univ) ∧
      ContinuousOn S.uncurry (D ×ˢ univ) := by
  obtain ⟨s,hg,he⟩ := h.geometry hD
  obtain ⟨hc,hs⟩ := hg.continuous k
  exact ⟨_,h.expands hD hkn hg he,hc.congr (fun q hq => (he _ hq.1 _).symm),hs⟩

private theorem restrict {H S : ℝ → Profile n} (hf : ExpandsOn k p φ D H S)
    (ht : Icc 0 T ⊆ D) : ExpandsOn k p φ (Icc 0 T) H S := by
  intro t h
  obtain ⟨hd,h'⟩ := hf t (ht h)
  exact ⟨hd,fun u => ⟨(h' u).1,(h' u).2.mono ht⟩⟩

theorem Solves.unique (h : Solves k p φ D X ν) (g : Solves k p φ D Y μ)
    (hD : Window D) (hkn : k ≤ n) (hφ : ∀ u, 0 < φ u) (cp : Continuous φ) (hi : X 0 = Y 0) :
    EqOn X Y D ∧ EqOn ν μ D := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨S,hf,hx,hs⟩ := h.support_flow hD hkn
  obtain ⟨Z,hg,hy,hz⟩ := g.support_flow hD hkn
  have he : EqOn (support X) (support Y) D := by
    intro t ht
    have hc := hD.slab ht
    have hi' : support X 0 = support Y 0 := by rw [support,support,hi]
    have hu := (restrict hf hc).unique hkn hφ cp (restrict hg hc)
      (hx.mono (prod_mono_left hc)) (hy.mono (prod_mono_left hc))
      (hs.mono (prod_mono_left hc)) (hz.mono (prod_mono_left hc)) hi'
    exact hu.1 (right_mem_Icc.mpr (hD.nonneg _ ht))
  obtain ⟨s,hb,hh⟩ := h.geometry hD
  have hh' (t) (ht : t ∈ D) (u : Sphere n) : s t u.val = support Y t u :=
    (hh t ht u).trans (congrFun (he ht) _)
  have hn : Follows D s ν := fun _ ht y => (h.components hD hkn hb hh ht y).2
  have hm : Follows D s μ := fun _ ht y => (g.components hD hkn hb hh' ht y).2
  have h₀ : ν 0 = μ 0 := by
    funext y
    apply (h.outward _ hD.start).unique
    rw [hi]
    exact (g.outward _ hD.start).supporting y
  have hv := Follows.unique hb hD hn hm h₀
  refine ⟨fun t ht => ContinuousMap.ext fun y => ?_,hv⟩
  rw [hb.gauss ht (h.outward _ ht) (hh t ht),hb.gauss ht (g.outward _ ht) (hh' t ht),hv ht]

end RadiiFlow.Motion
