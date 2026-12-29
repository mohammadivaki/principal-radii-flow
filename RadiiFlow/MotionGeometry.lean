module

public import RadiiFlow.ShortTime
public import ChristoffelMinkowski.LabelFlowSlab
public import ChristoffelMinkowski.FamilyDensity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # The inverse Gauss map on the time interval of (1.3)

On each compact subinterval the solution is smooth up to the initial
time. Seeley's extension gives a smooth representative across this time.
The support function determines the Gauss parametrization and its
differential on the tangent space. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.LabelFlow ChristoffelMinkowski.Continuation

namespace RadiiFlow.Motion

variable {n k : ℕ} {p a t T : ℝ} {D : Set ℝ} {s : ℝ → Ambient n → ℝ}
  {φ : Profile n} {H S : ℝ → Profile n}

structure Window (D : Set ℝ) : Prop where
  start : 0 ∈ D
  nonneg : ∀ t ∈ D, 0 ≤ t
  later : ∀ t ∈ D, ∃ T ∈ D, t < T ∧ Icc 0 T ⊆ D

theorem Window.finite (hT : 0 < T) : Window (Ico 0 T) := by
  refine ⟨⟨le_rfl,hT⟩,fun _ h => h.1,fun t ht => ?_⟩
  obtain ⟨r,h,h'⟩ := exists_between ht.2
  exact ⟨r,⟨ht.1.trans h.le,h'⟩,h,fun _ h₁ => ⟨h₁.1,h₁.2.trans_lt h'⟩⟩

theorem Window.infinite : Window (Ici 0) := by
  refine ⟨le_rfl,fun _ h => h,fun t ht => ?_⟩
  have h : t < t+1 := by linarith
  exact ⟨_,(show 0 ≤ t from ht).trans h.le,h,fun _ h' => h'.1⟩

theorem Window.slab (h : Window D) (ht : t ∈ D) : Icc 0 t ⊆ D := by
  obtain ⟨_,_,h',hf⟩ := h.later _ ht
  exact (Icc_subset_Icc_right h'.le).trans hf

theorem Window.unique (h : Window D) (ht : t ∈ D) : UniqueDiffWithinAt ℝ D t := by
  obtain ⟨T,_,h',hf⟩ := h.later _ ht
  exact (uniqueDiffOn_Icc ((h.nonneg _ ht).trans_lt h') t ⟨h.nonneg _ ht,h'.le⟩).mono hf

structure Geometry (D : Set ℝ) (s : ℝ → Ambient n → ℝ) : Prop where
  smooth : ∀ t ∈ D, ∀ u : Sphere n, ContDiffAt ℝ ∞ s.uncurry (t,u.val)
  positive : ∀ t ∈ D, ∀ u : Sphere n, 0 < s t u.val
  radii : ∀ t ∈ D, ∀ u : Sphere n, ∃ r, PrincipalRadii (fun v => s t v.val) u r

theorem Geometry.spatial (h : Geometry D s) (ht : t ∈ D) :
    Newton.Smooth (s t) := fun u =>
  (h.smooth t ht u).comp (f := fun x => (t,x)) u.val
    (contDiffAt_const.prodMk contDiffAt_id)

theorem Geometry.model (h : Geometry D s) (ht : t ∈ D) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.s = s t ∧ B.Strict := by
  choose r hr using h.radii t ht
  let B : WeakLimit.Support (Ambient n) n := {
    s := s t
    smooth := h.spatial ht
    positive := h.positive t ht
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => ((hr u).reorder (Tuple.sort _)).2 }
  exact ⟨B, rfl, fun u i => (hr u).1 _⟩

open TauCeti.HalfSpaceExtension

private theorem representative (hD : Window D)
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H) :
    ∃ s : ℝ → Ambient n → ℝ, (∀ t ∈ D, ∀ u : Sphere n, s t u.val = H t u) ∧
      ∀ t ∈ D, ∀ u : Sphere n, ContDiffAt ℝ ∞ s.uncurry (t,u.val) := by
  obtain ⟨T,hT,hT₀,_⟩ := hD.later _ hD.start
  obtain ⟨g,he,hr,hg⟩ := hs T hT hT₀
  obtain ⟨χ,hχ,_,h₁,hc,hsub⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_Iio (singleton_subset_iff.mpr (show (0:ℝ) ∈ Iio T from hT₀))
  let F := fun p : ℝ × Ambient n => χ p.1 * g.uncurry p
  let s := fun t x => if 0 ≤ t then g t x else seeleyExtension F (t,x)
  have he' (r : ℝ) (hr : 0 ≤ r) : s r = g r := by simp [s,hr]
  refine ⟨s,fun t ht u => (congrFun (he' t (hD.nonneg _ ht)) _).trans (he t u),?_⟩
  intro t ht u
  rcases (hD.nonneg _ ht).eq_or_lt with h₀ | h₀
  · subst t
    apply (smooth_reflection (f:=g.uncurry) (fun r h => hg r ⟨h.1,h.2.le⟩ u)
      hχ hc hsub).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto ((0:ℝ),u.val)).eventually
      (h₁ 0 (mem_singleton _))] with p hp
    change χ p.1 = 1 at hp
    change s p.1 p.2 = seeleyExtension F p
    by_cases h₀ : 0 ≤ p.1
    · rw [he' p.1 h₀,seeleyExtension_of_nonneg F h₀]
      simp [F,hp,Function.uncurry]
    · simp only [s,ite_eq_right h₀]
  · obtain ⟨r,hr',ht',_⟩ := hD.later _ ht
    obtain ⟨b,hb,hb',hs'⟩ := hs r hr' (h₀.trans ht')
    have hU : Icc 0 r ×ˢ (univ : Set (Ambient n)) ∈ 𝓝 (t,u.val) :=
      prod_mem_nhds (Icc_mem_nhds h₀ ht') univ_mem
    apply ((hs' t ⟨h₀.le,ht'.le⟩ u).contDiffAt hU).congr_of_eventuallyEq
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    filter_upwards [hU,(continuous_snd.tendsto (t,u.val)).eventually
      (eventually_ne_nhds hu)] with q hq hq'
    let v : Directions n := ⟨‖q.2‖⁻¹ • q.2, by simp [norm_smul,hq']⟩
    have hv : ‖q.2‖ • v.val = q.2 := smul_inv_smul₀ (norm_ne_zero_iff.mpr hq') _
    have ha := hr q.1 v ‖q.2‖ (norm_pos_iff.mpr hq')
    have hc' := hb' q.1 v ‖q.2‖ (norm_pos_iff.mpr hq')
    rw [hv,he] at ha
    rw [hv,hb] at hc'
    exact (congrFun (he' _ hq.1.1) _).trans (ha.trans hc'.symm)

theorem of_expander (hD : Window D) (hf : ExpandsOn k p φ D H S)
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H) :
    ∃ s, Geometry D s ∧ ∀ t ∈ D, ∀ u : Sphere n, s t u.val = H t u := by
  obtain ⟨s,he,hg⟩ := representative hD hs
  refine ⟨s,⟨hg,fun t ht u => ((hf t ht).2 u).1.trans_eq (he t ht u).symm,?_⟩,he⟩
  intro t ht u
  obtain ⟨r,hr,_⟩ := (hf t ht).1 u
  simp_rw [he t ht]
  exact ⟨r,hr⟩

end RadiiFlow.Motion
