module

public import RadiiFlow.ShortTime
public import RadiiFlow.EntropySphere
public import ChristoffelMinkowski.SpacePath

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

namespace Local
open Metric TauCeti.HalfSpaceExtension

variable {n : ℕ} {T : ℝ} {H : ℝ → Profile n}

theorem homogeneous {f : Ambient n → ℝ} {s : C(Directions n, ℝ)}
    (he : ∀ u : Directions n, f u.val = s u)
    (hr : ∀ u : Directions n, ∀ r : ℝ, 0 < r → f (r • u.val) = f u.val) :
    (fun x => ‖x‖ * f x) = extend s := by
  funext x
  by_cases hx : x = 0
  · simp [hx,extend]
  let u : Directions n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hx]⟩
  have hh := hr u ‖x‖ (norm_pos_iff.mpr hx)
  rw [show ‖x‖ • u.val = x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x,he] at hh
  rw [extend,dite_eq_right hx,hh]

/-- Joint smoothness gives a differentiable curve in the support function
space. We use the Seeley extension at the initial time. -/
theorem SmoothOn.path (hT : 0 < T) (h : SmoothOn T H) :
    Entropy.SmoothPath (Ico 0 T) H := by
  obtain ⟨g,he,hr,hd⟩ := h
  let f := fun t x => ‖x‖ * g t x
  have hf (r) (h : r ∈ Ico 0 T) (u : Directions n) :
      ContDiffWithinAt ℝ ∞ f.uncurry (Icc 0 T ×ˢ univ) (r,u.val) := by
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    exact (contDiffAt_snd.norm ℝ hu).contDiffWithinAt.mul (hd r ⟨h.1,h.2.le⟩ u)
  obtain ⟨χ,hχ,_,h₁,hc,hsub⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_Iio (singleton_subset_iff.mpr (show (0:ℝ) ∈ Iio T from hT))
  let F := fun q : ℝ × Ambient n => χ q.1 * f.uncurry q
  let S := fun t x => if 0 ≤ t then f t x else seeleyExtension F (t,x)
  have he' (r : ℝ) (hr : 0 ≤ r) : S r = f r := by simp [S,hr]
  have hs (r : ℝ) (ht : r ∈ Ico 0 T) (u : Directions n) :
      ContDiffAt ℝ ∞ S.uncurry (r,u.val) := by
    rcases ht.1.eq_or_lt with h₀ | h₀
    · subst r
      apply (LabelFlow.smooth_reflection (fun t h => hf t h u) hχ hc hsub).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto ((0:ℝ),u.val)).eventually
        (h₁ 0 (mem_singleton _))] with q hq
      change χ q.1 = 1 at hq
      change S q.1 q.2 = seeleyExtension F q
      by_cases h₀ : 0 ≤ q.1
      · rw [he' q.1 h₀,seeleyExtension_of_nonneg F h₀]
        simp [F,hq,Function.uncurry]
      · simp only [S,ite_eq_right h₀]
    · have hU : Icc 0 T ×ˢ (univ : Set (Ambient n)) ∈ 𝓝 (r,u.val) :=
        prod_mem_nhds (Icc_mem_nhds h₀ ht.2) univ_mem
      apply ((hf r ht u).contDiffAt hU).congr_of_eventuallyEq
      filter_upwards [hU] with q hq
      exact congrFun (he' q.1 hq.1.1) q.2
  have cs (r) (ht : r ∈ Ico 0 T) : Continuous (H r) := by
    apply (Newton.Smooth.cont (Spherical.Space.smooth_slice (g := S) (hs r ht))).congr
    intro u
    rw [he' r ht.1]
    simp [f,he]
  let s := fun r => if ht : r ∈ Ico 0 T then (⟨H r,cs r ht⟩ : C(Directions n,ℝ)) else 0
  have hx (r) (ht : r ∈ Ico 0 T) : ⇑(s r) = H r := by
    unfold s
    rw [dite_eq_left ht]
    rfl
  have hext (r) (ht : r ∈ Ico 0 T) : S r = extend (s r) := by
    rw [he' r ht.1]
    exact homogeneous (fun u => (he r u).trans (congrFun (hx r ht).symm u)) (hr r)
  obtain ⟨z,hz,hz'⟩ := Spherical.Space.lift_path hext hs
  exact ⟨z,fun r h => (hz r h).continuousAt.continuousWithinAt,
    fun r h => (hz r (interior_subset h)).differentiableWithinAt, fun r h => by rw [hz' r h,hx r h]⟩

end Local
end RadiiFlow
