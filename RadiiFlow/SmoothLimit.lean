module

public import RadiiFlow.Evolution
public import ChristoffelMinkowski.SmoothFlow
public import ChristoffelMinkowski.Gauss

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace Orbit
open InnerProductSpace

/- The private calculus lemmas below are from ChristoffelMinkowski/Gauss.lean,
   revision e518bbe. They apply equally to the uncentered flow. -/
section Regularity

variable {E : Type*} [TopologicalSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : Set (E × V)}
    {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

private structure Regular (T : Set (E × V)) (f : E → V → A) : Prop where
  smooth : ∀ p ∈ T, ContDiffAt ℝ ∞ (f p.1) p.2
  cont : ∀ m : ℕ, ContinuousOn (fun p => iteratedFDeriv ℝ m (f p.1) p.2) T

variable {f : E → V → A} {g : E → V → B}

private lemma Regular.der (hf : Regular T f) :
    Regular T (fun y => fderiv ℝ (f y)) := by
  refine ⟨fun p hp => (hf.smooth p hp).fderiv_right (by simp), fun m => ?_⟩
  have H := (continuousMultilinearCurryRightEquiv' ℝ m V A).continuous.comp_continuousOn
    (hf.cont (m+1))
  simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using H

private lemma Regular.val (hf : Regular T f) : ContinuousOn (fun p => f p.1 p.2) T := by
  have H := (continuousMultilinearCurryFin0 ℝ V A).continuous.comp_continuousOn (hf.cont 0)
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using H

private lemma Regular.bilin (hf : Regular T f) (hg : Regular T g) (L : A →L[ℝ] B →L[ℝ] C) :
    Regular T (fun y u => L (f y u) (g y u)) := by
  refine ⟨fun p hp => (L.contDiff.contDiffAt.comp _ (hf.smooth p hp)).clm_apply
    (hg.smooth p hp), fun m => ?_⟩
  induction m generalizing A B C with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ V C).symm.continuous.comp_continuousOn
      ((L.continuous.comp_continuousOn hf.val).clm_apply hg.val)
  | succ m ih =>
    have H := (ih hf hg.der (L.precompR V)).add (ih hf.der hg (L.precompL V))
    apply ((continuousMultilinearCurryRightEquiv' ℝ m V C).symm.continuous.comp_continuousOn H).congr
    intro p hp
    dsimp only
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, Function.comp_apply]
    congr 1
    have Hf := hf.smooth p hp
    have Hg := hg.smooth p hp
    have he : fderiv ℝ (fun u => L (f p.1 u) (g p.1 u)) =ᶠ[𝓝 p.2]
        fun u => L.precompR V (f p.1 u) (fderiv ℝ (g p.1) u) +
          L.precompL V (fderiv ℝ (f p.1) u) (g p.1 u) := by
      filter_upwards [(Hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
        (Hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with u h₁ h₂
      exact (L.hasFDerivAt_of_bilinear (h₁.differentiableAt (by simp)).hasFDerivAt
        (h₂.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [(he.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    exact fun_iteratedFDeriv_add_apply
      (((L.precompR V).contDiff.contDiffAt.comp _ (Hf.of_le (by simp))).clm_apply
        (Hg.fderiv_right (by simp)))
      (((L.precompL V).contDiff.contDiffAt.comp _ (Hf.fderiv_right (by simp))).clm_apply
        (Hg.of_le (by simp)))

private lemma Regular.add {h : E → V → A} (hf : Regular T f) (hh : Regular T h) :
    Regular T (fun y u => f y u + h y u) := by
  refine ⟨fun p hp => (hf.smooth p hp).add (hh.smooth p hp), fun m => ?_⟩
  apply ((hf.cont m).add (hh.cont m)).congr
  exact fun p hp => fun_iteratedFDeriv_add_apply ((hf.smooth p hp).of_le (by simp))
    ((hh.smooth p hp).of_le (by simp))

private lemma Regular.fixed {h : V → A} (hh : ContDiff ℝ ∞ h) : Regular T (fun _ => h) :=
  ⟨fun _ _ => hh.contDiffAt, fun _ =>
    ((hh.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn⟩

end Regularity

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Profile n} {p : ℝ} {Y : Set E} {A : SupportSpace E n k} {y : E}

def inverseGauss (h : C(Sphere n, ℝ)) (u : Space n) : Space n :=
  extend h u • u + ((toDual ℝ (Space n)).symm (fderiv ℝ (extend h) u)
    - (fderiv ℝ (extend h) u u) • u)

def SmoothConvergence {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → Space n → V) (g : Space n → V) : Prop :=
  ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (f t))
    (iteratedFDeriv ℝ m g) atTop (Metric.sphere (0 : Space n) 1)

private theorem reg (H : A.Bounds Y) :
    Regular (closure Y ×ˢ Metric.sphere (0 : Space n) 1) (fun x => extend (A.S x)) := by
  obtain ⟨K,hK,hs,hu⟩ := exists_compact_between (isCompact_sphere _ _) H.openSet H.contains
  have hb := A.closure_bounds H.openSet hK hu H.smooth H.bound
  refine ⟨fun p hp => (hb p.1 hp.1).1.contDiffAt (isOpen_interior.mem_nhds (hs hp.2)), ?_⟩
  exact Compactness.continuous_derivatives (f := fun x => extend (A.S x))
    isOpen_interior hs (fun w _ => (A.extend_continuous w).continuousOn)
    (fun x hx => (hb x hx).1) (fun m x hx => (hb x hx).2 m)

omit [NormedSpace ℝ E] in
private theorem conv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → Space n → V} (hr : Regular (closure Y ×ˢ Metric.sphere (0 : Space n) 1) f)
    {z : ℝ → E} (hz : ∀ t ∈ Ici 0, z t ∈ closure Y)
    (hy : y ∈ closure Y) (ht : Tendsto z atTop (𝓝 y)) :
    SmoothConvergence (fun t => f (z t)) (f y) := by
  have htk : Tendsto z atTop (𝓝[closure Y] y) := tendsto_nhdsWithin_iff.mpr
    ⟨ht, (eventually_ge_atTop (0 : ℝ)).mono hz⟩
  intro m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨U, hU, h⟩ := (isCompact_sphere (0 : Space n) 1).mem_uniformity_of_prod
    (f := fun w => iteratedFDeriv ℝ m (f w)) (hr.cont m) hy (Metric.dist_mem_uniformity hε)
  filter_upwards [htk.eventually hU] with t htu
  intro w hw
  rw [dist_comm]
  exact h _ htu w hw

theorem smooth_limit {z : ℝ → E} (H : A.Bounds (z '' Ici 0))
    (hy : y ∈ closure (z '' Ici 0)) (ht : Tendsto z atTop (𝓝 y)) :
    SmoothConvergence (fun t => extend (A.S (z t))) (extend (A.S y)) ∧
    SmoothConvergence (fun t => inverseGauss (A.S (z t))) (inverseGauss (A.S y)) := by
  have hz (t : ℝ) (ht : t ∈ Ici 0) : z t ∈ closure (z '' Ici 0) := subset_closure ⟨t,ht,rfl⟩
  have hs := reg H
  refine ⟨conv hs hz hy ht,?_⟩
  let T := closure (z '' Ici 0) ×ˢ Metric.sphere (0 : Space n) 1
  have hu : Regular T (fun _ u => u) := Regular.fixed contDiff_id
  let L : (Space n →L[ℝ] ℝ) →L[ℝ] Space n :=
    (toDual ℝ (Space n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : Regular T (fun _ _ => L) := Regular.fixed contDiff_const
  have hg := hL.bilin hs.der (ContinuousLinearMap.apply ℝ (Space n) |>.flip)
  have hc := hs.der.bilin hu (ContinuousLinearMap.apply ℝ ℝ |>.flip)
  let M := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Space n →L[ℝ] Space n)
  have hx : Regular T (fun w u => inverseGauss (A.S w) u) := by
    simp only [inverseGauss, sub_eq_add_neg]
    exact (hs.bilin hu M).add (hg.add (hc.bilin hu (-M)))
  exact conv hx hz hy ht

theorem contact (H : A.Bounds Y) (hy : y ∈ closure Y) (u : Sphere n) :
    inverseGauss (A.S y) u.val ∈ A.J y ∧
    ∀ x ∈ A.J y, ⟪x,u.val⟫ = A.S y u ↔ x = inverseGauss (A.S y) u.val := by
  obtain ⟨B,hv,hs⟩ := H.limit_support y hy
  have he : ⇑(A.S y) = fun v : Sphere n => B.s v.val := by ext v; rw [hv, extend_dir]
  have hi : B.gauss = inverseGauss (A.S y) := by
    funext w
    simp only [WeakLimit.Support.gauss,WeakLimit.Support.sphericalGradient,hv,inverseGauss]
  have hc := (A.of_strict hv hs).2.1
  rw [he] at hc
  rw [← hi, he]
  exact ⟨B.gauss_mem hc u,fun x hx => ⟨B.eq_gauss hc hx u, fun h => h ▸ B.gauss_normal u⟩⟩

end Orbit
end RadiiFlow
