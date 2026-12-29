module

public import RadiiFlow.LossLocalGap

/-! # The loss of the support inequality persists for small positive perturbations -/

@[expose] public section
noncomputable section
namespace RadiiFlow.LossLocal

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime

variable {n j : ℕ} {α : ℝ≥0} {p c T : ℝ} {a : Directions n} {φ : Ambient n → ℝ}
    {D : Setup α j p φ (support a) T c}

private theorem right_below {f : ℝ → ℝ} {b : ℝ} (hT : 0 < T)
    (hf : HasDerivWithinAt f b (Icc 0 T) 0) (hb : b < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < f 0 := by
  have hd : HasDerivWithinAt f b (Ioi 0) 0 :=
    hf.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hT)
  have he := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp hd
  filter_upwards [he.eventually (gt_mem_nhds hb),self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field,sub_zero] at ht
  exact lt_of_not_ge fun h => ht.not_ge (div_nonneg (sub_nonneg.mpr h) (le_of_lt ht'))

private theorem rate_zero (hj : j+1 < n) (P : Path D 0)
    (hφ : ∀ u : Directions n, φ u.val = Loss.rotational a (Loss.weight (p+↑(j+1)-1)) u)
    (x : Directions n) :
    HasDerivWithinAt (fun t => P.h t x)
      (Loss.rotational a (initialSpeed n (j+1) p) x) (Icc 0 T) 0 := by
  have he := P.rate x (initial D.time)
  rw [P.trace,show (initial D.time).val = (0:ℝ) from rfl, P.initial] at he
  simp only [add_zero] at he
  rw [← speed_value hj hφ]
  exact he

def atPoint (q : Cyl (Directions n) T) : States n α T →L[ℝ] State n :=
  LinearMap.mkContinuous
    ({toFun := fun Y : States n α T => Y q
      map_add' := fun X Y => HolderSpace.add_apply X Y q
      map_smul' := fun r X => HolderSpace.smul_apply r X q} :
      States n α T →ₗ[ℝ] State n) 1 fun Y => by simpa using Y.norm_apply_le q

theorem smooth_values {U : ℝ → States n α T} (hU : ContDiffAt ℝ ∞ U 0)
    (t : Icc (0:ℝ) T) (x : Directions n) :
    ContDiffAt ℝ ∞ (fun r => (U r (slabMk x t)).2.1) 0 :=
  (((atPoint (α := α) (slabMk x t)).contDiff.contDiffAt.comp 0 hU).snd).fst

/-- The perturbation and the time of failure of the support inequality
can both be made arbitrarily small. -/
theorem nearby_failure (hj : j+1 < n) (hp : 0 < p+↑(j+1)-1)
    (hφ : ∀ u : Directions n, φ u.val = Loss.rotational a (Loss.weight (p+↑(j+1)-1)) u)
    (D : Setup α j p φ (support a) T c) {d : ℝ} (hd : 0 < d) :
    ∃ r ∈ Ioo (0:ℝ) d, ∃ t ∈ Ioo (0:ℝ) (min T d), ∃ P : Path D r,
      ¬ ∃ K : Set (Ambient n), Support.IsSupport K (P.h t) := by
  obtain ⟨x,y,z,b,h₀,hneg,hgap⟩ := gap_test (Nat.succ_pos j) hj hp a
  obtain ⟨U,hU,hp'⟩ := D.family
  obtain ⟨P₀,hP₀⟩ := hp'.self_of_nhds.2
  have he : P₀.h 0 = Loss.rotational a Loss.profile := by
    funext u
    simp only [Path.h,P₀.initial,support_value,add_zero]
  have hrate := ((rate_zero hj P₀ hφ y).fun_add (rate_zero hj P₀ hφ z)).fun_sub
    ((rate_zero hj P₀ hφ x).const_mul (2*b))
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), gap x y z b (P₀.h t) < gap x y z b (P₀.h 0) :=
    right_below D.time hrate hneg
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (min T d) :=
    (nhdsGT_basis _).mem_of_mem (lt_min D.time hd)
  obtain ⟨t,ht',hg⟩ := (ht.and hf).exists
  rw [he,h₀] at hg
  let t' : Icc (0:ℝ) T := ⟨t,ht'.1.le,(lt_min_iff.mp ht'.2).1.le⟩
  let F (r : ℝ) (u : Directions n) := (U r (slabMk u t')).2.1
  have hF (u) : ContinuousAt (fun r => F r u) 0 := (smooth_values hU t' u).continuousAt
  have hc : ContinuousAt (fun r => gap x y z b (F r)) 0 :=
    ((hF y).add (hF z)).sub (continuousAt_const.mul (hF x))
  have hz : F 0 = P₀.h t := by
    funext u
    unfold F
    rw [← hP₀,P₀.value]
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), gap x y z b (F r) < 0 :=
    hc.eventually (gt_mem_nhds (show gap x y z b (F 0) < 0 by rwa [hz]))
  obtain ⟨r,hr,⟨_,P,hP⟩,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 d from
    (nhdsGT_basis _).mem_of_mem hd).and ((hp'.and hu).filter_mono nhdsWithin_le_nhds)).exists
  have hr'' : F r = P.h t := by
    funext u
    unfold F
    rw [← hP,P.value]
  refine ⟨r,hr,t,ht',P,?_⟩
  rintro ⟨K,hK⟩
  rw [hr''] at hr'
  exact hr'.not_ge (hgap _ K hK)

end RadiiFlow.LossLocal
