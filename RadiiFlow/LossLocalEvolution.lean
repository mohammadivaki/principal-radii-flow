module

public import RadiiFlow.LossLocalProblem
public import RadiiFlow.ClassicalRadii
public import RadiiFlow.Comparison

/-! # A common existence interval for the perturbed initial supports -/

@[expose] public section
noncomputable section
namespace RadiiFlow.LossLocal

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open RadiiFlow.Local
variable {n k j : ℕ} {α : ℝ≥0} {p c T M δ : ℝ} {φ s : Ambient n → ℝ}

structure Path (D : Setup α j p φ s T c) (δ : ℝ) where
  Y : States n α T
  u : ℝ → Ambient n → ℝ
  near : Y ∈ closedBall D.Z D.R
  initial : u 0 = (fun x => s x + δ)
  spatial : ∀ t : ℝ, ∀ x : Directions n, ContDiffAt ℝ 2 (u t) x.val
  trace : ∀ (x : Directions n) (t : Icc (0:ℝ) T), Y (slabMk x t) = state (u t) x.val
  rate : ∀ (x : Directions n) (t : Icc (0:ℝ) T), HasDerivWithinAt (fun r => u r x.val)
    (rhs (j+1) p φ (Y (slabMk x t))) (Icc 0 T) t

namespace Setup
variable (D : Setup α j p φ s T c)

/-- A perturbation by a ball contributes a static term to the first-order
approximation in time. The linearized equation still has zero initial value. -/
theorem seed_direction :
    ∃ B : States n α T, ∀ (x : Directions n) (t : Icc (0:ℝ) T) (δ : ℝ),
      (D.b + δ • B) (slabMk x t) = variation
        (fun y => (t:ℝ) * baseSpeed (j+1) p φ s y + δ) x.val := by
  let f := baseSpeed (j+1) p φ s
  have hc : Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  obtain ⟨_,_,h⟩ := static_smooth D.exponent D.exponent_lt.le (variation_smooth hc)
  obtain ⟨B,hB,_⟩ := h T
  refine ⟨B,fun x t δ => ?_⟩
  have hf : ContDiffAt ℝ 2 (fun y => (t:ℝ) * f y) x.val :=
    contDiffAt_const.mul ((D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p x).of_le
      (by simp))
  rw [HolderSpace.add_apply,D.seed_value,HolderSpace.smul_apply,hB,space_slabMk,
    variation_add hf (contDiffAt_const (c := δ))]
  have hh := variation_smul ((hc x).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)) δ
  simp only [mul_one] at hh
  rw [hh]

theorem family :
    ∃ U : ℝ → States n α T, ContDiffAt ℝ ∞ U 0 ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ U δ ∧ ∃ P : Path D δ, P.Y = U δ := by
  obtain ⟨B,hB⟩ := D.seed_direction
  obtain ⟨U,hU,hfix⟩ := Loss.smooth_perturbation D.frozen D.scales D.seed_bound B
  refine ⟨U,hU,?_⟩
  filter_upwards [hfix] with δ hδ
  refine ⟨hδ.1,?_⟩
  have hd := hδ.2
  let Y := U δ
  let b := D.b + δ • B
  let g := D.P Y - D.P D.Z - fderiv ℝ D.P D.Z (Y - D.Z - b)
  obtain ⟨w,hw₀,hw,he⟩ := D.solve.solve g
  let f := baseSpeed (j+1) p φ s
  let u := fun t x => s x + (t * f x + δ) + w t x
  have hs (x : Directions n) : ContDiffAt ℝ 2 s x.val := (D.data.smooth x).of_le (by simp)
  have hf (x : Directions n) (t : ℝ) : ContDiffAt ℝ 2 (fun y => t * f y + δ) x.val :=
    (contDiffAt_const.mul ((D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p x).of_le
      (by simp))).add contDiffAt_const
  have h : Y = D.Z + b + D.W g := hd.2
  have heq : Y - D.Z - b = D.W g :=
    (congrArg (fun V => V - D.Z - b) h).trans (by abel)
  refine ⟨⟨Y,u,hd.1,?_,fun t x => ((hs x).add (hf x t)).add (hw t).contDiffAt,?_,?_⟩,rfl⟩
  · funext x
    simp [u,hw₀]
  · intro x t
    rw [h,HolderSpace.add_apply,HolderSpace.add_apply,D.trace.value,space_slabMk,
      show b (slabMk x t) = _ from hB x t δ,(he x t).1]
    unfold u
    rw [state_add ((hs x).add (hf x t)) (hw t).contDiffAt,state_add (hs x) (hf x t)]
  · intro x t
    have hh := D.angular_value (Y - D.Z - b) x t (hw t).contDiffAt
      (by rw [heq,(he x t).1])
    have ha := (((((hasDerivAt_id' (t:ℝ)).mul_const (f x.val)).add_const δ).const_add
      (s x.val)).hasDerivWithinAt (s := Icc 0 T)).add (he x t).2
    apply ha.congr_deriv
    unfold g f
    rw [HolderSpace.sub_apply,HolderSpace.sub_apply,D.model.value Y _ (D.inside hd.1 _),
      D.initial_value,space_slabMk,hh]
    ring

end Setup

namespace Path
variable {D : Setup α j p φ s T c} (P : Path D δ)

def h (t : ℝ) (x : Directions n) := P.u t x.val
def σ (t : ℝ) (x : Directions n) :=
  density (j+1) (P.u t) x / (n.choose (j+1) : ℝ)

theorem equation (x : Directions n) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => P.h r x)
      (speed p (φ x.val) (P.h t x) (P.σ t x)) (Icc 0 T) t := by
  have he := P.rate x t
  rwa [P.trace,rhs_state] at he

theorem positive (x : Directions n) (t : Icc (0:ℝ) T) : 0 < P.h t x := by
  have h := (D.inside P.near (slabMk x t)).2
  change c / 2 ≤ (P.Y (slabMk x t)).2.1 at h
  rw [P.trace] at h
  exact (half_pos D.data.positive).trans_le h

theorem value (x : Directions n) (t : Icc (0:ℝ) T) :
    (P.Y (slabMk x t)).2.1 = P.h t x := by rw [P.trace]; rfl

theorem joint : ContinuousOn P.h.uncurry (Icc 0 T ×ˢ univ) ∧
    ContinuousOn P.σ.uncurry (Icc 0 T ×ˢ univ) := by
  let A := Icc (0:ℝ) T ×ˢ (univ : Set (Directions n))
  let F : A → Directions n × Icc (0:ℝ) T := fun q => (q.val.2,⟨q.val.1,q.prop.1⟩)
  have hc : Continuous F :=
    continuous_subtypeVal.snd.prodMk (continuous_subtypeVal.fst.subtype_mk _)
  have hg := P.Y.continuous.comp (continuous_slabMk.comp hc)
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    apply hg.snd.fst.congr
    intro q
    simp only [Function.comp_apply,F,P.trace]
    rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    apply (((polynomial_smooth (n := n) (j+1)).continuous.comp hg).div_const
      (n.choose (j+1) : ℝ)).congr
    intro q
    simp only [Function.comp_apply,F,P.trace,polynomial_state]
    rfl

end Path
end RadiiFlow.LossLocal
