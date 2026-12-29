module

public import RadiiFlow.LocalProblem

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace Local
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal
variable {n k j : ℕ} {α : ℝ≥0} {p c T M : ℝ} {φ s : Ambient n → ℝ}

structure Evolution (D : Problem α j p φ s T c) where
  Y : States n α T
  u : ℝ → Ambient n → ℝ
  near : ‖Y - D.Z‖ ≤ D.R/4
  initial : u 0 = s
  spatial : ∀ t : ℝ, ∀ x : Directions n, ContDiffAt ℝ 2 (u t) x.val
  trace : ∀ (x : Directions n) (t : Icc (0:ℝ) T), Y (slabMk x t) = state (u t) x.val
  rate : ∀ (x : Directions n) (t : Icc (0:ℝ) T), HasDerivWithinAt (fun r => u r x.val)
    (rhs (j+1) p φ (Y (slabMk x t))) (Icc 0 T) t

/-- Solve (1.3) by subtracting the first time Taylor polynomial of the support.
The linearized operator acts on the remainder with zero initial data. -/
theorem Problem.evolution (D : Problem α j p φ s T c) : Nonempty (Evolution D) := by
  have hb : Contraction.Small D.Z D.R D.ε (fun _ => D.b) := by
    refine ⟨fun _ _ => D.seed_bound,fun _ _ _ _ => ?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans D.seed_bound) (norm_nonneg _)
  obtain ⟨Y,hy,hfix⟩ := D.frozen.exists_solution D.scales hb
  have hm : Y ∈ closedBall D.Z D.R := by
    rw [mem_closedBall,dist_eq_norm]
    linarith [D.scales.Rpos]
  let g := D.P Y - D.P D.Z - fderiv ℝ D.P D.Z (Y - D.Z - D.b)
  obtain ⟨w,hw₀,hw,he⟩ := D.solve.solve g
  let f := firstSpeed (j+1) p φ s
  let u := fun t x => s x + t * f x + w t x
  have hs (x : Directions n) : ContDiffAt ℝ 2 s x.val := (D.data.smooth x).of_le (by simp)
  have hf (x : Directions n) (t : ℝ) : ContDiffAt ℝ 2 (fun y => t * f y) x.val :=
    contDiffAt_const.mul ((D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p x).of_le
      (by simp))
  have heq : Y - D.Z - D.b = D.W g := by
    change Y = D.Z + D.b + D.W g at hfix
    exact (congrArg (fun U => U - D.Z - D.b) hfix).trans (by abel)
  refine ⟨⟨Y,u,hy,?_,fun t x => ((hs x).add (hf x t)).add (hw t).contDiffAt,?_,?_⟩⟩
  · funext x
    simp [u,hw₀]
  · intro x t
    change Y = D.Z + D.b + D.W g at hfix
    rw [hfix,HolderSpace.add_apply,HolderSpace.add_apply,D.trace.value,space_slabMk,
      D.seed_value,(he x t).1]
    unfold u
    rw [state_add ((hs x).add (hf x t)) (hw t).contDiffAt,state_add (hs x) (hf x t)]
  · intro x t
    have hh := D.angular_value (Y - D.Z - D.b) x t (hw t).contDiffAt
      (by rw [heq,(he x t).1])
    have ha := ((((hasDerivAt_id' (t:ℝ)).mul_const (f x.val)).const_add
      (s x.val)).hasDerivWithinAt (s := Icc 0 T)).add (he x t).2
    apply ha.congr_deriv
    unfold g f
    rw [HolderSpace.sub_apply,HolderSpace.sub_apply,D.model.value Y _ (D.inside hm _),
      D.initial_value,space_slabMk,hh]
    ring

namespace Evolution
variable {D : Problem α j p φ s T c} (U : Evolution D)

theorem convex (x : Directions n) (t : Icc (0:ℝ) T) :
    0 < U.u t x.val ∧ ∀ v : Directions n, ⟪x.val,v.val⟫ = 0 →
      0 < form (U.u t) x.val v.val v.val := by
  apply support_close (D.data.lower x) (D.data.strict x)
  have hh := (U.Y - D.Z).norm_apply_le (slabMk x t)
  rw [HolderSpace.sub_apply,U.trace,D.trace.value,space_slabMk] at hh
  exact hh.trans_lt (by linarith [D.radius,D.data.positive,U.near])

theorem equation (x : Directions n) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => U.u r x.val)
      (speed p (φ x.val) (U.u t x.val)
        (Newton.density (j+1) (U.u t) x / (n.choose (j+1) : ℝ))) (Icc 0 T) t := by
  have he := U.rate x t
  rwa [U.trace,rhs_state] at he

end Evolution
end Local
end RadiiFlow
