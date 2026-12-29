module

public import RadiiFlow.LocalEvolution
public import RadiiFlow.ClassicalRadii
public import RadiiFlow.Comparison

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

namespace Evolution

variable {D : Problem α j p φ s T c} (U : Evolution D)

def h (t : ℝ) (x : Directions n) := U.u t x.val
def σ (t : ℝ) (x : Directions n) :=
  density (j+1) (U.u t) x / (n.choose (j+1) : ℝ)

theorem expands : ExpandsOn (j+1) p (fun u => φ u.val) (Icc 0 T) U.h U.σ := by
  intro t ht
  let a : Icc (0:ℝ) T := ⟨t,ht⟩
  exact ⟨fun x => ClassicalRadii.at_normal x (U.spatial t x) (U.convex x a).2 (j+1),
    fun x => ⟨(U.convex x a).1,U.equation x a⟩⟩

theorem joint : ContinuousOn U.h.uncurry (Icc 0 T ×ˢ univ) ∧
    ContinuousOn U.σ.uncurry (Icc 0 T ×ˢ univ) := by
  let A := Icc (0:ℝ) T ×ˢ (univ : Set (Directions n))
  let F : A → Directions n × Icc (0:ℝ) T := fun q => (q.val.2,⟨q.val.1,q.prop.1⟩)
  have hc : Continuous F :=
    continuous_subtypeVal.snd.prodMk (continuous_subtypeVal.fst.subtype_mk _)
  have hg := U.Y.continuous.comp (continuous_slabMk.comp hc)
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    apply hg.snd.fst.congr
    intro q
    simp only [Function.comp_apply,F,U.trace]
    rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    apply (((polynomial_smooth (n := n) (j+1)).continuous.comp hg).div_const
      (n.choose (j+1) : ℝ)).congr
    intro q
    simp only [Function.comp_apply,F,U.trace,polynomial_state]
    rfl

end Evolution


/-- Short-time existence and uniqueness in the support-function formulation.
Both h and σₖ are jointly continuous up to the initial time. -/
theorem local_existence (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ u : Directions n, 0 < φ u.val) (hd : Initial c s) :
    ∃ T : ℝ, 0 < T ∧ ∃ (H S : ℝ → Profile n), H 0 = (fun x => s x.val) ∧
      ExpandsOn k p (fun u => φ u.val) (Icc 0 T) H S ∧
      ContinuousOn H.uncurry (Icc 0 T ×ˢ univ) ∧ ContinuousOn S.uncurry (Icc 0 T ×ˢ univ) ∧
      ∀ G Z : ℝ → Profile n, G 0 = (fun x => s x.val) →
        ExpandsOn k p (fun u => φ u.val) (Icc 0 T) G Z →
        ContinuousOn G.uncurry (Icc 0 T ×ˢ univ) → ContinuousOn Z.uncurry (Icc 0 T ×ˢ univ) →
        EqOn H G (Icc 0 T) ∧ EqOn S Z (Icc 0 T) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨T,hT,⟨D⟩⟩ := short_problem (α := 1/2) (by norm_num) (by norm_num)
    hkn p hφ hpos hd
  obtain ⟨U⟩ := D.evolution
  have he : U.h 0 = fun x => s x.val := by funext x; rw [Evolution.h,U.initial]
  refine ⟨T,hT,U.h,U.σ,he,U.expands,U.joint.1,U.joint.2,?_⟩
  intro G Z hi hf hg hz
  exact ExpandsOn.unique hkn hpos (hφ.continuous.comp continuous_subtypeVal)
    U.expands hf U.joint.1 hg U.joint.2 hz (he.trans hi.symm)

end Local
end RadiiFlow
