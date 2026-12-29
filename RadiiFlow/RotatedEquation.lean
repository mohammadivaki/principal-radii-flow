module

public import RadiiFlow.Rotation
public import RadiiFlow.LocalResponse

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
variable {D : Problem α j p φ s T c} {x : Ambient n} {Q : Ambient n → Rotation n}

namespace Evolution

variable (U : Evolution D)

def remainder (U : Evolution D) (t : ℝ) (x : Ambient n) :=
  U.u t x - s x - t * firstSpeed (j+1) p φ s x

theorem remainder_zero (x : Ambient n) : U.remainder 0 x = 0 := by
  simp [remainder,U.initial]

theorem remainder_spatial (t : ℝ) (x : Directions n) :
    ContDiffAt ℝ 2 (U.remainder t) x.val :=
  ((U.spatial t x).sub ((D.data.smooth x).of_le (by simp))).sub
    (contDiffAt_const.mul ((D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p x).of_le
      (by simp)))

theorem remainder_rate (x : Directions n) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => U.remainder r x.val)
      (rhs (j+1) p φ (U.Y (slabMk x t)) - firstSpeed (j+1) p φ s x.val) (Icc 0 T) t := by
  have ha := (hasDerivAt_id' (t:ℝ)).mul_const (firstSpeed (j+1) p φ s x.val)
  rw [one_mul] at ha
  exact ((U.rate x t).sub_const (s x.val)).sub ha.hasDerivWithinAt

theorem remainder_rotate (R : Rotation n) (x : Directions n) (t : Icc (0:ℝ) T) :
    (rotate R U.Y - rotate R D.Z - rotate R D.b) (slabMk x t) =
      variation (U.remainder t ∘ R) x.val := by
  rw [← map_sub,← map_sub,rotate_slabMk,← conjugate_variation]
  congr 1
  let y := rotatePoint R x
  have hs : ContDiffAt ℝ 2 s y.val := (D.data.smooth y).of_le (by simp)
  have hf : ContDiffAt ℝ 2 (fun w => t.val * firstSpeed (j+1) p φ s w) y.val :=
    contDiffAt_const.mul
      ((D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p y).of_le (by simp))
  rw [HolderSpace.sub_apply,HolderSpace.sub_apply,U.trace,D.trace.value,space_slabMk,
    D.seed_value,state_eq,state_eq,add_sub_add_left_eq_sub]
  change _ = variation (U.remainder t) y.val
  unfold remainder
  rw [LabelFlow.variation_sub ((U.spatial t y).sub hs) hf, LabelFlow.variation_sub (U.spatial t y) hs]

theorem rotated_spatial (R : Rotation n) (t : ℝ) (x : Directions n) :
    ContDiffAt ℝ 2 (U.remainder t ∘ R) x.val :=
  (U.remainder_spatial t (rotatePoint R x)).comp x.val (matrixOf R).contDiff.contDiffAt

theorem rotated_value (D : Problem α j p φ s T c) (R : Rotation n)
    (b : Round n α T) (hb : ∀ q, (1+b q) * φ q.val.space.val = φ (R q.val.space.val))
    (Y : States n α T) (hy : rotate R Y ∈ closedBall D.Z D.R)
    (x : Directions n) (t : Icc (0:ℝ) T) {g : Ambient n → ℝ}
    (hg : Y (slabMk (rotatePoint R x) t) = state g (R x.val)) :
    (1+b (slabMk x t)) * D.P (rotate R Y) (slabMk x t) =
      rhs (j+1) p φ (state g (R x.val)) := by
  rw [D.model.value _ _ (D.inside hy _),rotate_slabMk,hg,conjugate_state,
    rhs_state,LabelFlow.density_rotate]
  have h := hb (slabMk x t)
  rw [space_slabMk] at h
  have he := rhs_state (j+1) p φ g (rotatePoint R x)
  change _ = rhs (j+1) p φ (state g (rotatePoint R x).val)
  rw [he]
  simp only [rotatePoint,Function.comp_apply,speed]
  rw [← h]
  ring


theorem rotated_response (R : Rotation n) (hy : rotate R U.Y ∈ closedBall D.Z D.R)
    (hz : rotate R D.Z ∈ closedBall D.Z D.R) (b : Round n α T)
    (hb : ∀ q, (1+b q) * φ q.val.space.val = φ (R q.val.space.val)) :
    let V := rotate R U.Y - rotate R D.Z - rotate R D.b
    let B := D.P (rotate R U.Y) - D.P (rotate R D.Z)
    D.W (B - fderiv ℝ D.P D.Z V + b * B) = V := by
  intro V B
  let g := B - fderiv ℝ D.P D.Z V + b * B
  let w := fun r : ℝ => U.remainder r ∘ R
  have he (x : Directions n) (t : Icc (0:ℝ) T) :
      V (slabMk x t) = variation (w t) x.val := U.remainder_rotate R x t
  have hc : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val) := by
    apply ((V.continuous.comp continuous_slabMk).snd.fst).congr
    rintro ⟨x,t⟩
    change (V (slabMk x t)).2.1 = w t x.val
    rw [he]
    rfl
  have hr (x : Directions n) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (fun r => w r x.val)
        (angular (symbol j p φ (state s x.val)) (w t) x.val +
          potential (j+1) p φ (state s x.val) * w t x.val + g (slabMk x t)) (Icc 0 T) t := by
    apply (U.remainder_rate (rotatePoint R x) t).congr_deriv
    have hu := rotated_value D R b hb _ hy x t (g := U.u t) (U.trace _ _)
    have hz' := rotated_value D R b hb _ hz x t (g := s) (by rw [D.trace.value,space_slabMk]; rfl)
    unfold g B
    rw [HolderSpace.add_apply,HolderSpace.mul_apply,HolderSpace.sub_apply,HolderSpace.sub_apply,
      D.angular_value V x t (U.rotated_spatial R t x) (he x t),U.trace]
    change rhs (j+1) p φ (state (U.u t) (R x.val)) - rhs (j+1) p φ (state s (R x.val)) = _
    rw [← hu,← hz']
    unfold w
    ring
  have hh := D.response_unique (w := w) (F := g)
    (fun _ => U.remainder_zero _) (fun t x => U.rotated_spatial R t x) hc hr
  ext1 q
  exact (by simpa only [slabMk_space_slabTime] using
    (hh q.val.space (slabTime q)).trans (he q.val.space (slabTime q)).symm)

end Evolution
end Local
end RadiiFlow
