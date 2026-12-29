module

public import RadiiFlow.LossJetRotation
public import RadiiFlow.LossJetResponse

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace LossLocal
open RadiiFlow.Local
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal
variable {n k j : ℕ} {α : ℝ≥0} {p c T M δ : ℝ} {φ s : Ambient n → ℝ}
variable {D : Setup α j p φ s T c} {x : Ambient n} {Q : Ambient n → Rotation n}

namespace Path

variable (U : Path D δ)

def remainder (U : Path D δ) (t : ℝ) (x : Ambient n) :=
  U.u t x - s x - (t * baseSpeed (j+1) p φ s x + δ)

theorem remainder_zero (x : Ambient n) : U.remainder 0 x = 0 := by
  simp [remainder,U.initial]

theorem remainder_spatial (t : ℝ) (x : Directions n) :
    ContDiffAt ℝ 2 (U.remainder t) x.val :=
  ((U.spatial t x).sub ((D.data.smooth x).of_le (by simp))).sub
    ((contDiffAt_const.mul ((D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p x).of_le
      (by simp))).add contDiffAt_const)

theorem remainder_rate (x : Directions n) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => U.remainder r x.val)
      (rhs (j+1) p φ (U.Y (slabMk x t)) - baseSpeed (j+1) p φ s x.val) (Icc 0 T) t := by
  have ha := (hasDerivAt_id' (t:ℝ)).mul_const (baseSpeed (j+1) p φ s x.val)
  rw [one_mul] at ha
  exact ((U.rate x t).sub_const (s x.val)).sub (ha.add_const δ).hasDerivWithinAt

theorem remainder_rotate (R : Rotation n) (x : Directions n) (t : Icc (0:ℝ) T) :
    (rotate R U.Y - rotate R D.Z - rotate R (D.adjusted δ)) (slabMk x t) =
      variation (U.remainder t ∘ R) x.val := by
  rw [← map_sub,← map_sub,rotate_slabMk,← conjugate_variation]
  congr 1
  let y := rotatePoint R x
  have hs : ContDiffAt ℝ 2 s y.val := (D.data.smooth y).of_le (by simp)
  have hf : ContDiffAt ℝ 2 (fun w => t.val * baseSpeed (j+1) p φ s w + δ) y.val :=
    (contDiffAt_const.mul
      ((D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p y).of_le (by simp))).add contDiffAt_const
  rw [HolderSpace.sub_apply,HolderSpace.sub_apply,U.trace,D.trace.value,space_slabMk,
    D.adjusted_value,state_eq,state_eq,add_sub_add_left_eq_sub]
  change _ = variation (U.remainder t) y.val
  unfold remainder
  rw [LabelFlow.variation_sub ((U.spatial t y).sub hs) hf, LabelFlow.variation_sub (U.spatial t y) hs]

theorem rotated_spatial (R : Rotation n) (t : ℝ) (x : Directions n) :
    ContDiffAt ℝ 2 (U.remainder t ∘ R) x.val :=
  (U.remainder_spatial t (rotatePoint R x)).comp x.val (matrixOf R).contDiff.contDiffAt

theorem rotated_value (D : Setup α j p φ s T c) (R : Rotation n)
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
    let V := rotate R U.Y - rotate R D.Z - rotate R (D.adjusted δ)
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

/-- The extra contribution of the perturbation to the update is linear in δ. -/
theorem perturbed_bound :
    ‖U.Y - D.Z‖ ≤ D.R/4 + ‖Contraction.response D.W (fderiv ℝ D.P D.Z)
      (δ • D.seed_direction.choose)‖ := by
  have hb : Contraction.Small D.Z D.R D.ε (fun _ => D.b) := by
    refine ⟨fun _ _ => D.seed_bound,fun _ _ _ _ => ?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans D.seed_bound) (norm_nonneg _)
  have he := U.rotated_response 1 (by rw [rotate_one]; exact U.near)
    (by rw [rotate_one]; exact mem_closedBall_self D.scales.Rpos.le)
    0 (fun q => by rw [HolderSpace.zero_apply,add_zero,one_mul]; rfl)
  simp only [rotate_one,add_zero,zero_mul] at he
  let L := Contraction.response D.W (fderiv ℝ D.P D.Z)
  have hfix : Contraction.update D.P D.Z D.W (fun _ => D.adjusted δ) U.Y = U.Y := by
    rw [Contraction.update_eq,he]
    abel
  have hu : U.Y - D.Z = (Contraction.update D.P D.Z D.W (fun _ => D.b) U.Y - D.Z) +
      L (δ • D.seed_direction.choose) := by
    conv => lhs; lhs; rw [← hfix]
    simp only [Contraction.update,Setup.adjusted,map_add,L]
    abel
  rw [hu]
  exact (norm_add_le _ _).trans (add_le_add_left (D.frozen.bound D.scales hb U.near) _)

/-- The rotated equation is valid on a common neighborhood of the
unperturbed initial support. -/
theorem small_perturbations (D : Setup α j p φ s T c) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ ∈ Ioo (0:ℝ) d, ∀ U : Path D δ, ‖U.Y - D.Z‖ ≤ D.R/2 := by
  let L := Contraction.response D.W (fderiv ℝ D.P D.Z)
  let Y := L D.seed_direction.choose
  have hp : 0 < ‖Y‖ + 1 := by positivity
  refine ⟨(D.R/4)/(‖Y‖+1),div_pos (by linarith [D.scales.Rpos]) hp,?_⟩
  intro δ hδ U
  have hh := (lt_div_iff₀ hp).mp hδ.2
  refine U.perturbed_bound.trans ?_
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hδ.1]
  change D.R/4 + δ * ‖Y‖ ≤ D.R/2
  linarith [hδ.1]

end Path
end LossLocal
end RadiiFlow
