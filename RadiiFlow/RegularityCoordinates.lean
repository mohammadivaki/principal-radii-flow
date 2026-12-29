module

public import RadiiFlow.RegularitySupport

/-! # The speed in (1.4) in homogeneous coordinates -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t r b : ℝ} {φ : Ambient n → ℝ} {x : Ambient n} {I : Set ℝ}
    {B : ℝ → Body n}

/-- The coefficient in front of the Euclidean Hessian polynomial. -/
def datum (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (x : Ambient n) :=
  ‖x‖ * φ (unit x) / (‖x‖ ^ (2 - p) * ‖x‖⁻¹ ^ k * (n.choose k : ℝ))

def profile (φ : Ambient n → ℝ) : Profile n := fun u => φ u.val
def cone (B : ℝ → Body n) (x : Ambient n) (t : ℝ) : ℝ := Cone.support (B t) x
def multiplier (k : ℕ) (φ : Ambient n → ℝ) (B : ℝ → Body n) (t : ℝ) : ℝ :=
  RadiiFlow.eta (profile φ) (Entropy.bodyH (B t)) (Entropy.bodyS k (B t))

def Motion (I : Set ℝ) (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (B : ℝ → Body n) : Prop :=
  NormalizedOn k p (profile φ) I (fun t => Entropy.bodyH (B t)) (fun t => Entropy.bodyS k (B t))

theorem datum_smooth (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (datum k p φ) x := by
  have hn := norm_pos_iff.mpr hx
  have ha := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hkn)
  have hc : ContDiffAt ℝ ∞ (fun w : Ambient n => ‖w‖) x := contDiffAt_norm ℝ hx
  exact (hc.mul ((hφ ⟨_,unit_mem hx⟩).comp (f := unit) x (unit_smooth hx))).div
    (((hc.rpow_const_of_ne hn.ne').mul ((hc.inv hn.ne').pow k)).mul contDiffAt_const)
    (show ‖x‖ ^ (2 - p) * ‖x‖⁻¹ ^ k * (n.choose k : ℝ) ≠ 0 by positivity)

theorem datum_pos (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, 0 < φ u.val) (hx : x ≠ 0) : 0 < datum k p φ x := by
  have hn := norm_pos_iff.mpr hx
  have ha := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hkn)
  have hb : 0 < φ (unit x) := hφ ⟨_,unit_mem hx⟩
  unfold datum
  positivity

theorem datum_bounds (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ tube n,
      datum k p φ x ∈ Icc a b ∧ ‖fderiv ℝ (datum k p φ) x‖ ≤ b := by
  let J := {x : Ambient n | ‖x‖ ∈ Icc (1/2:ℝ) 2}
  have hj : IsCompact J := by
    refine (isCompact_closedBall (0 : Ambient n) 2).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) ?_
    exact fun x hx => mem_closedBall_zero_iff.mpr hx.2
  have hi : tube n ⊆ J := fun _ h => Ioo_subset_Icc_self h
  have hn (x) (hx : x ∈ J) : x ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.1)
  have hg (x) (hx : x ∈ J) := datum_smooth hkn p hφ (hn x hx)
  have hc : ContinuousOn (datum k p φ) J := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ (datum k p φ)) J := fun x hx =>
    ((hg x hx).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨y,hy,hmin⟩ := hj.exists_isMinOn ⟨u.val,hi (tube_sphere n u.prop)⟩ hc
  obtain ⟨s,hs⟩ := hj.exists_bound_of_continuousOn hc
  obtain ⟨d,hd'⟩ := hj.exists_bound_of_continuousOn hd
  refine ⟨_,max s d,datum_pos hkn p hφ₀ (hn y hy),fun x hx =>
    ⟨⟨hmin (hi hx),?_⟩,(hd' x (hi hx)).trans (le_max_right _ _)⟩⟩
  exact (Real.le_norm_self _).trans ((hs x (hi hx)).trans (le_max_left _ _))

theorem speed_eq (hkn : k ≤ n) (hB : (B t).Strict) (hx : x ≠ 0)
    (u : Directions n) (hu : unit x = u.val) :
    F k p (datum k p φ) (cone B) x t = ‖x‖ * RadiiFlow.speed p (φ u.val)
      (Entropy.bodyH (B t) u) (Entropy.bodyS k (B t) u) := by
  have hn := norm_pos_iff.mpr hx
  have ha := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hkn)
  have hd : elemSymmMatrix k (hess (cone B) x t) = ‖x‖⁻¹ ^ k * pk k ((B t).radii u) :=
    symmetric_density hkn hB hx u hu
  rw [F,speed,theta,hd,datum,cone,Cone.support,hu,Real.mul_rpow hn.le ((B t).positive u).le]
  unfold RadiiFlow.speed Entropy.bodyH Entropy.bodyS sigma
  field_simp

theorem Motion.evolves (H : Motion I k p φ B) (hI : IsOpen I) (hkn : k ≤ n)
    (ht : t ∈ I) (hB : (B t).Strict) (hx : x ≠ 0) :
    deriv (cone B x) t = F k p (datum k p φ) (cone B) x t - multiplier k φ B t * cone B x t := by
  let u : Directions n := ⟨_,unit_mem hx⟩
  have hd := (((H t ht).2 u).2.hasDerivAt (hI.mem_nhds ht)).const_mul ‖x‖
  have he : cone B x = fun s => ‖x‖ * Entropy.bodyH (B s) u := rfl
  rw [he,hd.deriv,speed_eq hkn hB hx u rfl]
  unfold multiplier profile
  ring

end RadiiFlow.Regularity
