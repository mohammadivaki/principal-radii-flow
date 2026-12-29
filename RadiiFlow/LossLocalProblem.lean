module

public import RadiiFlow.LocalModel
public import RadiiFlow.LocalSymbol
public import RadiiFlow.Linear

public import RadiiFlow.LossLocalImplicit

/-! # The short-time problem at the profile of Example 4.1

The argument for strictly convex data uses positivity of all radii only
to bound the Newton coefficients from below. At the initial profile
one radius may vanish. We retain the bounds on the coefficients. -/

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
variable {n k j : ℕ} {α : ℝ≥0} {p c T M : ℝ} {φ s : Ambient n → ℝ}

structure Base (j : ℕ) (c : ℝ) (s : Ambient n → ℝ) : Prop where
  positive : 0 < c
  smooth : Smooth s
  lower : ∀ u : Directions n, c ≤ s u.val
  principal : ∃ b : ℝ, 0 < b ∧ ∀ u : Directions n,
    ∃ (a : Fin n → Ambient n) (r : Fin n → ℝ), Frame u.val a ∧
      (fun i l => form s u.val (a i) (a l)) = diag r ∧ (∀ i, b ≤ coeff j r i)

namespace Base

theorem pos (h : Base j c s) (x : Directions n) : 0 < s x.val :=
  h.positive.trans_le (h.lower x)

theorem speed_smooth (h : Base j c s) (hφ : Smooth φ) (k : ℕ) (p : ℝ) :
    Smooth (fun x => rhs k p φ (state s x)) :=
  fun x => (rhs_smooth (z := state s x.val) (hφ x) (h.pos x) k p).comp _ (state_smooth h.smooth x)

theorem ellipticity (h : Base j c s) (hφ : Smooth φ) (hpos : ∀ u : Directions n, 0 < φ u.val)
    (hj : j+1 ≤ n) (p : ℝ) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : Directions n, ∀ ξ : Ambient n,
      l * (‖ξ‖^2 - ⟪x.val,ξ⟫^2) ≤
        (Matrix.of (symbol j p φ (state s x.val))).toQuadraticForm' ξ := by
  let _ : Nonempty (Directions n) := directions_nonempty _
  let q := fun x : Directions n => multiplier (j+1) p φ (state s x.val)
  have hc : Continuous q := Smooth.cont (f := fun x => multiplier (j+1) p φ (state s x))
    (fun x => (multiplier_smooth (z := state s x.val) (hφ x) (h.pos x) (j+1) p).comp _
      (state_smooth h.smooth x))
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hq : 0 < q u := div_pos (mul_pos (hpos u) (Real.rpow_pos_of_pos (h.pos u) _))
    (Nat.cast_pos.mpr (Nat.choose_pos hj))
  obtain ⟨b,hb,hb'⟩ := h.principal
  refine ⟨q u * b, mul_pos hq hb,?_⟩
  intro x ξ
  obtain ⟨a,r,ha,he,hr⟩ := hb' x
  rw [representation j p φ ha he]
  exact weighted_lower ha (fun i => mul_le_mul (hu (mem_univ x)) (hr i) hb.le
    (hq.le.trans (hu (mem_univ x)))) ξ


theorem coefficients (h : Base j c s) (hφ : Smooth φ) (hpos : ∀ u : Directions n, 0 < φ u.val)
    (hj : j+1 ≤ n) (p : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ l N : ℝ, 0 < l ∧ 0 < N ∧
      Symbol α l N (fun x : Directions n => symbol j p φ (state s x.val)) ∧
      ∀ T : ℝ, ∃ v : Round n α T, ‖v‖ ≤ N ∧ ∀ q,
        v q = potential (j+1) p φ (state s q.val.space.val) := by
  obtain ⟨l,hl,hlo⟩ := h.ellipticity hφ hpos hj p
  let A := fun x => symbol j p φ (state s x)
  let V := fun x => potential (j+1) p φ (state s x)
  obtain ⟨B,hB,hA⟩ := static_smooth hα hα₁ (f := A) (fun x =>
    (symbol_smooth (z := state s x.val) (hφ x) (h.pos x) j p).comp _ (state_smooth h.smooth x))
  obtain ⟨C,hC,hV⟩ := static_smooth hα hα₁ (f := V) (fun x =>
    (potential_smooth (z := state s x.val) (hφ x) (h.pos x) (j+1) p).comp _ (state_smooth h.smooth x))
  obtain ⟨F,hF,hb⟩ := hA 1
  let a := initial (show (0:ℝ) < 1 from one_pos)
  refine ⟨l,B+C,hl,add_pos hB hC,⟨hlo,?_,?_⟩,?_⟩
  · intro x i m
    have hu := (F.norm_apply_le (slabMk x a)).trans hb
    rw [hF,space_slabMk] at hu
    change ‖A x.val i m‖ ≤ _
    exact (norm_le_pi_norm _ m).trans ((norm_le_pi_norm _ i).trans
      (hu.trans (le_add_of_nonneg_right hC.le)))
  · intro x y i m
    have hu := hdist F (slabMk x a) (slabMk y a)
    rw [hF,hF,slab_dist,space_slabMk,space_slabMk,time_slabMk,time_slabMk,
      sub_self,abs_zero,Real.sqrt_zero,add_zero,dist_eq_norm (A x.val)] at hu
    change ‖(A x.val - A y.val) i m‖ ≤ _
    exact (norm_le_pi_norm _ m).trans ((norm_le_pi_norm _ i).trans
      (hu.trans (mul_le_mul_of_nonneg_right (hb.trans (le_add_of_nonneg_right hC.le))
        (by positivity))))
  · intro T
    obtain ⟨v,hv,hd⟩ := hV T
    exact ⟨v,hd.trans (le_add_of_nonneg_left hB.le),hv⟩

end Base

def baseSpeed (k : ℕ) (p : ℝ) (φ s : Ambient n → ℝ) (x : Ambient n) :=
  rhs k p φ (state s x)

/-- A time interval on which the linear and nonlinear estimates hold
with the same constants. -/
structure Setup (α : ℝ≥0) (j : ℕ) (p : ℝ) (φ s : Ambient n → ℝ) (T c : ℝ) where
  data : Base j c s
  datum : ContDiff ℝ ∞ φ
  posφ : ∀ u : Directions n, 0 < φ u.val
  dim : j+1 ≤ n
  exponent : 0 < α
  exponent_lt : α < 1
  time : 0 < T
  M : ℝ
  R : ℝ
  K : ℝ
  L : ℝ
  ε : ℝ
  Z : States n α T
  W : Response n α T
  P : Nonlinear n α T
  b : States n α T
  radius : R ≤ c/2
  trace : Trace s M Z
  solve : Local.Solves (fun x : Directions n => symbol j p φ (state s x.val))
    (fun x => potential (j+1) p φ (state s x.val)) W
  model : Model (j+1) p c M φ P
  frozen : Contraction.Frozen P Z W K L
  scales : Contraction.Scales K L R ε
  seed_bound : ‖b‖ ≤ ε
  seed_value : ∀ x : Directions n, ∀ t : Icc (0:ℝ) T, b (slabMk x t) =
    variation (fun y => (t:ℝ) * baseSpeed (j+1) p φ s y) x.val

theorem short_problem (hα : 0 < α) (hα₁ : α < 1) (hj : j+1 ≤ n) (p : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ u : Directions n, 0 < φ u.val) (h : Base j c s) :
    ∃ T : ℝ, 0 < T ∧ Nonempty (Setup α j p φ s T c) := by
  have hd : Smooth φ := fun _ => hφ.contDiffAt
  obtain ⟨M,hM,ht⟩ := static_smooth hα hα₁.le (state_smooth h.smooth)
  obtain ⟨l,N,hl,hN,hA,hV⟩ := h.coefficients hd hpos hj p hα hα₁.le
  obtain ⟨τ,K,hτ,hK,hW⟩ := Local.state_solver n hα hα₁ hl hN.le
  obtain ⟨L,hL,hP⟩ := model (j+1) p hφ h.positive hM.le
  obtain ⟨R,ε,hR,hε,hsc⟩ := Contraction.scales_exist hK hL (half_pos h.positive)
  obtain ⟨d,hD,hb⟩ := seed_small hα hα₁.le hε (h.speed_smooth hd (j+1) p)
  let T := min τ d
  have hT : 0 < T := lt_min hτ hD
  obtain ⟨Z,hz,hZ⟩ := ht T
  obtain ⟨W,hw,hsolve⟩ := hW hT (min_le_left _ _) _
    (fun x => potential (j+1) p φ (state s x.val)) hA hV
  obtain ⟨P,hp,hfr⟩ := hP α T
  obtain ⟨b,he,hb'⟩ := hb T hT (min_le_right _ _)
  exact ⟨T,hT,⟨⟨h,hφ,hpos,hj,hα,hα₁,hT,M,R,K,L,ε,Z,W,P,b,hR,⟨hz,hZ⟩,hsolve,hp,
    hfr Z hZ W hw,hsc,he,hb'⟩⟩⟩

namespace Setup
variable (D : Setup α j p φ s T c)

theorem inside {Y : States n α T} (h : Y ∈ closedBall D.Z D.R) (q) :
    Y q ∈ domain n c D.M :=
  near D.trace D.data.lower D.radius D.scales.Rle h q

theorem initial_value (q) : D.P D.Z q = baseSpeed (j+1) p φ s q.val.space.val := by
  rw [D.model.value _ _ (D.inside (mem_closedBall_self D.scales.Rpos.le) _),D.trace.value]
  rfl

theorem angular_value (Y : States n α T) (x : Directions n) (t : Icc (0:ℝ) T)
    {g : Ambient n → ℝ} (hg : ContDiffAt ℝ 2 g x.val)
    (he : Y (slabMk x t) = variation g x.val) :
    fderiv ℝ D.P D.Z Y (slabMk x t) =
      angular (symbol j p φ (state s x.val)) g x.val +
      potential (j+1) p φ (state s x.val) * g x.val := by
  rw [D.model.rate _ _ _ (D.inside (mem_closedBall_self D.scales.Rpos.le) _),
    D.trace.value,space_slabMk,he]
  obtain ⟨a,r,ha,hA,_⟩ := D.data.principal.choose_spec.2 x
  exact linearization j p D.datum.contDiffAt ha hA
    ((D.data.smooth x).of_le (by simp)) (D.data.pos x) hg

end Setup
end LossLocal
end RadiiFlow
