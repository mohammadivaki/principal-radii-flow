module

public import RadiiFlow.LocalModel
public import RadiiFlow.LocalSymbol
public import RadiiFlow.Linear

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

def firstSpeed (k : ℕ) (p : ℝ) (φ s : Ambient n → ℝ) (x : Ambient n) :=
  rhs k p φ (state s x)

/-- A time interval on which the linear and nonlinear estimates hold
with the same constants. -/
structure Problem (α : ℝ≥0) (j : ℕ) (p : ℝ) (φ s : Ambient n → ℝ) (T c : ℝ) where
  data : Initial c s
  datum : ContDiff ℝ ∞ φ
  posφ : ∀ u : Directions n, 0 < φ u.val
  dim : j+1 ≤ n
  exponent : 0 < α
  exponent_lt : α < 1
  time : 0 < T
  time_le : T ≤ 1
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
    variation (fun y => (t:ℝ) * firstSpeed (j+1) p φ s y) x.val

theorem short_problem (hα : 0 < α) (hα₁ : α < 1) (hj : j+1 ≤ n) (p : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ u : Directions n, 0 < φ u.val) (h : Initial c s) :
    ∃ T : ℝ, 0 < T ∧ Nonempty (Problem α j p φ s T c) := by
  have hd : Smooth φ := fun _ => hφ.contDiffAt
  obtain ⟨M,hM,ht⟩ := static_smooth hα hα₁.le (state_smooth h.smooth)
  obtain ⟨l,N,hl,hN,hA,hV⟩ := h.coefficients hd hpos hj p hα hα₁.le
  obtain ⟨τ,K,hτ,hK,hW⟩ := Local.state_solver n hα hα₁ hl hN.le
  obtain ⟨L,hL,hP⟩ := model (j+1) p hφ h.positive hM.le
  obtain ⟨R,ε,hR,hε,hsc⟩ := Contraction.scales_exist hK hL (half_pos h.positive)
  obtain ⟨d,hD,hb⟩ := seed_small hα hα₁.le hε (h.speed_smooth hd (j+1) p)
  let T := min τ (min d 1)
  have hT : 0 < T := lt_min hτ (lt_min hD one_pos)
  obtain ⟨Z,hz,hZ⟩ := ht T
  obtain ⟨W,hw,hsolve⟩ := hW hT (min_le_left _ _) _
    (fun x => potential (j+1) p φ (state s x.val)) hA hV
  obtain ⟨P,hp,hfr⟩ := hP α T
  obtain ⟨b,he,hb'⟩ := hb T hT ((min_le_right _ _).trans (min_le_left _ _))
  exact ⟨T,hT,⟨⟨h,hφ,hpos,hj,hα,hα₁,hT,
    (min_le_right _ _).trans (min_le_right _ _),M,R,K,L,ε,Z,W,P,b,hR,⟨hz,hZ⟩,hsolve,hp,
    hfr Z hZ W hw,hsc,he,hb'⟩⟩⟩

namespace Problem
variable (D : Problem α j p φ s T c)

theorem inside {Y : States n α T} (h : Y ∈ closedBall D.Z D.R) (q) :
    Y q ∈ domain n c D.M :=
  near D.trace D.data.lower D.radius D.scales.Rle h q

theorem initial_value (q) : D.P D.Z q = firstSpeed (j+1) p φ s q.val.space.val := by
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
  obtain ⟨a,r,ha,hA,_⟩ := D.data.principal x
  exact linearization j p D.datum.contDiffAt ha hA
    ((D.data.smooth x).of_le (by simp)) (D.data.pos x) hg

end Problem
end Local
end RadiiFlow
