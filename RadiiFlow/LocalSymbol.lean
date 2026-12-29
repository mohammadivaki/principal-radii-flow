module

public import RadiiFlow.LocalSpeed
public import ChristoffelMinkowski.ShortRegion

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

/-- The lower bounds are on the initial surface alone. -/
structure Initial (c : ℝ) (s : Ambient n → ℝ) : Prop where
  positive : 0 < c
  smooth : Smooth s
  lower : ∀ u : Directions n, c ≤ s u.val
  strict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → c ≤ form s u.val v.val v.val
  radii : ∀ u, ∃ r, PrincipalRadii (fun x => s x.val) u r

namespace Initial

theorem principal (h : Initial c s) (u : Directions n) :
    ∃ (a : Fin n → Ambient n) (r : Fin n → ℝ), Frame u.val a ∧
      (fun i l => form s u.val (a i) (a l)) = diag r ∧ (∀ i, c ≤ r i) := by
  obtain ⟨r,hr⟩ := h.radii u
  obtain ⟨a,ha,he⟩ := Newton.principal_form h.smooth hr
  refine ⟨a,r,ha,he,fun i => ?_⟩
  let v : Directions n := ⟨a i,by rw [mem_sphere,dist_zero_right,frame_unit ha i]⟩
  have hi : form s u.val (a i) (a i) = r i := by
    simpa [diag] using congrFun (congrFun he i) i
  exact (h.strict u v (ha.normal i)).trans_eq hi

theorem pos (h : Initial c s) (x : Directions n) : 0 < s x.val :=
  h.positive.trans_le (h.lower x)

theorem speed_smooth (h : Initial c s) (hφ : Smooth φ) (k : ℕ) (p : ℝ) :
    Smooth (fun x => rhs k p φ (state s x)) :=
  fun x => (rhs_smooth (z := state s x.val) (hφ x) (h.pos x) k p).comp _ (state_smooth h.smooth x)

theorem ellipticity (h : Initial c s) (hφ : Smooth φ) (hpos : ∀ u : Directions n, 0 < φ u.val)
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
  obtain ⟨b,hb,hb'⟩ := coefficient_floor hj h.positive
  refine ⟨q u * b, mul_pos hq hb,?_⟩
  intro x ξ
  obtain ⟨a,r,ha,he,hr⟩ := h.principal x
  rw [representation j p φ ha he]
  exact weighted_lower ha (fun i => mul_le_mul (hu (mem_univ x)) (hb' r hr i) hb.le
    (hq.le.trans (hu (mem_univ x)))) ξ


theorem coefficients (h : Initial c s) (hφ : Smooth φ) (hpos : ∀ u : Directions n, 0 < φ u.val)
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

end Initial
end Local
end RadiiFlow
