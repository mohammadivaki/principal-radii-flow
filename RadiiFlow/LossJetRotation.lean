module

public import RadiiFlow.LossLocalEvolution
public import ChristoffelMinkowski.ShortSmoothOrbit
public import RadiiFlow.SmoothParameter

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

namespace Setup

private theorem time_coordinate (n : ℕ) (hα : 0 < α) (hα₁ : α ≤ 1) (hT : 0 < T) :
    ∃ V : Round n α T, ∀ q, V q = q.val.time := by
  let f := fun q : Cyl (Directions n) T => q.val.time
  have hp (q) : f q ∈ Icc (0:ℝ) T := by simpa only [f,coe_slabTime] using (slabTime q).property
  have hb (q) : ‖f q‖ ≤ T := by rw [Real.norm_eq_abs,abs_of_nonneg (hp q).1]; exact (hp q).2
  have hh (q r) : dist (f q) (f r) ≤ (1+T) * dist q r ^ (α:ℝ) := by
    rw [Real.dist_eq]
    have hu : |f q - f r| ≤ T := abs_le.mpr
      ⟨by linarith [(hp q).1,(hp r).2],by linarith [(hp q).2,(hp r).1]⟩
    have hl : Real.sqrt |f q - f r| ≤ dist q r := by
      rw [slab_dist]
      exact le_add_of_nonneg_left dist_nonneg
    rcases le_total 1 (dist q r) with h | h
    · exact hu.trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h α.coe_nonneg)))
    have hd : dist q r ≤ dist q r ^ (α:ℝ) := by
      rcases dist_nonneg (x:=q) (y:=r) |>.eq_or_lt with h' | h'
      · exact h'.symm.trans_le (Real.rpow_nonneg h'.le _)
      simpa using Real.rpow_le_rpow_of_exponent_ge h' h (show (α:ℝ) ≤ 1 by exact_mod_cast hα₁)
    exact (Real.mul_self_sqrt (abs_nonneg _)).symm.trans_le
      (mul_le_mul ((hl.trans h).trans (le_add_of_nonneg_right hT.le)) (hl.trans hd)
        (Real.sqrt_nonneg _) (by positivity))
  obtain ⟨V,hV,_⟩ := holder_of_bounds hα f hT.le (by positivity) hb hh
  exact ⟨V,hV⟩

theorem orbit (D : Setup α j p φ s T c) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) D.Z) x :=
  static_orbit D.exponent D.exponent_lt.le (state_smooth D.data.smooth) D.trace.value h

theorem seed_orbit (D : Setup α j p φ s T c) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) D.b) x := by
  have ha := D.exponent
  have hb := D.exponent_lt.le
  let f := baseSpeed (j+1) p φ s
  have hf : Smooth f := D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p
  have hg := variation_smooth hf
  obtain ⟨_,_,hF⟩ := static_smooth ha hb hg
  obtain ⟨F,hF',_⟩ := hF T
  obtain ⟨V,hV⟩ := time_coordinate n ha hb D.time
  have hseed (q) : D.b q = q.val.time • variation f q.val.space.val := by
    have H := D.seed_value q.val.space (slabTime q)
    rw [slabMk_space_slabTime,coe_slabTime,variation_smul ((hf _).of_le (by simp))] at H
    exact H
  have he (y) : rotate (Q y) D.b = product V (rotate (Q y) F) := by
    ext1 q
    rw [product_apply,hV,rotate_apply,rotate_apply,hseed,hF',map_smul]
    simp only [rotateSlab,time_slabMk,coe_slabTime]
  simp_rw [he]
  exact (product V).contDiff.contDiffAt.comp x (static_orbit ha hb hg hF' h)


variable (D : Setup α j p φ s T c)

def adjusted (δ : ℝ) : States n α T := D.b + δ • D.seed_direction.choose

theorem adjusted_value (x : Directions n) (t : Icc (0:ℝ) T) (δ : ℝ) :
    D.adjusted δ (slabMk x t) =
      variation (fun y => (t:ℝ) * baseSpeed (j+1) p φ s y + δ) x.val :=
  D.seed_direction.choose_spec x t δ

theorem adjusted_orbit (h : SmoothRotations Q x) (δ : ℝ) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) (D.adjusted δ)) x := by
  have hc : Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have he (q) : D.seed_direction.choose q =
      variation (fun _ => (1:ℝ)) q.val.space.val := by
    have hf : ContDiffAt ℝ 2 (fun y => q.val.time * baseSpeed (j+1) p φ s y) q.val.space.val :=
      contDiffAt_const.mul ((D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p
        q.val.space).of_le (by simp))
    have hu := D.adjusted_value q.val.space (slabTime q) 1
    rw [adjusted,one_smul,HolderSpace.add_apply,D.seed_value,coe_slabTime,
      slabMk_space_slabTime,variation_add hf (contDiffAt_const (c:=1))] at hu
    exact add_left_cancel hu
  simp only [adjusted,map_add,map_smul]
  exact (D.seed_orbit h).add ((contDiffAt_const (c:=δ)).smul
    (static_orbit D.exponent D.exponent_lt.le (variation_smooth hc) he h))

/-- The change of the prescribed factor under rotations. -/
theorem ratio (D : Setup α j p φ s T c) (h : SmoothRotations Q x) :
    ∃ b : Ambient n → Round n α T, ContDiffAt ℝ ∞ b x ∧ b x = 0 ∧
      ∀ y q, (1 + b y q) * φ q.val.space.val = φ (Q y q.val.space.val) := by
  have ha := D.exponent
  have hb := D.exponent_lt.le
  obtain ⟨_,_,hi⟩ := static_smooth ha hb (f := id (α := Ambient n)) (fun _ => contDiffAt_id)
  obtain ⟨X,hX,_⟩ := hi T
  obtain ⟨G,hG,hg,h'⟩ := extend_field (a := φ) (fun _ => D.datum.contDiffAt)
  obtain ⟨_,_,hp⟩ := post_exists hG hg zero_le_one
  obtain ⟨P,hP⟩ := hp α (Cyl (Directions n) T) inferInstance
  let L := composeField (n := n) (α := α) (T := T) (E := Ambient n) (F := Ambient n)
  let A := fun y => P (L (matrixOf (Q y)) X)
  have hc : ContDiffAt ℝ ∞ A x := hP.smooth.contDiffAt.comp x
    ((L.contDiff.contDiffAt.comp x h.direct).clm_apply (contDiffAt_const (c := X)))
  have he (y q) : A y q = φ (Q y q.val.space.val) := by
    unfold A L
    rw [hP.value,composeField_apply,hX]
    exact h' (rotatePoint (Q y) q.val.space)
  obtain ⟨_,_,hinv⟩ := static_smooth ha hb (f := fun z => (φ z)⁻¹)
    (fun u => D.datum.contDiffAt.inv (D.posφ u).ne')
  obtain ⟨I,hI,_⟩ := hinv T
  refine ⟨fun y => (A y - A x)*I,(hc.sub contDiffAt_const).mul contDiffAt_const,
    by simp,?_⟩
  intro y q
  rw [HolderSpace.mul_apply,HolderSpace.sub_apply,he,he,hI,h.fixed]
  change (1+(φ (Q y q.val.space.val) - φ q.val.space.val) * (φ q.val.space.val)⁻¹) * _ = _
  have hn := (D.posφ q.val.space).ne'
  field_simp
  ring

end Setup
end LossLocal
end RadiiFlow
