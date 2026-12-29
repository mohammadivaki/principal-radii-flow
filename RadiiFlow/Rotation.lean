module

public import RadiiFlow.LocalExistence
public import ChristoffelMinkowski.ShortSmoothOrbit
public import RadiiFlow.SmoothParameter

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

namespace Problem

theorem orbit (D : Problem α j p φ s T c) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) D.Z) x :=
  static_orbit D.exponent D.exponent_lt.le (state_smooth D.data.smooth) D.trace.value h

theorem seed_orbit (D : Problem α j p φ s T c) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) D.b) x := by
  have ha := D.exponent
  have hb := D.exponent_lt.le
  let f := firstSpeed (j+1) p φ s
  have hf : Smooth f := D.data.speed_smooth (fun _ => D.datum.contDiffAt) (j+1) p
  have hg := variation_smooth hf
  obtain ⟨_,_,hF⟩ := static_smooth ha hb hg
  obtain ⟨F,hF',_⟩ := hF T
  obtain ⟨V,hV,_⟩ := time_field n ha hb D.time D.time_le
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


/-- The change of the prescribed factor under rotations. -/
theorem ratio (D : Problem α j p φ s T c) (h : SmoothRotations Q x) :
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

end Problem
end Local
end RadiiFlow
