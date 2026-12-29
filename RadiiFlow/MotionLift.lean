module

public import RadiiFlow.MotionUnique

/-! # From the expanding support to (1.1)

We evaluate the inverse Gauss map along the moving normals. The
tangential velocities cancel. On the resulting hypersurface the
normalized curvature quotient is the elementary symmetric function
of the principal radii in (1.3). -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.LabelFlow ChristoffelMinkowski.Continuation
open ChristoffelMinkowski.Spherical.Space

namespace RadiiFlow.Motion

variable {n k : ℕ} {p t T : ℝ} {D : Set ℝ} {s : ℝ → Ambient n → ℝ}
  {φ : Profile n} {H S : ℝ → Profile n} {X : ℝ → Surface n}
  {ν : ℝ → Sphere n → Sphere n} {Z : Surface n} {w : Sphere n → Sphere n}

private theorem position (hg : Geometry D s) (P : Transport D s ν) :
    ∃ X : ℝ → Surface n, ∀ t ∈ D, ∀ y, X t y = G s t (ν t y).val := by
  classical
  let F (t : ℝ) (y : Sphere n) := G s t (ν t y).val
  have hc (t) (ht : t ∈ D) : Continuous (F t) := by
    obtain ⟨f,hf⟩ := P.labels t ht
    obtain ⟨B,h₀,_⟩ := hg.model ht
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have he : F t = fun u : Sphere n => B.gauss (f u.val) := by
      funext u
      unfold F; rw [hf.value,gauss_eq h₀]
    rw [he]
    have hb : ContinuousAt B.gauss (f y.val) := by
      rw [hf.value]
      exact (B.gauss_smooth _).continuousAt
    exact hb.comp (f:=fun u : Sphere n => f u.val)
      ((hf.smooth y).continuousAt.comp (f:=Subtype.val) continuous_subtypeVal.continuousAt)
  refine ⟨fun t => if ht : t ∈ D then ⟨F t,hc t ht⟩ else 0,fun t ht y => ?_⟩
  simp only [dite_eq_left ht]
  rfl

private theorem shape (hg : Geometry D s) (P : Transport D s ν)
    (hx : ∀ t ∈ D, ∀ y, X t y = G s t (ν t y).val) (ht : t ∈ D) :
    InitialHypersurface (X t) ∧ Embedding.Outward (X t) (ν t) ∧
      ∀ u : Sphere n, support X t u = s t u.val := by
  obtain ⟨f,hf⟩ := P.labels t ht
  obtain ⟨B,h₀,hB⟩ := hg.model ht
  have he (y) : X t y = (0 : Ambient n) + B.embedding (ν t y) := by
    rw [hx t ht,gauss_eq h₀,zero_add]
    rfl
  obtain ⟨ho,hi⟩ := translated_geometry hB hf.bijective he
  have hu (u : Sphere n) : support X t u = s t u.val := by
    rw [support,(translated_support hB hf.bijective he).2,h₀,inner_zero_left,add_zero]
  have hm := hf.immersion hB he
  refine ⟨StrictInitial.initialHypersurface ⟨hi,hm,fun y => ⟨_,ho.supporting y⟩,?_⟩,ho,hu⟩
  intro u
  change ∃ r, PrincipalRadii (support X t) u r
  rw [funext hu]
  exact hg.radii _ ht u

private theorem normal_velocity (hD : Window D) (hkn : k ≤ n)
    (hf : ExpandsOn k p φ D H S) (hg : Geometry D s)
    (he : ∀ t ∈ D, ∀ u : Sphere n, s t u.val = H t u)
    (P : Transport D s ν) (hx : ∀ t ∈ D, ∀ y, X t y = G s t (ν t y).val)
    (ht : t ∈ D) (y : Sphere n) :
    ∃ κ : Fin n → ℝ, (∀ i, 0 < κ i) ∧ PrincipalRadii (H t) (ν t y) (fun i => (κ i)⁻¹) ∧
    HasDerivWithinAt (fun r => X r y)
      ((φ (ν t y) * ⟪X t y,(ν t y).val⟫ ^ (2-p) * (sigma (n-k) κ / sigma n κ))
        • (ν t y).val) D t := by
  obtain ⟨r,hr,hr'⟩ := (hf _ ht).1 (ν t y)
  let κ := fun i => (r i)⁻¹
  have hκ (i) : 0 < κ i := inv_pos.mpr (hr.1 i)
  have he' : (fun i => (κ i)⁻¹) = r := by ext i; simp [κ]
  refine ⟨κ,hκ,by rw [he']; exact hr,?_⟩
  have hd := hg.along ht (ν:=fun r => ν r y) (P.equation t ht y)
  have hu := hD.unique ht
  have hs := has_dt ((hg.smooth t ht (ν t y)).differentiableAt (by simp))
  have hs' := (((hf t ht).2 (ν t y)).2).congr (f₁:=fun q => s q (ν t y).val)
    (fun q hq => he q hq _) (he _ ht _)
  have hc : dt s t (ν t y).val = speed p (φ (ν t y)) (H t (ν t y)) (S t (ν t y)) :=
    (hs.hasDerivWithinAt.derivWithin hu).symm.trans (hs'.derivWithin hu)
  rw [hg.cancel ht,hc] at hd
  rw [hx _ ht,gauss_inner,he t ht,curvature_ratio hkn hκ,he',hr']
  exact hd.congr (fun q hq => hx q hq y) (hx _ ht _)

theorem lift_with_labels (hD : Window D) (hkn : k ≤ n) (hf : ExpandsOn k p φ D H S)
    (hg : Geometry D s) (he : ∀ t ∈ D, ∀ u : Sphere n, s t u.val = H t u)
    {f : Ambient n → Ambient n} (hw : Labels f w) :
    ∃ X ν, ν 0 = w ∧ Solves k p φ D X ν ∧ EqOn (support X) H D ∧
      ∀ t ∈ D, ∀ y, X t y = G s t (ν t y).val := by
  obtain ⟨ν,h₀,P⟩ := hg.transport hD hw
  obtain ⟨X,hx⟩ := position hg P
  have hb (t) (ht : t ∈ D) := shape hg P hx ht
  have hh : EqOn (support X) H D := fun t ht => funext fun u =>
    ((hb t ht).2.2 u).trans (he _ ht u)
  refine ⟨X,ν,h₀,⟨fun _ ht => (hb _ ht).1,fun _ ht => (hb _ ht).2.1,?_,?_,P.smooth,?_⟩,hh,hx⟩
  · intro t ht u
    rw [hh ht]
    exact ((hf _ ht).2 u).1
  · intro T hT
    obtain ⟨Y,hY⟩ := P.smooth_position hg hD T hT
    exact ⟨Y,fun t ht y => ⟨(hY _ ht y).1.trans (hx _ (hD.slab hT ht) _).symm,(hY _ ht y).2⟩⟩
  · intro t ht y
    rw [hh ht]
    exact normal_velocity hD hkn hf hg he P hx ht y

end RadiiFlow.Motion
