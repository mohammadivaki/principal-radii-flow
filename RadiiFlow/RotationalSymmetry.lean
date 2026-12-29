module

public import RadiiFlow.ReflectionGeometry
public import RadiiFlow.LossFrame
public import RadiiFlow.MotionGeometry

/-! # The preservation of rotational symmetry on pp. 4–5

Reflection interchanges any two directions at the same latitude and
fixes the axis. Uniqueness for (1.3) shows that the two values of the
support and of its density remain equal. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy

namespace RadiiFlow.Rotational
open Loss Reflection

variable {n k : ℕ} {p t θ : ℝ} {D : Set ℝ} {a b : Sphere n}
  {φ h : Profile n} {H S : ℝ → Profile n}

def Symmetric (a : Sphere n) (h : Profile n) : Prop :=
  ∀ x y, ⟪a.val,x.val⟫ = ⟪a.val,y.val⟫ → h x = h y

theorem symmetry (a : Sphere n) (f : ℝ → ℝ) : Symmetric a (rotational a f) := by
  intro x y he
  rw [rotational,rotational,latitude,latitude,he]

/-- The restriction to a meridian extends smoothly past the poles. -/
def along (ho : ⟪b.val,a.val⟫ = 0) (h : Profile n) (θ : ℝ) := h (circle b a ho θ)

theorem along_height (ho : ⟪b.val,a.val⟫ = 0) (θ : ℝ) :
    ⟪a.val,(circle b a ho θ).val⟫ = sin θ := by
  have he := (real_inner_comm b.val a.val).trans ho
  simp [circle,inner_add_right,real_inner_smul_right,he]

theorem along_latitude (ho : ⟪b.val,a.val⟫ = 0) (hθ : |θ| ≤ π / 2) :
    latitude a (circle b a ho θ) = θ := by
  rw [latitude,along_height]
  exact arcsin_sin (abs_le.mp hθ).1 (abs_le.mp hθ).2

theorem Symmetric.eq (hh : Symmetric a h) (ho : ⟪b.val,a.val⟫ = 0) :
    h = rotational a (along ho h) := by
  funext u
  exact hh _ _ (by rw [along_height,sin_latitude])

theorem Symmetric.poles (hh : Symmetric a h) (ho : ⟪b.val,a.val⟫ = 0)
    (hs : ContDiff ℝ ∞ (along ho h)) (hθ : cos θ = 0) :
    deriv (along ho h) θ = 0 := by
  have he : (fun x => along ho h (θ + (θ - x))) = along ho h := by
    funext x
    apply hh
    rw [along_height,along_height,show θ + (θ - x) = θ - (x - θ) by ring,
      sin_sub,sin_sub,cos_sub,hθ,mul_zero,zero_mul,sub_zero,zero_add]
    have hn := sin_sq_add_cos_sq θ
    rw [hθ,zero_pow (by decide : 2 ≠ 0),add_zero] at hn
    linear_combination sin x * hn
  have hd := (hs.differentiable (by simp) θ).hasDerivAt
  have h₁ := hd.comp_of_eq θ (((hasDerivAt_id' θ).const_sub θ).const_add θ) (by ring)
  change HasDerivAt (fun x => along ho h (θ + (θ - x))) _ θ at h₁
  rw [he] at h₁
  linarith [h₁.unique hd]

private theorem axial_reflection {u v : Sphere n} (he : ⟪a.val,u.val⟫ = ⟪a.val,v.val⟫)
    (x : Sphere n) : ⟪a.val,x.val⟫ = ⟪a.val,(reflected u v x).val⟫ := by
  have hm : mirror u v a.val = a.val := by
    apply Submodule.reflection_mem_subspace_eq_self
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [real_inner_comm,inner_sub_right,he,sub_self])
  exact ((mirror u v).inner_map_map a.val x.val).symm.trans (by rw [hm]; rfl)

theorem preserved (hkn : k ≤ n) (hp : ∀ u, 0 < φ u) (cp : Continuous φ)
    (hf : ExpandsOn k p φ D H S) (ch : ContinuousOn H.uncurry (D ×ˢ univ))
    (cs : ContinuousOn S.uncurry (D ×ˢ univ)) (hφ : Symmetric a φ) (hi : Symmetric a (H 0))
    (ht : 0 ≤ t) (hD : Icc 0 t ⊆ D) :
    Symmetric a (H t) ∧ Symmetric a (S t) := by
  have h (u v : Sphere n) (he : ⟪a.val,u.val⟫ = ⟪a.val,v.val⟫) :
      H t u = H t v ∧ S t u = S t v := by
    let R := reflected u v
    let F (r : ℝ) := H r ∘ R
    let Z (r : ℝ) := S r ∘ R
    have hg : ExpandsOn k p φ (Icc 0 t) H S := by
      intro r hr
      obtain ⟨hd,h⟩ := hf r (hD hr)
      exact ⟨hd,fun x => ⟨(h x).1,(h x).2.mono hD⟩⟩
    have hg' : ExpandsOn k p φ (Icc 0 t) F Z := by
      intro r hr
      obtain ⟨hd,h⟩ := hg r hr
      refine ⟨fun x => ?_,fun x => ⟨(h (R x)).1,?_⟩⟩
      · obtain ⟨w,hw,hw'⟩ := hd (R x)
        exact ⟨w,principal_isometry (mirror u v) hw,hw'⟩
      · rw [hφ x _ (axial_reflection he x)]
        exact (h (R x)).2
    have hc : Continuous R :=
      ((mirror u v).continuous.comp continuous_subtypeVal).subtype_mk _
    have c : Continuous (fun q : ℝ × Sphere n => (q.1,R q.2)) :=
      continuous_fst.prodMk (hc.comp continuous_snd)
    have hsub : MapsTo (fun q : ℝ × Sphere n => (q.1,R q.2))
        (Icc 0 t ×ˢ univ) (D ×ˢ univ) := fun _ h => ⟨hD h.1,mem_univ _⟩
    have hh := hg.unique hkn hp cp hg' (ch.mono (prod_mono_left hD))
      (ch.comp c.continuousOn hsub) (cs.mono (prod_mono_left hD))
      (cs.comp c.continuousOn hsub) (funext fun x => hi _ _ (axial_reflection he x))
    have ht' := right_mem_Icc.mpr ht
    simpa only [F,Z,R,Function.comp_apply,reflected_at] using
      And.intro (congrFun (hh.1 ht') u) (congrFun (hh.2 ht') u)
  exact ⟨fun x y he => (h x y he).1,fun x y he => (h x y he).2⟩

theorem smooth_meridian (ho : ⟪b.val,a.val⟫ = 0) {s : Ambient n → ℝ}
    (hs : Newton.Smooth s) (he : ∀ u : Sphere n, s u.val = h u) :
    ContDiff ℝ ∞ (along ho h) := by
  have hh : along ho h = fun x => s (circle b a ho x).val := funext fun _ => (he _).symm
  rw [hh]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hs _).comp (f:=fun r => (circle b a ho r).val) x
    ((contDiffAt_id.cos.smul contDiffAt_const).add (contDiffAt_id.sin.smul contDiffAt_const))

end RadiiFlow.Rotational
