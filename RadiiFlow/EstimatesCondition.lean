module

public import RadiiFlow.EstimatesVariation

/-! # The uniform constant in (2.3) -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Spherical.Newton Homotopy
variable {n : ℕ} (f : Spherical.Space n) (x : UnitTangent n)

def restriction (s : ℝ) :=
  Spherical.Space.S n f (circle x.val.1 x.val.2 x.property s)

def relativeFirst :=
  Spherical.Space.first n f x.val.1 x.val.2.val / Spherical.Space.S n f x.val.1

def relativeSecond :=
  directionalRadius f x / Spherical.Space.S n f x.val.1 - 1

@[simp] theorem restriction_zero : restriction f x 0 = Spherical.Space.S n f x.val.1 := by
  have he : circle x.val.1 x.val.2 x.property 0 = x.val.1 := Subtype.ext (by simp [circle])
  rw [restriction,he]

theorem restriction_jet (hf : ∀ u, 0 < Spherical.Space.S n f u) :
    CircleJet (restriction f x) 0 (relativeFirst f x) (relativeSecond f x) := by
  have h := WeakLimit.hasRadius_ambient _ _ x.property (Spherical.Space.smooth f _)
  simp only [extend_dir] at h
  obtain ⟨d,hd,hd'⟩ := h
  have he : deriv (restriction f x) =ᶠ[𝓝 (0:ℝ)] d :=
    hd.mono fun _ hx => hx.deriv
  refine ⟨hd.mono (fun _ hs => hs.differentiableAt),?_,?_⟩
  · have hc : HasDerivAt (fun s => (circle x.val.1 x.val.2 x.property s).val) x.val.2.val 0 := by
      simpa [circle] using!
        (((Real.hasDerivAt_cos 0).smul_const x.val.1.val).add
          ((Real.hasDerivAt_sin 0).smul_const x.val.2.val))
    rw [restriction_zero,relativeFirst,mul_div_cancel₀ _ (hf _).ne',Spherical.Space.first_apply]
    have hu := ((Spherical.Space.smooth f x.val.1).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp [circle])
    exact hu.congr_of_eventuallyEq (Eventually.of_forall fun s => (extend_dir _ _).symm)
  · rw [restriction_zero,relativeSecond,mul_sub,mul_div_cancel₀ _ (hf _).ne',mul_one]
    exact hd'.congr_of_eventuallyEq he

/-- Condition (2.3) in each unit tangent direction, with q = p+k−1. -/
def PositiveRoot (q : ℝ) (φ : Profile n) : Prop :=
  ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
    0 < deriv (deriv (fun s => φ (circle u v ho s) ^ (1/q))) 0 + φ u ^ (1/q)

def rootCoefficient (q : ℝ) (f : Spherical.Space n) (x : UnitTangent n) :=
  q * (1 + deriv (deriv (fun s => restriction f x s ^ (1/q))) 0 /
    restriction f x 0 ^ (1/q))

theorem condition_2_3 {q : ℝ} (hq : 0 < q)
    (hf : ∀ u, 0 < Spherical.Space.S n f u) (hp : PositiveRoot q (Spherical.Space.S n f)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ rootCoefficient q f x := by
  have hu : Continuous (fun x : UnitTangent n => x.val.1) :=
    continuous_fst.comp continuous_subtypeVal
  have hv : Continuous (fun x : UnitTangent n => x.val.2.val) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)
  have hc := (Spherical.Space.S n f).continuous.comp hu
  have h₁ : Continuous (relativeFirst f) :=
    (((Spherical.Space.first n f).continuous.comp hu).clm_apply hv).div hc
      (fun x => (hf _).ne')
  have h₂ : Continuous (relativeSecond f) :=
    ((directionalRadius_continuous.comp (continuous_const.prodMk continuous_id)).div hc
      (fun x => (hf _).ne')).sub continuous_const
  have he : Continuous (rootCoefficient q f) := by
    have hu' (x : UnitTangent n) : 0 < restriction f x 0 := by rw [restriction_zero]; exact hf _
    have hid : rootCoefficient q f = fun x =>
        q + relativeSecond f x - (q-1)/q * relativeFirst f x ^ 2 :=
      funext fun x => power_hessian hq (restriction_jet f x hf) (hu' x)
    rw [hid]
    exact (continuous_const.add h₂).sub (continuous_const.mul (h₁.pow 2))
  rcases isEmpty_or_nonempty (UnitTangent n) with h | h
  · exact ⟨1,one_pos,fun x => (h.false x).elim⟩
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty he.continuousOn
  refine ⟨_,?_,fun x => hy (mem_univ x)⟩
  unfold rootCoefficient
  rw [restriction_zero]
  apply mul_pos hq
  rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ (Real.rpow_pos_of_pos (hf _) _),one_mul]
  exact neg_lt_iff_pos_add.mpr (by rw [add_comm]; exact hp _ _ y.property)

end RadiiFlow.Estimates
