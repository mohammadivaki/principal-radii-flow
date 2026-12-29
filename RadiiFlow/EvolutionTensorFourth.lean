module

public import RadiiFlow.EvolutionTensorFrame

/-! # Commutation of fourth derivatives and the radial correction -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}

section Symmetry
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

theorem third_swap (h : ContDiffAt ℝ 3 f x) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a c b := by
  have he : (fun y => fderiv ℝ (fderiv ℝ f) y b c) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ f) y c b := by
    filter_upwards [h.eventually (by simp)] with y hy
    exact hy.isSymmSndFDerivAt (by norm_num) _ _
  have hd := ((h.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hi (v w : E) := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)).fderiv
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [hi, hi] at hh
  simpa using DFunLike.congr_fun hh a

private theorem fourth_swap (h : ContDiffAt ℝ ∞ f x) (a b c d : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a b c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a b d c := by
  have he : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y b c d) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y b d c := by
    filter_upwards [(h.of_le (show 3 ≤ (∞ : WithTop ℕ∞) by simp)).eventually
      (by simp)] with y hy
    exact third_swap hy _ _ _
  have hd := (((h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)
  have hi (v w : E) := (((hd.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)).fderiv
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [hi, hi] at hh
  simpa using DFunLike.congr_fun hh a

theorem fourth_pairs (h : ContDiffAt ℝ ∞ f x) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a b c c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x c c a b := by
  have hd := h.fderiv_right (m := 3) (by simp)
  have he := hd.fderiv_right (m := 2) (by norm_num)
  rw [third_swap hd a b c, he.isSymmSndFDerivAt (by simp) a c,
    fourth_swap h c a b c, third_swap hd c a c]

end Symmetry

section Calculus
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} (v w : E) (b : F)

theorem d_clm {f : E → F →L[ℝ] G} (hf : DifferentiableAt ℝ f x) :
    d (fun y => f y b) x v = d f x v b := by
  rw [d,(hf.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).fderiv]
  simp [d]

theorem dd_clm {f : E → F →L[ℝ] G} (hf : ContDiffAt ℝ ∞ f x) :
    dd (fun y => f y b) x v w = dd f x v w b := by
  have he : (fun y => d (fun z => f z b) y w) =ᶠ[𝓝 x] fun y => d f y w b :=
    (nearby hf).mono fun _ hy => d_clm w b hy
  rw [dd_eq v w (hf.clm_apply contDiffAt_const),d,he.fderiv_eq,dd_eq v w hf]
  exact d_clm v b ((d_smooth w hf).differentiableAt (by simp))

theorem d_proj {f : E → F} (hf : DifferentiableAt ℝ f x) (g : F →L[ℝ] G) :
    d (fun y => g (f y)) x v = g (d f x v) := by
  change d (g ∘ f) x v = _
  rw [d,(g.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

theorem dd_proj {f : E → F} (hf : ContDiffAt ℝ ∞ f x) (g : F →L[ℝ] G) :
    dd (fun y => g (f y)) x v w = g (dd f x v w) := by
  change dd (g ∘ f) x v w = _
  rw [dd_comp v w hf g.contDiff.contDiffAt]
  have hg : fderiv ℝ g = fun _ => g := funext (fun _ => g.fderiv)
  simp [dd,d,hg]

def entry (a b : Fin n) : Newton.Mat n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj b : (Fin n → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj a)

theorem d_entry {f : E → Newton.Mat n} (hf : DifferentiableAt ℝ f x) (a b : Fin n) :
    d (fun y => f y a b) x v = d f x v a b := d_proj v hf (entry a b)

theorem dd_entry {f : E → Newton.Mat n} (hf : ContDiffAt ℝ ∞ f x) (a b : Fin n) :
    dd (fun y => f y a b) x v w = dd f x v w a b := dd_proj v w hf (entry a b)

end Calculus

variable {x : Ambient n} {g : Ambient n → ℝ} (v w i j : Ambient n)

theorem H_smooth (h : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (H g v w) x :=
  (((h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).clm_apply
    contDiffAt_const).clm_apply contDiffAt_const

theorem d_H (h : ContDiffAt ℝ ∞ g x) :
    d (H g v w) x i = fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x i v w := by
  have h₂ := (h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  have he : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ g) y v) x :=
    h₂.clm_apply contDiffAt_const
  unfold H dd
  rw [d_clm i w (he.differentiableAt (by simp)),
    d_clm i v (h₂.differentiableAt (by simp))]
  rfl

theorem dd_H (h : ContDiffAt ℝ ∞ g x) :
    dd (H g v w) x i j = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) x i j v w := by
  have h₂ := (h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  have he : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ g) y v) x :=
    h₂.clm_apply contDiffAt_const
  unfold H dd
  exact (dd_clm i j w he).trans (congrArg (fun h => h w) (dd_clm i j v h₂))

variable (B u) (a b : Fin n)

theorem norm_c : ContDiffAt ℝ ∞ (fun x : Ambient n => ‖x‖) u.val :=
  contDiffAt_norm ℝ (unit_ne u)

theorem d_norm : d (fun x : Ambient n => ‖x‖) u.val (direction B u a) = 0 := by
  have h := (norm_c u).differentiableAt (by simp)
  have he := d_mul (direction B u a) h h
  simp only [← sq,d,fderiv_norm_sq_apply] at he
  simp [perpendicular] at he
  unfold d
  linarith

theorem dd_norm : dd (fun x : Ambient n => ‖x‖) u.val (direction B u a) (direction B u b) =
    if a = b then 1 else 0 := by
  have he := dd_mul (direction B u a) (direction B u b) (norm_c u) (norm_c u)
  simp only [← sq,d_norm,dd,fderiv_norm_sq] at he
  have hg : fderiv ℝ (fun x : Ambient n => ‖x‖ ^ 2) =
      ⇑(2 • innerSL ℝ (E:=Ambient n)) := fderiv_norm_sq
  rw [← fderiv_norm_sq,hg,ContinuousLinearMap.fderiv] at he
  simp at he
  rw [show (innerSL ℝ (direction B u a)) (direction B u b) = _ from GuanMa.Parallel.dot B u a b] at he
  unfold dd
  linarith

theorem denom_c : ContDiffAt ℝ ∞ (fun x => (‖x‖ + ⟪u.val,x⟫)⁻¹) u.val :=
  ((norm_c u).add (innerSL ℝ u.val).contDiff.contDiffAt).inv (regular_pos u).ne'

theorem q_c : ContDiffAt ℝ ∞ (q B u a) u.val :=
  (innerSL ℝ (direction B u a)).contDiff.contDiffAt.mul (denom_c u)

theorem d_q : d (q B u a) u.val (direction B u b) = (if a = b then 1 else 0 : ℝ) / 2 := by
  have hc := (innerSL ℝ (direction B u a)).differentiableAt (x:=u.val)
  refine (d_mul (direction B u b) hc ((denom_c u).differentiableAt (by simp))).trans ?_
  rw [d,ContinuousLinearMap.fderiv]
  simp [GuanMa.Parallel.dot,GuanMa.Parallel.normal]
  split <;> norm_num

end RadiiFlow.EvolutionTensor
