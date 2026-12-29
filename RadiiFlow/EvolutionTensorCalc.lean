module

public import RadiiFlow.FirstProof

/-! # Mixed second derivatives for the two tensor equations in Lemma 2.3 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} (v w : E)

def d (f : E → F) (x v : E) := fderiv ℝ f x v

def dd (f : E → F) (x v w : E) := fderiv ℝ (fderiv ℝ f) x v w

theorem dd_eq {f : E → F} (h : ContDiffAt ℝ ∞ f x) :
    dd f x v w = d (fun y => d f y w) x v := by
  have he := ((h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  unfold dd d
  rw [(he.clm_apply (hasFDerivAt_const w x)).fderiv]
  simp

theorem nearby {f : E → F} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [(h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
  exact hy.differentiableAt one_ne_zero

theorem d_add {f g : E → F} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    d (fun y => f y + g y) x v = d f x v + d g x v := by
  change d (f+g) x v = _
  rw [d,(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem d_sub {f g : E → F} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    d (fun y => f y - g y) x v = d f x v - d g x v := by
  change d (f-g) x v = _
  rw [d,(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

theorem d_mul {f g : E → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    d (fun y => f y * g y) x v = d f x v * g x + f x * d g x v := by
  change d (f*g) x v = _
  rw [d,(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [d,mul_comm,add_comm]

theorem d_smooth {f : E → F} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => d f y w) x :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem dd_sub {f g : E → F} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    dd (fun y => f y - g y) x v w = dd f x v w - dd g x v w := by
  have h : (fun y => d (fun z => f z - g z) y w) =ᶠ[𝓝 x] fun y => d f y w - d g y w :=
    ((nearby hf).and (nearby hg)).mono fun _ hy => d_sub w hy.1 hy.2
  rw [dd_eq v w (hf.sub hg),dd_eq v w hf,dd_eq v w hg,d,h.fderiv_eq]
  exact d_sub v ((d_smooth w hf).differentiableAt (by simp))
    ((d_smooth w hg).differentiableAt (by simp))

theorem dd_mul {f g : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    dd (fun y => f y * g y) x v w =
      dd f x v w * g x + d f x w * d g x v + (d f x v * d g x w + f x * dd g x v w) := by
  have h : (fun y => d (fun z => f z * g z) y w) =ᶠ[𝓝 x]
      fun y => d f y w * g y + f y * d g y w :=
    ((nearby hf).and (nearby hg)).mono fun _ hy => d_mul w hy.1 hy.2
  have ha := (d_smooth w hf).differentiableAt (by simp)
  have hb := (d_smooth w hg).differentiableAt (by simp)
  have hc := hf.differentiableAt (by simp)
  have he := hg.differentiableAt (by simp)
  rw [dd_eq v w (hf.mul hg),dd_eq v w hf,dd_eq v w hg,d,h.fderiv_eq]
  exact (d_add v (ha.mul he) (hc.mul hb)).trans (congrArg₂ (· + ·) (d_mul v ha he) (d_mul v hc hb))

theorem dd_comp {f : E → F} {g : F → G} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g (f x)) :
    dd (g ∘ f) x v w = dd g (f x) (d f x v) (d f x w) + d g (f x) (dd f x v w) := by
  have h : (fun y => d (g ∘ f) y w) =ᶠ[𝓝 x] fun y => (fderiv ℝ g ∘ f) y (d f y w) := by
    filter_upwards [nearby hf,hf.continuousAt.eventually (nearby hg)] with y hy hz
    rw [d,fderiv_comp _ hz hy]
    rfl
  have ha := ((hg.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt
  have hb := (d_smooth w hf).differentiableAt (by simp)
  rw [dd_eq v w (hg.comp x hf),d,h.fderiv_eq,(ha.clm_apply hb.hasFDerivAt).fderiv,dd_eq v w hf]
  simp [d,dd,add_comm]

theorem dd_congr {f g : E → F} (h : f =ᶠ[𝓝 x] g) : dd f x v w = dd g x v w := by
  unfold dd
  rw [(h.fderiv (𝕜:=ℝ)).fderiv_eq]

end RadiiFlow.EvolutionTensor
