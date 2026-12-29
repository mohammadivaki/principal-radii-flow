module

public import RadiiFlow.EvolutionTensorDensity

/-! # The first equation of Lemma 2.3, including the mixed entries -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}


open Pinching
variable (B u) (k : ℕ) (p : ℝ) (f : Spherical.Space n) (i j : Fin n)

def Θ (y : Ambient n) :=
  Spatial.extSupport f (unit y) * B.s (unit y) ^ (2 - p)

theorem Θ_c : ContDiffAt ℝ ∞ (Θ B p f) u.val := by
  have he : unit u.val = u.val := by simp [Continuation.unit]
  have hu := unit_smooth (unit_ne u)
  have hc : ContDiffAt ℝ ∞ B.s (unit u.val) := he.symm ▸ B.smooth u
  have hd : ContDiffAt ℝ ∞ (Spatial.extSupport f) (unit u.val) := by
    rw [he]
    exact Spherical.Space.smooth f u
  have hp : (B.s ∘ Continuation.unit) u.val ≠ 0 := by
    rw [Function.comp_apply,he]
    exact (B.positive u).ne'
  exact (hd.comp _ hu).mul ((hc.comp _ hu).rpow_const_of_ne hp)

def terms :=
  d (Θ B p f) u.val (direction B u i) * d (σ B u k) u.val (direction B u j) +
  d (Θ B p f) u.val (direction B u j) * d (σ B u k) u.val (direction B u i) +
  σ B u k u.val * dd (Θ B p f) u.val (direction B u i) (direction B u j)

def L (A : Ambient n → Newton.Mat n) := Θ B p f u.val * lap B u k i j A

def reaction (E : ℝ) :=
  Θ B p f u.val * quadratic B u k i j +
    ((k:ℝ)+1) * Θ B p f u.val * σ B u k u.val * δ i j -
    Θ B p f u.val * linear B u k 1 * R B u i j + Θ B p f u.val * skew B u k i j +
    terms B u k p f i j - E * R B u i j

def velocity (E : ℝ) (y : Ambient n) :=
  ‖y‖ * (Θ B p f y * σ B u k y) - B.s y * E

set_option maxHeartbeats 600000 in
theorem speed_hessian (h : Hom B.s) (E : ℝ) :
    dd (velocity B u (k+1) p f E) u.val (direction B u i) (direction B u j) =
      L B u (k+1) p f i j (shape B u) + reaction B u (k+1) p f i j E := by
  have hc : ContDiffAt ℝ ∞ (fun _ : Ambient n => E) u.val := contDiffAt_const
  have hd := Θ_c B u p f
  have he := σ_c B u (k+1)
  unfold velocity
  rw [dd_sub _ _ ((norm_c u).mul (hd.mul he)) ((B.smooth u).mul hc),
    dd_mul _ _ (norm_c u) (hd.mul he),dd_mul _ _ hd he,dd_mul _ _ (B.smooth u) hc,
    d_const,d_const,dd_const,d_norm,d_norm,dd_norm,dd_σ B u k i j h,
    show ‖u.val‖ = 1 by simp,show dd B.s u.val (direction B u i) (direction B u j) =
      R B u i j from H_initial B u i j h]
  simp only [L,reaction,terms,δ,Nat.cast_succ]
  ring

variable {p} {z : ℝ → Spherical.Space n} {t : ℝ} {D : Set ℝ} {w : Spherical.Space n}

def rateAt (k : ℕ) (f : Spherical.Space n) (z : ℝ → Spherical.Space n) (t : ℝ) :=
  eta (Spherical.Space.S n f) (supp z t) (dens k z t)

theorem velocity_germ [Nonempty (Fin n)]
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn (k+1) p (Spherical.Space.S n f) D (supp z) (dens (k+1) z))
    (ht : t ∈ interior D)
    (hb : B.s = Spatial.extSupport (z t))
    (hσ : ∀ a, sigma (k+1) (B.radii a) = dens (k+1) z t a) :
    Spatial.extSupport w =ᶠ[𝓝 u.val] velocity B u (k+1) p f (rateAt (k+1) f z t) := by
  have h : Hom B.s := hb.symm ▸ homogeneous (z t)
  filter_upwards [regular_near u] with y hy
  let a : Directions n := ⟨_,unit_mem hy.1⟩
  have hd : σ B u (k+1) y = dens (k+1) z t a := by
    rw [← hσ,σ,sigma,(principal B u hy.1 h hy.2).matrixPk_eq]
  have he : Θ B p f y = Spherical.Space.S n f a * (supp z t a) ^ (2 - p) := by
    change Spatial.extSupport f a.val * B.s a.val ^ (2 - p) = _
    rw [hb,Spatial.extSupport,Spatial.extSupport,extend_dir,extend_dir]
  have hh (g : Spherical.Space n) : Spatial.extSupport g y = ‖y‖ * Spherical.Space.S n g a := by
    rw [Spatial.extSupport,Spherical.extend,dite_eq_right hy.1]
    rfl
  rw [velocity,hd,he,hb,hh,hh,Spatial.velocity_value a hz hf ht,rateAt,speed]
  unfold supp
  ring

def timeMatrix (z : ℝ → Spherical.Space n) (s : ℝ) : Newton.Mat n :=
  fun a b => dd (Spatial.extSupport (z s)) u.val (direction B u a) (direction B u b)

theorem time_initial (hb : B.s = Spatial.extSupport (z t)) :
    timeMatrix B u z t = diag (B.radii u) := by
  have h : Hom B.s := hb.symm ▸ homogeneous (z t)
  funext a b
  rw [timeMatrix,← hb]
  exact H_initial B u a b h

private theorem eval_time {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : E →L[ℝ] C(Directions n,Y)) {y : ℝ → E} {v : E}
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => L (y s) u) (L v u) t :=
  (ContinuousMap.evalCLM (M:=Y) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (L.hasFDerivAt.comp_hasDerivAt t hy)

theorem time_derivative (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => timeMatrix B u z s i j)
      (dd (Spatial.extSupport w) u.val (direction B u i) (direction B u j)) t := by
  have he := eval_time u (E:=Spherical.Space n) (Y:=Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
    (Spherical.Space.second n) hz
  have hd := (he.clm_apply (hasDerivAt_const _ (direction B u i))).clm_apply
    (hasDerivAt_const _ (direction B u j))
  simp only [map_zero,add_zero,Spherical.Space.second_apply] at hd
  exact hd

theorem radii (hz : HasDerivAt z w t)
    (hf : NormalizedOn (k+1) p (Spherical.Space.S n f) D (supp z) (dens (k+1) z))
    (ht : t ∈ interior D)
    (hb : B.s = Spatial.extSupport (z t))
    (hσ : ∀ a, sigma (k+1) (B.radii a) = dens (k+1) z t a) :
    HasDerivAt (fun s => timeMatrix B u z s i j)
      (L B u (k+1) p f i j (shape B u) +
        reaction B u (k+1) p f i j (rateAt (k+1) f z t)) t := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  have h : Hom B.s := hb.symm ▸ homogeneous (z t)
  refine (time_derivative B u i j hz).congr_deriv ?_
  rw [dd_congr _ _ (velocity_germ B u k f hz hf ht hb hσ),speed_hessian B u k p f i j h]

end RadiiFlow.EvolutionTensor
