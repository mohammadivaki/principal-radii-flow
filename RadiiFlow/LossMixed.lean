module

public import RadiiFlow.LossSign
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Differentiating (4.1) twice along a meridian -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss
open Real Set Filter Topology
open scoped ContDiff

abbrev Plane := ℝ × ℝ

/-- Latitude is the first coordinate and time is the second. -/
def slice (H : Plane → ℝ) (t θ : ℝ) := H (θ,t)

def dx (H : Plane → ℝ) (z : Plane) := deriv (slice H z.2) z.1

def dt (H : Plane → ℝ) (z : Plane) := deriv (fun t => H (z.1,t)) z.2

private def partialD (H : Plane → ℝ) (e z : Plane) := fderiv ℝ H z e

variable {H : Plane → ℝ}

private theorem dx_eq (hs : ContDiff ℝ ∞ H) : dx H = partialD H (1,0) := by
  funext z
  have ha := HasDerivAt.prodMk (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2)
  exact ((hs.differentiable (by simp) (z.1,z.2)).hasFDerivAt.comp_hasDerivAt (f := fun x => (x,z.2)) z.1 ha).deriv

private theorem dt_eq (hs : ContDiff ℝ ∞ H) : dt H = partialD H (0,1) := by
  funext z
  have ha := HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2)
  exact ((hs.differentiable (by simp) (z.1,z.2)).hasFDerivAt.comp_hasDerivAt z.2 ha).deriv

private theorem partialD_smooth (hs : ContDiff ℝ ∞ H) (e : Plane) :
    ContDiff ℝ ∞ (partialD H e) :=
  (hs.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

theorem dx_smooth (hs : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (dx H) := by
  rw [dx_eq hs]; exact partialD_smooth hs _

theorem dt_smooth (hs : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (dt H) := by
  rw [dt_eq hs]; exact partialD_smooth hs _

private theorem mixed (hs : ContDiff ℝ ∞ H) (v w z : Plane) :
    partialD (partialD H v) w z = fderiv ℝ (fderiv ℝ H) z w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hs.fderiv_right (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) z
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  unfold partialD
  rw [he.fderiv]
  simp

theorem derivatives_commute (hs : ContDiff ℝ ∞ H) :
    dt (dx H) = dx (dt H) := by
  rw [dt_eq (dx_smooth hs), dx_eq (dt_smooth hs), dx_eq hs, dt_eq hs]
  funext z
  rw [mixed hs, mixed hs]
  exact (hs.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) _ _

theorem meridian_time_deriv (hs : ContDiff ℝ ∞ H) (θ t : ℝ) :
    HasDerivAt (fun s => meridian (slice H s) θ) (meridian (slice (dt H) t) θ) t := by
  have deriv_t {F : Plane → ℝ} (h : ContDiff ℝ ∞ F) :
      HasDerivAt (fun s => F (θ,s)) (dt F (θ,t)) t := by
    rw [dt_eq h]
    exact (h.differentiable (by simp) (θ,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t θ).prodMk (hasDerivAt_id' t))
  have h := (deriv_t (dx_smooth (dx_smooth hs))).fun_add (deriv_t hs)
  rw [derivatives_commute (dx_smooth hs), derivatives_commute hs] at h
  exact h

theorem meridian_time_continuous (hs : ContDiff ℝ ∞ H) (θ : ℝ) :
    Continuous (fun t => meridian (slice H t) θ) :=
  continuous_iff_continuousAt.mpr fun t => (meridian_time_deriv hs θ t).continuousAt

/-- The equation is only needed at initial time, in a neighborhood of the equator. -/
def InitialEquation (n k : ℕ) (p : ℝ) (H : Plane → ℝ) : Prop :=
  ∀ᶠ θ in 𝓝 (0 : ℝ),
    HasDerivWithinAt (fun t => H (θ,t)) (speed n k p (weight (p+k-1)) (slice H 0) θ)
      (Ioi 0) 0

theorem meridian_initial_deriv {n k : ℕ} {p : ℝ} (hs : ContDiff ℝ ∞ H)
    (hi : slice H 0 = profile) (he : InitialEquation n k p H) :
    HasDerivAt (fun s => meridian (slice H s) 0)
      (meridian (speed n k p (weight (p+k-1)) profile) 0) 0 := by
  have h : slice (dt H) 0 =ᶠ[𝓝 (0:ℝ)] speed n k p (weight (p+k-1)) profile := by
    filter_upwards [he] with θ hθ
    rw [hi] at hθ
    have Ht : DifferentiableAt ℝ (fun t => H (θ,t)) 0 := by
      exact (hs.differentiable (by simp) (θ,0)).comp 0
        ((differentiableAt_const θ).prodMk differentiableAt_id)
    exact (Ht.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (hθ.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have hm := meridian_time_deriv hs 0 0
  have heq : meridian (slice (dt H) 0) 0 =
      meridian (speed n k p (weight (p+k-1)) profile) 0 :=
    congrArg₂ (· + ·) h.deriv.deriv_eq h.eq_of_nhds
  rwa [heq] at hm

theorem right_negative {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < f 0 := by
  have hh := hf.tendsto_slope_zero_right.eventually (gt_mem_nhds ha)
  filter_upwards [hh,self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < t := ht'
  simp only [zero_add, smul_eq_mul] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (inv_nonneg.mpr hp.le))

theorem negative_for_small_time {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {p : ℝ} (hp : 0 < p+k-1) (hs : ContDiff ℝ ∞ H)
    (hi : slice H 0 = profile) (he : InitialEquation n k p H) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), meridian (slice H t) 0 < 0 := by
  have h := right_negative (meridian_initial_deriv hs hi he) (meridian_speed_neg hk hkn hp)
  rwa [hi,equatorial_meridian.value] at h

end RadiiFlow.Loss
