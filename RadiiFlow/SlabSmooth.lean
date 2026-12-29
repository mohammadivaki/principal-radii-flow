module

public import RadiiFlow.Slab

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open LabelFlow Continuation Spherical.Newton Parabolic
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
variable {n k : ℕ} {p T : ℝ} {φ : Ambient n → ℝ} {s : Ambient n → ℝ}
  {z : ℝ → Spherical.Space n}

namespace Slab
variable (F : Slab k p φ T z)
include F

theorem density_radial (t : ℝ) (ht : t ∈ Icc 0 T) (u : Directions n) :
    density k (liftRadial (supp z) t) u / (n.choose k : ℝ) = dens k z t u := by
  have hh := (F.jets.slices _ ht).contDiffAt ((offZero_open n).mem_nhds (offZero_dir u))
  rw [dens,Spherical.Space.P_apply]
  congr 1
  apply density_congr (hh.of_le (by simp)) ((Spherical.Space.smooth (z t) u).of_le (by simp))
  intro v
  rw [extend_dir,liftRadial,direction_unit]

theorem eta_regular {m : ℕ∞} (hT : 0 < T)
    (hj : Mixed m T (offZero n) (liftRadial (supp z))) :
    ContDiffOn ℝ m (fun t => eta (fun v => φ v.val) (supp z t) (dens k z t)) (Icc 0 T) := by
  have hi := sphere_integral hT (hj.mul ((radial_density hj k).smooth_comp
    (show ContDiff ℝ ∞ (fun w : ℝ => w / (n.choose k : ℝ)) from contDiff_id.div_const _)))
  apply (hi.div_const (Entropy.mass (dω n) (fun v => φ v.val))).congr
  intro t ht
  unfold eta
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [show Continuation.unit u.val = u.val from by simp [Continuation.unit],
    ambientDensity_dir,F.density_radial _ ht]
  simp [liftRadial,direction_unit]

theorem mixed (hT : 0 < T) (hφ : Smooth φ) (m : ℕ) :
    Mixed m T (offZero n) (liftRadial (supp z)) := by
  induction m with
  | zero => exact F.jets
  | succ m ih =>
    rw [Nat.cast_succ]
    have hp t (ht : t ∈ Icc 0 T) x (_ : x ∈ offZero n) :
        0 < liftRadial (supp z) t x := ((F.eqn t ht).2 _).1
    apply Mixed.step hT ih ((Local.mixed_speed ih hp hφ k p).sub
      (ih.mul (Mixed.time (offZero_open n) (F.eta_regular hT ih))))
    intro t ht x hx
    have hu : Continuation.unit x = (directionOf x).val := by simp [directionOf,show x ≠ 0 from hx]
    dsimp only [Local.radial]
    rw [hu,ambientDensity_dir,← div_eq_mul_inv,F.density_radial t ht]
    exact ((F.eqn t ht).2 (directionOf x)).2

theorem smooth (hT : 0 < T) (hφ : Smooth φ) : Local.SmoothOn T (supp z) := by
  refine ⟨liftRadial (supp z), fun t u => by rw [liftRadial,direction_unit],
    fun t u r hr => by rw [liftRadial,liftRadial,direction_unit,directionOf_pos_smul hr],?_⟩
  intro t ht u
  apply contDiffWithinAt_infty.mpr
  intro m
  have hJ : ContDiffOn ℝ m (liftRadial (supp z)).uncurry (Icc 0 T ×ˢ offZero n) := by
    simpa using (F.mixed hT hφ m).joint
  apply (hJ (t,u.val) ⟨ht,offZero_dir u⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Prod.snd ⁻¹' offZero n,
    continuous_snd.continuousAt.preimage_mem_nhds ((offZero_open n).mem_nhds (offZero_dir u)),
    fun _ h => ⟨h.2.1,h.1⟩⟩

theorem diff (hφ : Smooth φ) (t : ℝ) (ht : t ∈ Ioo 0 T) : DifferentiableAt ℝ z t := by
  have hT := ht.1.trans ht.2
  obtain ⟨y,_,hd,hy⟩ := (F.smooth hT hφ).path hT
  rw [interior_Ico] at hd
  apply (hd.differentiableAt (isOpen_Ioo.mem_nhds ht)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact Spherical.Space.injective n (ContinuousMap.ext fun u =>
    (congrFun (hy r (Ioo_subset_Ico_self hr)) u).symm)

end Slab
end RadiiFlow
