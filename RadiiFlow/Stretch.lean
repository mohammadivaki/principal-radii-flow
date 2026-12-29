module

public import RadiiFlow.Inverse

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
variable {hk : 0 < k} {D : Set ℝ} {a r : ℝ → ℝ}
abbrev restrictSphere (g : Ambient n → ℝ) : Profile n := fun u => g u.val

def stretched (a r : ℝ → ℝ) (H : ℝ → Profile n) (t : ℝ) (u : Sphere n) :=
  a (r t) * H (r t) u

structure Unscale (k : ℕ) (p : ℝ) (φ s : Ambient n → ℝ)
    (z : ℝ → Spherical.Space n) (D : Set ℝ) (a r : ℝ → ℝ) : Prop where
  domain : Lifetime D
  zero : r 0 = 0
  mono : StrictMonoOn r D
  range : r '' D = Ici 0
  clock : ∀ t ∈ D, HasDerivAt r (Entropy.timeRate k p (a (r t)))⁻¹ t
  start : a 0 = (factor p (restrictSphere φ) (restrictSphere s))⁻¹
  pos : ∀ t, 0 < a t
  growth : ∀ t ∈ Ici 0, HasDerivAt a (a t *
    eta (restrictSphere φ) (supp z t) (dens k z t)) t


theorem NormalizedSolution.unscale (F : NormalizedSolution hk p φ s z)
    (hs : Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val) :
    ∃ D a r, Unscale k p φ s z D a r := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let f := F.evolution
  let g := fun t => eta (restrictSphere φ) (supp z t) (dens k z t)
  have hc : ContinuousOn g (Ici 0) :=
    (Entropy.flow_of_normalized hk f.dim f.contφ f.posφ f.path f.motion).contc
  have he : Continuous (fun t => g (max (0:ℝ) t)) :=
    hc.comp_continuous (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  obtain ⟨b,hb,db⟩ := primitive he
  let c := factor p (restrictSphere φ) (restrictSphere s)
  have hp : 0 < c := Entropy.scale_pos _ f.contφ f.posφ hs.cont hpos _
  let A := fun t => c⁻¹ * Real.exp (b t)
  have hA t : 0 < A t := mul_pos (inv_pos.mpr hp) (Real.exp_pos _)
  have ca : Continuous A := continuous_const.mul (continuous_iff_continuousAt.mpr
    (fun t => (db t).exp.continuousAt))
  obtain ⟨D,r,hD,h0,hr,hi,hd⟩ := inverse_clock
    (show Continuous (fun t => Entropy.timeRate k p (A t)) from ca.rpow_const
      (fun t => Or.inl (hA t).ne')) (fun t => Real.rpow_pos_of_pos (hA t) _)
  refine ⟨D,A,r,hD,h0,hr,hi,hd,by simp [A,hb,c],hA,fun t ht => ?_⟩
  apply ((db t).exp.const_mul c⁻¹).congr_deriv
  simp only [A,max_eq_right (show 0 ≤ t from ht),g,mul_assoc]

namespace Unscale
variable (U : Unscale k p φ s z D a r)
include U

theorem maps : MapsTo r D (Ici 0) :=
  fun _ h => U.range ▸ mem_image_of_mem r h

theorem cont : ContinuousOn a (Ici 0) :=
  fun t ht => (U.growth t ht).continuousAt.continuousWithinAt

theorem inverse_cont : ContinuousOn r D :=
  fun t ht => (U.clock t ht).continuousAt.continuousWithinAt

theorem initial (F : NormalizedSolution hk p φ s z)
    (hs : Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val) :
    stretched a r (supp z) 0 = restrictSphere s := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hp : 0 < factor p (restrictSphere φ) (restrictSphere s) :=
    Entropy.scale_pos _ F.evolution.contφ F.evolution.posφ hs.cont hpos _
  funext u
  rw [stretched,U.zero,U.start,F.initial]
  exact inv_mul_cancel_left₀ hp.ne' _

theorem expands (F : NormalizedSolution hk p φ s z) :
    ExpandsOn k p (restrictSphere φ) D (stretched a r (supp z))
      (stretched (fun t => a t ^ k) r (dens k z)) := by
  intro t ht
  have ha := U.pos (r t)
  have hr := U.maps ht
  have hf := (Trajectory.global F.flow).eqn _ hr
  refine ⟨hf.1.scale ha,fun u => ⟨mul_pos ha (hf.2 u).1,?_⟩⟩
  have hd := (((U.growth _ hr).hasDerivWithinAt).mul (hf.2 u).2).comp t
    (U.clock _ ht).hasDerivWithinAt U.maps
  apply hd.congr_deriv
  have h₀ : 0 < Entropy.timeRate k p (a (r t)) := Real.rpow_pos_of_pos ha _
  unfold stretched
  dsimp only [restrictSphere]
  apply (mul_left_cancel₀ h₀.ne')
  rw [Entropy.timeRate_speed ha (hf.2 u).1]
  field_simp
  ring

theorem normalize (F : NormalizedSolution hk p φ s z) (hp : p ≠ 0) (t : ℝ) (ht : t ∈ D) :
    rescaled p (restrictSphere φ) (stretched a r (supp z)) t = supp z (r t) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let g := restrictSphere φ
  let h := supp z (r t)
  let c := a (r t)
  have hr := U.maps ht
  have hc : 0 < c := U.pos _
  have he := F.evolution
  have hh (u) : 0 < h u := ((he.motion _ hr).2 u).1
  have hi := Entropy.mass_pos (dω n) he.contφ he.posφ
  have hm : Entropy.moment (dω n) g p h = Entropy.mass (dω n) g := he.conserved hr
  have eq : factor p g (stretched a r (supp z) t) = c⁻¹ := by
    change factor p g (fun u => c * h u) = _
    rw [factor,Entropy.scale,ite_eq_right hp,Entropy.moment_mul hh p hc,hm,
      mul_comm (c ^ p),div_mul_eq_div_div,div_self hi.ne',one_div,
      Real.inv_rpow (Real.rpow_nonneg hc.le _),Real.rpow_rpow_inv hc.le hp]
  funext u
  unfold rescaled
  rw [eq]
  exact inv_mul_cancel_left₀ hc.ne' _

end Unscale
end RadiiFlow
