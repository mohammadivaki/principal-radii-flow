module

public import RadiiFlow.Orbit

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace Orbit
open Entropy
abbrev Model (n : ℕ) {k : ℕ} (hk : 0 < k) := Spherical.Space.model n k hk

variable {n k : ℕ} {φ : Profile n} {p : ℝ} {hk : 0 < k} {z : ℝ → Spherical.Space n}

/-- The normalized support equation and regularity in time on the positive half-line. -/
structure Evolution (hk : 0 < k) (p : ℝ) (φ : Profile n) (z : ℝ → Spherical.Space n) : Prop where
  dim : k ≤ n
  contφ : Continuous φ
  posφ : ∀ u, 0 < φ u
  cont : ContinuousOn z (Ici 0)
  diff : DifferentiableOn ℝ z (interior (Ici 0))
  init : moment (dω n) φ p ((Model n hk).S (z 0)) = mass (dω n) φ
  motion : NormalizedOn k p φ (Ici 0) (fun t => ⇑((Model n hk).S (z t)))
    (fun t => density (Model n hk) (z t))

namespace Evolution

variable (F : Evolution hk p φ z)
include F

theorem path : SmoothPath (Ici 0) (fun t => ⇑((Model n hk).S (z t))) :=
  ⟨z,F.cont,F.diff,fun _ _ => rfl⟩

theorem conserved {t : ℝ} (ht : 0 ≤ t) :
    moment (dω n) φ p ((Model n hk).S (z t)) = mass (dω n) φ := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have h := flow_of_normalized hk F.dim F.contφ F.posφ F.path F.motion
  exact moment_conserved h ht (fun _ hx => hx.1) F.init

theorem derivative (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => -volume (Model n hk) (z s)) (dissipation (Model n hk) φ p (z t)) t := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) F.contφ F.posφ
  have h := flow_of_normalized hk F.dim F.contφ F.posφ F.path F.motion
  have hd := sphere_variation hk F.dim F.path h (fun t ht => (F.motion t ht).1)
    t (by rwa [interior_Ici,mem_Ioi])
  rw [h.integral_rate (μ := dω n) (show t ∈ Ici 0 from ht.le)] at hd
  apply hd.neg.congr_deriv
  unfold dissipation gap Entropy.eta
  rw [F.conserved ht.le]
  field_simp

variable (H : (Model n hk).Bounds (z '' Ici 0))
include H

theorem normalized_limit {y : Spherical.Space n} (hy : y ∈ closure (z '' Ici 0)) :
    moment (dω n) φ p ((Model n hk).S y) = mass (dω n) φ := by
  have hc := moment_cont H F.contφ F.posφ p
  refine closure_minimal (s := z '' Ici 0)
    (t := closure (z '' Ici 0) ∩ (fun w => moment (dω n) φ p ((Model n hk).S w)) ⁻¹'
      {mass (dω n) φ}) ?_ (hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) hy |>.2
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨subset_closure ⟨t,ht,rfl⟩,F.conserved ht⟩

theorem convergence
    (hu : ∀ x ∈ closure (z '' Ici 0), ∀ y ∈ closure (z '' Ici 0), ∀ c,
      Soliton k p φ ((Model n hk).S x) c → Soliton k p φ ((Model n hk).S y) c →
        ⇑((Model n hk).S x) = ⇑((Model n hk).S y)) :
    ∃ x ∈ closure (z '' Ici 0), Soliton k p φ ((Model n hk).S x)
      (volume (Model n hk) x / mass (dω n) φ) ∧ Tendsto z atTop (𝓝 x) := by
  let A := Model n hk
  have hK := A.compact_of_bounds H.openSet H.contains H.smooth H.bound
  have hz (t : ℝ) (ht : 0 ≤ t) : z t ∈ closure (z '' Ici 0) := subset_closure ⟨t,ht,rfl⟩
  have hc := dissipation_cont H F.contφ F.posφ p
  have hD := uniformContinuousOn_observable hK hz hc A.S.continuous.continuousOn
    A.injective.injOn (uniform_support H F.contφ hz F.motion)
  have he (y) (hy : y ∈ closure (z '' Ici 0)) := stationary H hy F.contφ F.posφ F.dim
    (F.normalized_limit H hy)
  have hi : ∀ x ∈ closure (z '' Ici 0), ∀ y ∈ closure (z '' Ici 0),
      dissipation A φ p x = 0 → dissipation A φ p y = 0 →
      -volume A x = -volume A y → x = y := by
    intro x hx y hy hdx hdy hxy
    have hs := he x hx hdx
    rw [neg_inj.mp hxy] at hs
    exact A.injective (ContinuousMap.coe_injective (hu x hx y hy _ hs (he y hy hdy)))
  obtain ⟨x,hx,hd,ht⟩ := tendsto_stationary_of_unique hK hz (volume_cont A _).neg hc hD
    F.derivative (fun t ht => nonpos H (hz t ht.le) F.contφ F.posφ p) hi
  exact ⟨x,hx,he x hx hd,ht⟩

theorem convergence_supercritical (hp : (k : ℝ) + 1 < p) :
    ∃ x ∈ closure (z '' Ici 0), Soliton k p φ ((Model n hk).S x)
      (volume (Model n hk) x / mass (dω n) φ) ∧ Tendsto z atTop (𝓝 x) := by
  apply F.convergence H
  intro x _ y _ c hx hy
  have cx := ((Model n hk).S x).continuous
  have cy := ((Model n hk).S y).continuous
  funext u
  exact le_antisymm (hx.le_of_const_le hy hp F.posφ cx cy le_rfl u)
    (hy.le_of_const_le hx hp F.posφ cy cx le_rfl u)

end Evolution
end Orbit
end RadiiFlow
