module

public import RadiiFlow.EstimatesCondition

/-! # Time differentiation in a fixed tangent direction -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Least

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic
variable {n l : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) {z : ℝ → Spherical.Space n} {t p ξ : ℝ}
    {D : Set ℝ} {w : Spherical.Space n} {φ : Profile n}

private theorem eval_time {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : E →L[ℝ] C(Directions n,Y)) {y : ℝ → E} {v : E}
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => L (y s) u) (L v u) t :=
  (ContinuousMap.evalCLM (M:=Y) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (L.hasFDerivAt.comp_hasDerivAt t hy)

theorem radius_time (x : UnitTangent n) (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => directionalRadius (z s) x) (directionalRadius w x) t := by
  let v := x.val.2.val
  let a := x.val.1
  have h₀ := eval_time a (E:=Spherical.Space n) (Y:=ℝ) (Spherical.Space.S n) hz
  have h₁ := (eval_time a (E:=Spherical.Space n) (Y:=Ambient n →L[ℝ] ℝ)
    (Spherical.Space.first n) hz).clm_apply (hasDerivAt_const _ a.val)
  have h₂ := ((eval_time a (E:=Spherical.Space n) (Y:=Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
    (Spherical.Space.second n) hz).clm_apply (hasDerivAt_const _ v)).clm_apply
    (hasDerivAt_const _ v)
  have h := (h₂.sub h₁).add h₀
  simp only [map_zero,add_zero,Spherical.Space.first_apply,Spherical.Space.second_apply] at h
  simp only [directionalRadius,WeakLimit.radius,extend_dir]
  exact h

theorem product_time (x : UnitTangent n) (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => productTest z (s,x))
      (Spherical.Space.S n w x.val.1 * directionalRadius (z t) x +
        supp z t x.val.1 * directionalRadius w x) t := by
  have hd := eval_time x.val.1 (E:=Spherical.Space n) (Y:=ℝ) (Spherical.Space.S n) hz
  exact hd.mul (radius_time x hz)

def principalAxis : UnitTangent n :=
  ⟨(u,Parallel.axis B u i),perpendicular B u i⟩

theorem radius_line (y : Spherical.Space n) :
    twice (restriction y (principalAxis u B i)) =
      directionalRadius y (principalAxis u B i) - Spherical.Space.S n y u := by
  obtain ⟨d,hd,hd'⟩ := WeakLimit.hasRadius_ambient u (Parallel.axis B u i)
    (perpendicular B u i) (Spherical.Space.smooth y _)
  simp only [extend_dir] at hd hd'
  have he : deriv (restriction y (principalAxis u B i)) =ᶠ[𝓝 (0:ℝ)] d :=
    hd.mono fun _ hx => hx.deriv
  rw [twice,he.deriv_eq]
  exact hd'.deriv

theorem radius_principal (hb : B.s = Spatial.extSupport (z t)) :
    directionalRadius (z t) (principalAxis u B i) = B.radii u i := by
  have h := component_radius B B.smooth u i
  rw [component_at_principal] at h
  have hh := radius_unique (WeakLimit.hasRadius_ambient u (Parallel.axis B u i)
    (perpendicular B u i) (B.smooth _)) h
  rw [hb] at hh
  exact hh

def speedLine (p : ℝ) (φ h σ : Profile n) (s : ℝ) :=
  speed p (φ (point B u i s)) (h (point B u i s)) (σ (point B u i s))

theorem velocity_radius (hz : HasDerivAt z w t)
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z)) (ht : t ∈ interior D)
    (hb : B.s = Spatial.extSupport (z t)) :
    directionalRadius w (principalAxis u B i) =
      speed p (φ u) (supp z t u) (dens (l+1) z t u) +
      twice (speedLine u B i p φ (supp z t) (dens (l+1) z t)) -
      eta φ (supp z t) (dens (l+1) z t) * B.radii u i := by
  let x := principalAxis u B i
  let E := eta φ (supp z t) (dens (l+1) z t)
  have he : speedLine u B i p φ (supp z t) (dens (l+1) z t) =
      fun s => restriction w x s + E * restriction (z t) x s := by
    funext s
    unfold restriction x principalAxis
    change _ = Spherical.Space.S n w (point B u i s) + E * supp z t (point B u i s)
    rw [Spatial.velocity_value _ hz hf ht,speedLine]
    unfold E
    ring
  obtain ⟨d,hd,hd'⟩ := WeakLimit.hasRadius_ambient u (Parallel.axis B u i)
    (perpendicular B u i) (Spherical.Space.smooth w _)
  obtain ⟨g,hg,hg'⟩ := WeakLimit.hasRadius_ambient u (Parallel.axis B u i)
    (perpendicular B u i) (Spherical.Space.smooth (z t) _)
  simp only [extend_dir] at hd hd' hg hg'
  have hh : deriv (speedLine u B i p φ (supp z t) (dens (l+1) z t)) =ᶠ[𝓝 (0:ℝ)]
      fun s => d s + E*g s := by
    rw [he]
    filter_upwards [hd,hg] with s hst hst'
    exact (hst.add (hst'.const_mul E)).deriv
  change HasDerivAt d (directionalRadius w x - Spherical.Space.S n w u) 0 at hd'
  change HasDerivAt g (directionalRadius (z t) (principalAxis u B i) - supp z t u) 0 at hg'
  rw [radius_principal u B i hb] at hg'
  rw [twice,hh.deriv_eq,(hd'.fun_add (hg'.const_mul E)).deriv,Spatial.velocity_value u hz hf ht]
  unfold x E
  ring

end RadiiFlow.Estimates.Least
