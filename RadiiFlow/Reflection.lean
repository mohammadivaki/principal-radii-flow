module

public import RadiiFlow.ReflectionGradient
public import RadiiFlow.Parabolic
public import RadiiFlow.EntropySphere
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The uniform support estimate in the proof of Theorem 1.3

The initial support is Lipschitz on the unit sphere and has positive
minimum. Reflection bounds the logarithmic gradient at all later times.
The conserved moment fixes the scale. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Reflection

open Estimates Parabolic
variable {n k : ℕ} {p : ℝ} {D : Set ℝ} {z : ℝ → Spherical.Space n}

theorem initial_bound (hp : ∀ u, 0 < supp z 0 u) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y w, supp z 0 x ≤ supp z 0 y + L * supp z 0 w * dist x y := by
  let F := Spherical.Space.S n (z 0)
  have hc : IsCompact (sphere (0 : Ambient n) 1) := isCompact_sphere _ _
  have hl : LocallyLipschitzOn (sphere (0 : Ambient n) 1) (extend F) := by
    intro x hx
    have hs : ContDiffAt ℝ 1 (extend F) x :=
      (Spherical.Space.smooth (z 0) ⟨x,hx⟩).of_le (by simp)
    obtain ⟨K,s,hm,hk⟩ := hs.exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hm,hk⟩
  obtain ⟨B,hB⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty F.continuous.continuousOn
  let L := ((B:ℝ)+1) / F u
  have hu : 0 < F u := hp u
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,fun x y w => ?_⟩
  have hi := hB.dist_le_mul x.val x.property y.val y.property
  rw [extend_dir, extend_dir, Real.dist_eq] at hi
  have hb : (B : ℝ) ≤ L * F w := calc
    _ ≤ (B:ℝ)+1 := by linarith
    _ = L * F u := (div_mul_cancel₀ _ hu.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm (mem_univ w)) hL.le
  exact sub_le_iff_le_add'.mp (((le_abs_self _).trans hi).trans
    (mul_le_mul_of_nonneg_right hb dist_nonneg))

theorem uniform_gradient (hk : 0 < k) (hkn : k ≤ n) (hp : 2 ≤ p)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hc : ContinuousOn z D)
    (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn k p (fun _ => 1) D (supp z) (dens k z)) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ D, 0 ≤ t → LogGradient (supp z t) L := by
  obtain ⟨L,hL,hi⟩ := initial_bound (z:=z) (fun u => ((hf _ h₀).2 u).1)
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  obtain ⟨ch,cs⟩ := hs.joint hk hkn (σ:=dens k z) (fun _ ht => (hf _ ht).1)
  refine ⟨L,hL,fun t ht ht₀ => ?_⟩
  exact log_gradient (hf _ ht).1 (fun u => ((hf _ ht).2 u).1)
    (normalized hkn hp hL.le hf ch cs hi (hD.ordConnected.out h₀ ht) t (right_mem_Icc.mpr ht₀))

theorem uniform_support (hk : 0 < k) (hkn : k ≤ n) (hp : 2 ≤ p)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hc : ContinuousOn z D)
    (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn k p (fun _ => 1) D (supp z) (dens k z))
    (hm : Entropy.moment (dω n) (fun _ => 1) p (supp z 0) =
      Entropy.mass (dω n) (fun _ => 1)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ D, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  obtain ⟨γ,hγ,hg⟩ := uniform_gradient hk hkn hp hD h₀ hc hd hf
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have hflow := Entropy.flow_of_normalized hk hkn continuous_const (fun _ => zero_lt_one) hs hf
  let K := Real.exp (Real.pi*γ)
  have hK : 0 < K := Real.exp_pos _
  refine ⟨K⁻¹,K,inv_pos.mpr hK,fun t ht ht₀ u => ?_⟩
  have hcst := Entropy.moment_conserved hflow ht₀ (hD.ordConnected.out h₀ ht) hm
  exact support_bound (hg t ht ht₀) (hk.trans_le hkn) hγ.le (by linarith : 0 < p)
    (φ:=fun _ => 1) (fun _ => zero_lt_one) (hflow.posh t ht)
    (Entropy.mass_pos (dω n) continuous_const (fun _ => zero_lt_one)) hcst u

end RadiiFlow.Reflection
