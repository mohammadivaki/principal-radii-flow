module

public import RadiiFlow.Normalization

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

variable {n k : ℕ} {p t T : ℝ} {H S : ℝ → Profile n} {φ : Profile n} {I : Set ℝ}

def factor (p : ℝ) (φ h : Profile n) := Entropy.scale (dω n) φ p h

def rescaled (p : ℝ) (φ : Profile n) (H : ℝ → Profile n) (t : ℝ) (u : Sphere n) :=
  factor p φ (H t) * H t u

def rescaledDensity (k : ℕ) (p : ℝ) (φ : Profile n) (H S : ℝ → Profile n)
    (t : ℝ) (u : Sphere n) := factor p φ (H t) ^ k * S t u

theorem ExpandsOn.toFlowOn (F : ExpandsOn k p φ I H S)
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (ch : ContinuousOn H.uncurry (I ×ˢ univ)) (cs : ContinuousOn S.uncurry (I ×ˢ univ)) :
    Entropy.FlowOn I φ p H S (fun _ => 0) := by
  refine ⟨cp,hp,ch,fun t ht u => ((F t ht).2 u).1,cs,continuousOn_const,?_⟩
  intro t ht u
  rw [mul_zero,sub_zero]
  exact ((F t (interior_subset ht)).2 u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

theorem factor_pos (F : Entropy.FlowOn I φ p H S (fun _ => 0)) (ht : t ∈ I) :
    0 < factor p φ (H t) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  exact Entropy.scale_pos _ F.contφ F.posφ (Entropy.slice_cont F.conth ht) (F.posh t ht) p

/-- Differentiate (1.2) before changing from t to τ. -/
theorem rescaled_derivative (k : ℕ) (F : Entropy.FlowOn I φ p H S (fun _ => 0))
    (ht : t ∈ interior I) (u : Sphere n) :
    HasDerivAt (fun r => rescaled p φ H r u)
      (Entropy.timeRate k p (factor p φ (H t)) *
        (speed p (φ u) (rescaled p φ H t u) (rescaledDensity k p φ H S t u) -
          rescaled p φ H t u * eta φ (rescaled p φ H t) (rescaledDensity k p φ H S t))) t := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hit := interior_subset ht
  have hc := factor_pos F hit
  have ch := Entropy.slice_cont F.conth hit
  have hm := Entropy.moment_pos (dω n) F.contφ F.posφ ch (F.posh t hit) p
  have hi := Entropy.scale_identity (μ := dω n) F.contφ F.posφ ch (F.posh t hit) p
  have he : Entropy.timeRate k p (factor p φ (H t)) *
      eta φ (rescaled p φ H t) (rescaledDensity k p φ H S t) =
      Entropy.mixed (dω n) (H t) (S t) / Entropy.moment (dω n) φ p (H t) := by
    change _ * (Entropy.mixed _ _ _ / Entropy.mass _ _) = _
    unfold rescaled rescaledDensity
    rw [Entropy.mixed_scale]
    exact Entropy.timeRate_mul hc hm hi k _
  have hd := F.equation t ht u
  rw [mul_zero,sub_zero] at hd
  apply ((F.scale_deriv (μ := dω n) ht).mul hd).congr_deriv
  rw [mul_sub, mul_left_comm _ (rescaled _ _ _ _ _) (eta _ _ _), he]
  unfold rescaled rescaledDensity
  rw [Entropy.timeRate_speed hc (F.posh t hit u)]
  unfold Entropy.speed speed factor
  ring

end RadiiFlow
