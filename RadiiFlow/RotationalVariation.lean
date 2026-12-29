module

public import RadiiFlow.RotationalIntegral
public import RadiiFlow.EntropyEvolution

/-! # The variations of the two latitude expressions, p. 5

The derivative of the integrand is continuous on each compact time
interval in the interior. We differentiate the integral also when
the lower limit is the south pole. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real MeasureTheory
open scoped ContDiff

namespace RadiiFlow.Rotational

variable {n k : ℕ} {p t θ : ℝ} {D : Set ℝ} {φ : ℝ → ℝ} {H S : ℝ → ℝ → ℝ}

def datum (p : ℝ) (φ h : ℝ → ℝ) (θ : ℝ) := h θ ^ (p-1) / φ θ

structure Path (n k : ℕ) (p : ℝ) (D : Set ℝ) (φ : ℝ → ℝ) (H S : ℝ → ℝ → ℝ) : Prop where
  contφ : Continuous φ
  posφ : ∀ θ, 0 < φ θ
  conth : ContinuousOn H.uncurry (D ×ˢ univ)
  posh : ∀ t ∈ D, ∀ θ, 0 < H t θ
  contσ : ContinuousOn S.uncurry (D ×ˢ univ)
  radii : ∀ t ∈ D, Slice n k (H t) (S t)
  equation : ∀ t ∈ interior D, ∀ θ, HasDerivAt (fun r => H r θ)
    (speed p (φ θ) (H t θ) (S t θ)) t

theorem Path.continuous (h : Path n k p D φ H S) :
    ContinuousOn (fun q : ℝ × ℝ => datum p φ (H q.1) q.2) (D ×ˢ univ) :=
  (h.conth.rpow_const (fun _ hx => Or.inl (h.posh _ hx.1 _).ne')).div
    (h.contφ.comp continuous_snd).continuousOn (fun _ _ => (h.posφ _).ne')

theorem Path.derivative (h : Path n k p D φ H S) (ht : t ∈ interior D) (θ : ℝ) :
    HasDerivAt (fun r => datum p φ (H r) θ) ((p-1) * S t θ) t := by
  have hp := h.posh t (interior_subset ht) θ
  apply (((h.equation t ht θ).rpow_const (p:=p-1) (Or.inl hp.ne')).div_const (φ θ)).congr_deriv
  have he : H t θ ^ (2 - p) * H t θ ^ (p - 1 - 1) = 1 := by
    rw [← rpow_add hp,show 2 - p + (p - 1 - 1) = 0 by ring,rpow_zero]
  unfold speed
  field_simp [(h.posφ θ).ne']
  linear_combination (p-1) * S t θ * he

private theorem as_subtype (n : ℕ) (f : ℝ → ℝ) (hθ : θ ≤ π/2) :
    integral n f θ = ∫ x : Icc θ (π/2), weight n x.val * f x.val
        ∂(volume.comap Subtype.val) := by
  rw [integral,intervalIntegral.integral_of_le hθ,← integral_Icc_eq_integral_Ioc]
  exact (integral_subtype_comap measurableSet_Icc (fun x => weight n x * f x)).symm

theorem Path.variation (h : Path n k p D φ H S) (hθ : θ ≤ π/2) :
    ContinuousOn (fun t => integral n (datum p φ (H t)) θ) D ∧
    ∀ t ∈ interior D, HasDerivAt (fun r => integral n (datum p φ (H r)) θ)
      ((p-1) * integral n (S t) θ) t := by
  let I := Icc θ (π/2)
  let μ : Measure I := volume.comap Subtype.val
  let _ : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.comap' volume
    continuous_subtypeVal (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  let F (t : ℝ) (x : I) := weight n x.val * datum p φ (H t) x.val
  let G (t : ℝ) (x : I) := (p-1) * (weight n x.val * S t x.val)
  have hc : Continuous (fun q : ℝ × I => (q.1,q.2.val)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hw : Continuous (fun q : ℝ × I => weight n q.2.val) :=
    ((continuous_cos.pow _).mul continuous_sin).comp (continuous_subtypeVal.comp continuous_snd)
  have hf : ContinuousOn F.uncurry (D ×ˢ univ) :=
    hw.continuousOn.mul (h.continuous.comp hc.continuousOn (fun _ hq => ⟨hq.1,mem_univ _⟩))
  have hg : ContinuousOn G.uncurry (interior D ×ˢ univ) :=
    continuousOn_const.mul (hw.continuousOn.mul
      (h.contσ.comp hc.continuousOn (fun _ hq => ⟨interior_subset hq.1,mem_univ _⟩)))
  have hd (t) (ht : t ∈ interior D) (x : I) : HasDerivAt (fun r => F r x) (G t x) t := by
    apply ((h.derivative ht x.val).const_mul (weight n x.val)).congr_deriv
    unfold G
    ring
  have he : (fun t => integral n (datum p φ (H t)) θ) = fun t => ∫ x, F t x ∂μ :=
    funext fun _ => as_subtype _ _ hθ
  rw [he]
  refine ⟨Entropy.cont_int hf,fun t ht => ?_⟩
  apply (Entropy.diff_int (μ:=μ) hf hg hd ht).congr_deriv
  rw [as_subtype _ _ hθ,← integral_const_mul]

theorem Path.gap_variation (h : Path n k p D φ H S) (hθ : |θ| < π/2) :
    ContinuousOn (fun t => gap n k (datum p φ (H t)) θ) D ∧
    ∀ t ∈ interior D, HasDerivAt (fun r => gap n k (datum p φ (H r)) θ)
      ((p-1) * gap n k (S t) θ) t := by
  obtain ⟨hc,hd⟩ := h.variation (abs_lt.mp hθ).2.le
  have hv : ContinuousOn (fun t => datum p φ (H t) θ) D :=
    h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr,mem_univ _⟩)
  refine ⟨hv.sub (continuousOn_const.mul hc),fun t ht => ?_⟩
  apply ((h.derivative ht θ).sub ((hd t ht).const_mul (((n:ℝ)-k)/cos θ ^ n))).congr_deriv
  unfold gap
  ring

end RadiiFlow.Rotational
