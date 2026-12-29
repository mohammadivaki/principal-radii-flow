module

public import RadiiFlow.Pasting
public import RadiiFlow.SmoothLimit

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

namespace Orbit
open Entropy
variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Profile n} {p : ℝ} {Y : Set E} {A : SupportSpace E n k} {y : E}

theorem lift_uniform {D : Set ℝ} {z : ℝ → E} (H : A.Bounds (z '' D))
    (hf : UniformContinuousOn (fun t => A.S (z t)) D) : UniformContinuousOn z D := by
  let K := closure (z '' D)
  have hc : IsCompact K := A.compact_of_bounds H.openSet H.contains H.smooth H.bound
  rw [Metric.uniformContinuousOn_iff] at hf ⊢
  intro ε hε
  let V := (K ×ˢ K) ∩ {q : E × E | ε ≤ dist q.1 q.2}
  have hv : IsCompact V := (hc.prod hc).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let d := fun q : E × E => dist (A.S q.1) (A.S q.2)
  have hd : Continuous d := (A.S.continuous.comp continuous_fst).dist
    (A.S.continuous.comp continuous_snd)
  have hp q (hq : q ∈ V) : 0 < d q := by
    exact dist_pos.mpr fun he => (dist_pos.mp (hε.trans_le hq.2)) (A.injective he)
  obtain ⟨r,hr,hr'⟩ := hv.exists_forall_le' hd.continuousOn hp
  obtain ⟨δ,hδ,hh⟩ := hf r hr
  refine ⟨δ,hδ,fun a ha b hb hab => ?_⟩
  exact lt_of_not_ge fun h => (hh a ha b hb hab).not_ge (hr' (z a,z b)
    ⟨⟨subset_closure ⟨a,ha,rfl⟩,subset_closure ⟨b,hb,rfl⟩⟩,h⟩)

theorem closed_endpoint {T : ℝ} {z : ℝ → E} (hT : 0 < T)
    (H : A.Bounds (z '' Ico 0 T)) (hf : UniformContinuousOn z (Ico 0 T)) :
    ∃ w : ℝ → E, EqOn w z (Ico 0 T) ∧ ContinuousOn w (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, w t ∈ closure (z '' Ico 0 T) := by
  let K := closure (z '' Ico 0 T)
  have hc : IsCompact K := A.compact_of_bounds H.openSet H.contains H.smooth H.bound
  have hd : Ico (0:ℝ) T ∈ 𝓝[<] T := Ico_mem_nhdsLT hT
  have hz : Cauchy (Filter.map z (𝓝[<] T)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
    let V := Ico 0 T ∩ Metric.ball T (δ/2)
    have hv : V ∈ 𝓝[<] T := inter_mem hd (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hδ)))
    refine ⟨z '' V, Filter.image_mem_map hv, ?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact hh a ha.1 b hb.1 (lt_of_le_of_lt (dist_triangle_right a b T)
      (by linarith [Metric.mem_ball.mp ha.2, Metric.mem_ball.mp hb.2]))
  obtain ⟨y,hy,ht⟩ := hc.isComplete _ hz (le_principal_iff.mpr (Filter.mem_map.mpr
    (Filter.mem_of_superset hd (fun t h => subset_closure ⟨t,h,rfl⟩))))
  let w := Function.update z T y
  have he : EqOn w z (Ico 0 T) := fun _ h => Function.update_of_ne h.2.ne _ _
  have hw : w T = y := Function.update_self _ _ _
  refine ⟨w,he,fun t h => ?_,fun t h => ?_⟩
  · rcases h.2.eq_or_lt with rfl|hl
    · apply ContinuousWithinAt.mono _ Icc_subset_Iic_self
      rw [← insert_Iio,continuousWithinAt_insert_self]
      change Tendsto w (𝓝[<] t) (𝓝 (w t))
      rw [hw]
      exact (show Tendsto z _ _ from ht).congr' (Filter.mem_of_superset hd fun s hs => (he hs).symm)
    · apply ((hf.continuousOn.congr he) t ⟨h.1,hl⟩).mono_of_mem_nhdsWithin
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio T,Iio_mem_nhds hl,fun _ hq => ⟨hq.2.1,hq.1⟩⟩
  · rcases h.2.eq_or_lt with rfl|hl
    · rwa [hw]
    · rw [he (show t ∈ Ico 0 T from ⟨h.1,hl⟩)]
      exact subset_closure ⟨t,⟨h.1,hl⟩,rfl⟩

end Orbit
end RadiiFlow
