module

public import RadiiFlow.Trajectory
public import RadiiFlow.EndpointJets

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

namespace Orbit
variable {hk : 0 < k} {Y : Set (Spherical.Space n)}
open Entropy

theorem derivative_at_end (hT : 0 < T)
    (H : (Model n hk).Bounds Y) (hz : ContinuousOn z (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, z t ∈ closure Y)
    (hf : NormalizedOn k p (fun u => φ u.val) (Ico 0 T) (supp z) (dens k z)) :
    NormalizedOn k p (fun u => φ u.val) (Icc 0 T) (supp z) (dens k z) := by
  let A := Model n hk
  let g : Profile n := fun u => φ u.val
  let v := fun u t => velocity (dω n) g p (supp z t) (dens k z t) u
  have hc (u : Sphere n) : ContinuousOn (fun t => supp z t u) (Icc 0 T) :=
    (A.S.continuous.comp_continuousOn hz).eval continuousOn_const
  have hv (u : Sphere n) : ContinuousOn (v u) (Icc 0 T) := by
    have hs : ContinuousOn (fun t => dens k z t u) (Icc 0 T) :=
      ((A.continuous.comp_continuousOn hz).eval continuousOn_const).div_const _
    exact ((continuousOn_const.mul ((hc u).rpow_const
      (fun t ht => Or.inl ((data H (hm t ht)).1 u).ne'))).mul hs).sub
      ((hc u).mul (((volume_cont A (closure Y)).comp hz (fun _ hx => hm _ hx)).div_const _))
  have hd (t) (ht : t ∈ Ioo 0 T) (u) : HasDerivAt (fun r => supp z r u) (v u t) t :=
    ((hf t (Ioo_subset_Ico_self ht)).2 u).2.hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  intro t ht
  have he := data H (hm t ht)
  refine ⟨he.2,fun u => ⟨he.1 u,?_⟩⟩
  rcases ht.2.eq_or_lt with he'|hl
  · subst t
    have hlim : Tendsto (fun s => deriv (fun r => supp z r u) s) (𝓝[<] T) (𝓝 (v u T)) := by
      apply ((hv u T ht).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hT))).congr'
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs
      exact (hd s hs u).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun r hr => (hd r hr u).differentiableAt.differentiableWithinAt)
      ((hc u T ht).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hT) hlim).mono Icc_subset_Iic_self
  · apply ((hf t ⟨ht.1,hl⟩).2 u).2.mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio T,Iio_mem_nhds hl,fun _ hq => ⟨hq.2.1,hq.1⟩⟩

/-- All the spatial derivatives extend continuously to a finite endpoint.
The equation supplies the last one-sided time derivative. -/
theorem close_slab (hT : 0 < T) (hφ : Smooth φ)
    (F : ∀ b ∈ Ioo 0 T, Slab k p φ b z)
    (H : (Model n hk).Bounds (z '' Ico 0 T)) :
    ∃ w, Slab k p φ T w ∧ EqOn w z (Ico 0 T) := by
  have f := Trajectory.finite F
  have hu := uniform_support_on (convex_Ico 0 T) H hφ.cont
    (fun t ht => subset_closure (mem_image_of_mem z ht)) f.eqn
  obtain ⟨w,he,hc,hm⟩ := closed_endpoint hT H (lift_uniform H hu)
  exact ⟨w,⟨hc,endpoint_jets H hc hm,derivative_at_end hT H hc hm (f.move he)⟩,he⟩

end Orbit
end RadiiFlow
