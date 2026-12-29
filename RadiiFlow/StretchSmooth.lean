module

public import RadiiFlow.Stretch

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
variable {H S : ℝ → Profile n}

theorem ExpandsOn.restrict {J : Set ℝ} {f : Profile n} (F : ExpandsOn k p f D H S)
    (h : J ⊆ D) : ExpandsOn k p f J H S :=
  fun t ht => ⟨(F t (h ht)).1,fun u =>
    ⟨((F t (h ht)).2 u).1,((F t (h ht)).2 u).2.mono h⟩⟩

theorem expander_smooth (hT : 0 < T) (hφ : Smooth φ)
    (F : ExpandsOn k p (restrictSphere φ) (Icc 0 T) H S)
    (hj : Mixed 0 T (offZero n) (liftRadial H)) : Local.SmoothOn T H := by
  let g := liftRadial H
  have he (t : ℝ) (u : Directions n) : g t u.val = H t u := by
    simp only [g,liftRadial,direction_unit]
  have hs (t) (ht : t ∈ Icc 0 T) (u : Directions n) :
      density k (g t) u / (n.choose k : ℝ) = S t u := by
    obtain ⟨r,hr,hr'⟩ := (F t ht).1 u
    have hg : Smooth (g t) := fun v =>
      (hj.slices _ ht).contDiffAt ((offZero_open n).mem_nhds (offZero_dir v))
    rw [density_eq (r := r) k hg (by simp only [he]; exact hr)]
    exact hr'
  have hm (j : ℕ) : Mixed j T (offZero n) g := by
    induction j with
    | zero => exact hj
    | succ j ih =>
      rw [Nat.cast_succ]
      apply Mixed.step hT ih (Local.mixed_speed ih
        (fun t ht x _ => ((F t ht).2 (directionOf x)).1) hφ k p)
      intro t ht x hx
      have hu : Continuation.unit x = (directionOf x).val := by
        simp [directionOf,show x ≠ 0 from hx]
      rw [Local.radial,hu,ambientDensity_dir,← div_eq_mul_inv,hs t ht]
      exact ((F t ht).2 (directionOf x)).2
  refine ⟨g,he,fun t u c hc => by simp [g,liftRadial,directionOf_pos_smul hc,direction_unit],?_⟩
  intro t ht u
  apply contDiffWithinAt_infty.mpr
  intro j
  have hJ : ContDiffOn ℝ j g.uncurry (Icc 0 T ×ˢ offZero n) := by simpa using (hm j).joint
  apply (hJ (t,u.val) ⟨ht,offZero_dir u⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Prod.snd ⁻¹' offZero n,
    continuous_snd.continuousAt.preimage_mem_nhds ((offZero_open n).mem_nhds (offZero_dir u)),
    fun _ h => ⟨h.2.1,h.1⟩⟩

namespace Unscale
variable (U : Unscale k p φ s z D a r)
include U

theorem smooth (F : NormalizedSolution hk p φ s z) (hφ : Smooth φ)
    (h : T ∈ D) (hT : 0 < T) : Local.SmoothOn T (stretched a r (supp z)) := by
  have hi := (U.domain.slab h).2
  have hr : 0 < r T := U.zero ▸ U.mono U.domain.initial h hT
  have hm : MapsTo r (Icc 0 T) (Icc 0 (r T)) :=
    fun t ht => ⟨U.maps (hi ht),U.mono.monotoneOn (hi ht) h ht.2⟩
  apply expander_smooth hT hφ ((U.expands F).restrict hi)
  exact reparametrize_jets (F.flow _ hr).jets (U.inverse_cont.mono hi) hm
    ((U.cont.comp U.inverse_cont U.maps).mono hi) (fun _ _ _ => rfl)

theorem joint (F : NormalizedSolution hk p φ s z) :
    ContinuousOn (stretched a r (supp z)).uncurry (D ×ˢ univ) ∧
    ContinuousOn (stretched (fun t => a t ^ k) r (dens k z)).uncurry (D ×ˢ univ) := by
  have hf := F.evolution
  have hj := hf.path.joint hk hf.dim (σ := dens k z) (fun t ht => (hf.motion t ht).1)
  have hc : ContinuousOn (fun q : ℝ × Sphere n => r q.1) (D ×ˢ univ) :=
    U.inverse_cont.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have hm : MapsTo (fun q : ℝ × Sphere n => (r q.1,q.2)) (D ×ˢ univ) (Ici 0 ×ˢ univ) :=
    fun _ hx => ⟨U.maps hx.1,hx.2⟩
  have ha := U.cont.comp hc (fun _ hx => U.maps hx.1)
  exact ⟨ha.mul (hj.1.comp (hc.prodMk continuous_snd.continuousOn) hm),
    (ha.pow k).mul (hj.2.comp (hc.prodMk continuous_snd.continuousOn) hm)⟩

end Unscale
end RadiiFlow
