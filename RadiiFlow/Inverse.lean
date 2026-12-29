module

public import RadiiFlow.NormalizedResult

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

def Lifetime (D : Set ℝ) : Prop :=
  D = Ici 0 ∨ ∃ T : ℝ, 0 < T ∧ D = Ico 0 T

variable {D : Set ℝ} {a : ℝ → ℝ}

theorem Lifetime.initial (h : Lifetime D) : 0 ∈ D := by
  rcases h with rfl|⟨t,ht,rfl⟩
  · exact le_rfl
  · exact ⟨le_rfl,ht⟩

theorem Lifetime.slab (h : Lifetime D) {t : ℝ} (ht : t ∈ D) :
    0 ≤ t ∧ Icc 0 t ⊆ D := by
  rcases h with rfl|⟨b,hb,rfl⟩
  · exact ⟨ht,Icc_subset_Ici_self⟩
  · exact ⟨ht.1,fun _ hy => ⟨hy.1,hy.2.trans_lt ht.2⟩⟩

theorem primitive (h : Continuous a) :
    ∃ b : ℝ → ℝ, b 0 = 0 ∧ ∀ t, HasDerivAt b (a t) t := by
  refine ⟨fun t => ∫ r in (0:ℝ)..t, a r,intervalIntegral.integral_same,fun t => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem time_domain {b : ℝ → ℝ} (hc : Continuous b) (hm : StrictMono b) (h₀ : b 0 = 0) :
    Lifetime (b '' Ici 0) := by
  have he (t : ℝ) (ht : 0 ≤ t) (h : ∃ s ∈ b '' Ici 0, t < s) : t ∈ b '' Ici 0 := by
    obtain ⟨_,⟨s,hs,rfl⟩,h⟩ := h
    apply image_mono (show Icc 0 s ⊆ Ici 0 from Icc_subset_Ici_self)
    rw [hc.continuousOn.image_Icc_of_monotoneOn hs (hm.monotone.monotoneOn _),h₀]
    exact ⟨ht,h.le⟩
  have hh (t) (ht : t ∈ b '' Ici 0) : 0 ≤ t ∧ ∃ s ∈ b '' Ici 0, t < s := by
    obtain ⟨r,hr,rfl⟩ := ht
    exact ⟨h₀ ▸ (hm.monotone (show 0 ≤ r from hr)),_,⟨r+1,le_trans hr (lt_add_one _).le,rfl⟩,
      hm (lt_add_one _)⟩
  by_cases hb : BddAbove (b '' Ici 0)
  · right
    have hpos : 0 < b 1 := h₀ ▸ hm zero_lt_one
    refine ⟨sSup (b '' Ici 0),hpos.trans_le (le_csSup hb ⟨1,zero_le_one,rfl⟩),?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨ht',s,hs,h⟩ := hh _ ht
      exact ⟨ht',h.trans_le (le_csSup hb hs)⟩
    · intro ht
      exact he _ ht.1 (exists_lt_of_lt_csSup ⟨b 0,0,le_rfl,rfl⟩ ht.2)
  · left
    exact Subset.antisymm (fun _ ht => (hh _ ht).1)
      (fun t ht => he _ ht (not_bddAbove_iff.mp hb t))

/-- The increasing change of time may have finite range. Its inverse
has the prescribed derivative also at zero. -/
theorem inverse_clock (ha : Continuous a) (hp : ∀ t, 0 < a t) :
    ∃ (D : Set ℝ) (r : ℝ → ℝ), Lifetime D ∧ r 0 = 0 ∧ StrictMonoOn r D ∧
      r '' D = Ici 0 ∧ ∀ t ∈ D, HasDerivAt r (a (r t))⁻¹ t := by
  obtain ⟨b,h₀,hd⟩ := primitive ha
  have hc : Continuous b := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : StrictMono b := strictMono_of_deriv_pos fun t => by rw [(hd t).deriv]; exact hp t
  let r := Function.invFun b
  have ir : Function.LeftInverse r b := Function.leftInverse_invFun hm.injective
  refine ⟨b '' Ici 0,r,time_domain hc hm h₀,by simpa only [h₀] using ir 0,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ h
    rw [ir x,ir y]
    exact hm.lt_iff_lt.mp h
  · rw [image_image,show (fun t => r (b t)) = id from funext ir,image_id]
  rintro _ ⟨x,hx,rfl⟩
  have nh : ∀ᶠ y in 𝓝 (b x), b (r y) = y := by
    have hi := hc.image_Ioo_of_strictMono (a := x-1) (b := x+1) hm
    have hh : b '' Ioo (x-1) (x+1) ∈ 𝓝 (b x) := by
      rw [hi]
      exact Ioo_mem_nhds (hm (sub_one_lt x)) (hm (lt_add_one x))
    filter_upwards [hh] with y hy
    obtain ⟨s,_,rfl⟩ := hy
    rw [ir s]
  have cr : ContinuousAt r (b x) := by
    apply tendsto_order.mpr
    constructor
    · intro d hd'
      have h := hm hd'
      rw [ir x] at h
      filter_upwards [nh,lt_mem_nhds h] with y hy hy'
      exact hm.lt_iff_lt.mp (hy.symm ▸ hy' : b d < b (r y))
    · intro d hd'
      have h := hm hd'
      rw [ir x] at h
      filter_upwards [nh,gt_mem_nhds h] with y hy hy'
      exact hm.lt_iff_lt.mp (hy.symm ▸ hy' : b (r y) < b d)
  exact HasDerivAt.of_local_left_inverse cr (hd _) (hp _).ne' nh

end RadiiFlow
