module

public import RadiiFlow.LossStrict
public import RadiiFlow.Comparison

/-! # The obstruction to smooth strictly convex continuation

The initial rotational solution may be continued through a vanishing radius
as a scalar solution. As long as its radii are positive, comparison identifies
it with any strictly convex support function solution having the same data.
At the first vanishing time continuity would give equality again. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Homotopy ChristoffelMinkowski.Spherical
open RadiiFlow.Estimates

variable {n k : ℕ} {a : Sphere n} {p T b : ℝ} {G : Plane → ℝ} {j : Fin n}

theorem expands_before_contact (hs : ContDiff ℝ ∞ G)
    (he : RotationalEquation n k p T (inLatitude G)) (hb : b < T)
    (hr : ∀ t ∈ Icc 0 b, Strict a G j t) :
    ExpandsOn k p (rotational a (weight (p+k-1))) (Icc 0 b) (solution a G) (density a G k) := by
  intro t ht
  refine ⟨strict_density hs (hr t ht) k,fun u => ⟨(hr t ht u).1,?_⟩⟩
  exact (he t (Icc_subset_Ico_right hb ht) _ (latitude_bound a u)).mono (Icc_subset_Ico_right hb)

variable {F S : ℝ → Profile n}

private theorem agree_before_contact (hk : 0 < k) (hkn : k < n)
    (hs : ContDiff ℝ ∞ G) (he : RotationalEquation n k p T (inLatitude G)) (hb : b < T)
    (hF : ExpandsOn k p (rotational a (weight (p+k-1))) (Icc 0 b) F S)
    (cf : ContinuousOn F.uncurry (slab (Sphere n) b))
    (cs : ContinuousOn S.uncurry (slab (Sphere n) b))
    (hi : solution a G 0 = F 0)
    {r : ℝ} (hr : r ≤ b) (hp : ∀ s ∈ Icc 0 r, Strict a G j s) :
    EqOn (solution a G) F (Icc 0 r) := by
  have hsub : Icc (0:ℝ) r ⊆ Icc 0 b := Icc_subset_Icc_right hr
  have hsub' : slab (Sphere n) r ⊆ slab (Sphere n) b := prod_mono_left hsub
  have hF' : ExpandsOn k p (rotational a (weight (p+k-1))) (Icc 0 r) F S := by
    intro s h
    obtain ⟨hd,hv⟩ := hF s (hsub h)
    exact ⟨hd,fun u => ⟨(hv u).1,(hv u).2.mono hsub⟩⟩
  have cw : Continuous (rotational a (weight (p+k-1))) :=
    (weight_smooth _).continuous.comp (latitude_continuous a)
  have hg := expands_before_contact hs he (hr.trans_lt hb) hp
  exact (hg.unique hkn.le (fun _ => weight_pos _ _) cw hF'
    (solution_cont a hs).continuousOn (cf.mono hsub') (density_cont a hs hk).continuousOn
    (cs.mono hsub') hi).1

/-- The competing flow need not have rotational symmetry. -/
theorem no_strict_continuation (hk : 0 < k) (hkn : k < n)
    (hs : ContDiff ℝ ∞ G) (he : RotationalEquation n k p T (inLatitude G))
    (hb : b ∈ Ioo 0 T) (hneg : meridian (slice (inLatitude G) b) 0 < 0)
    (hF : ExpandsOn k p (rotational a (weight (p+k-1))) (Icc 0 b) F S)
    (cf : ContinuousOn F.uncurry (slab (Sphere n) b))
    (cs : ContinuousOn S.uncurry (slab (Sphere n) b))
    (hi : solution a G 0 = F 0) : False := by
  let i : Fin n := ⟨k,hkn⟩
  have hpos (t : ℝ) (ht : t ∈ Icc 0 b) (h : solution a G t = F t) : Strict a G i t := by
    refine strict_of_density hs i (s := S t) (k := k) ?_ ?_
    · rw [h]; exact (hF t ht).1
    · rw [h]; exact fun u => ((hF t ht).2 u).1
  let bad := Icc (0:ℝ) b ∩ {t | Strict a G i t}ᶜ
  have hcompact : IsCompact bad :=
    isCompact_Icc.inter_right (strict_open a hs i).isClosed_compl
  have hbad : b ∈ bad := ⟨⟨hb.1.le,le_rfl⟩,fun h => hneg.not_ge (strict_meridian h).le⟩
  obtain ⟨r,⟨hr,hn⟩,hmin⟩ := hcompact.exists_isLeast ⟨b,hbad⟩
  have h₀ : 0 < r := hr.1.lt_of_ne (by
    intro e
    subst r
    exact hn (hpos _ hr hi))
  have heq : EqOn (solution a G) F (Ico 0 r) := by
    intro t ht
    have hp (s : ℝ) (hs' : s ∈ Icc 0 t) : Strict a G i s := by
      by_contra h
      have hsr := hs'.2.trans_lt ht.2
      exact hsr.not_ge (hmin ⟨⟨hs'.1,hsr.le.trans hr.2⟩,h⟩)
    exact agree_before_contact hk hkn hs he hb.2 hF cf cs hi (ht.2.le.trans hr.2)
      hp (right_mem_Icc.mpr ht.1)
  apply hn
  apply hpos r hr
  funext u
  have hf : ContinuousOn (fun s => F s u) (Icc 0 r) :=
    cf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s h => ⟨Icc_subset_Icc_right hr.2 h,mem_univ _⟩)
  have hg : ContinuousOn (fun s => solution a G s u) (Icc 0 r) :=
    ((solution_cont a hs).comp (continuous_id.prodMk continuous_const)).continuousOn
  have h : EqOn (fun s => solution a G s u) (fun s => F s u) (Ico 0 r) :=
    fun _ ht => congrFun (heq ht) u
  exact h.of_subset_closure hg hf Ico_subset_Icc_self (by rw [closure_Ico h₀.ne])
    (right_mem_Icc.mpr h₀.le)

end RadiiFlow.Loss
