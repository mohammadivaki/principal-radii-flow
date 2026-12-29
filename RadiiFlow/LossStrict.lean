module

public import RadiiFlow.LossHeight

/-! # The interval of positivity for the rotational equation -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Homotopy ChristoffelMinkowski.Spherical

variable {n k : ℕ} {G : Plane → ℝ} {a : Sphere n} {t : ℝ} {j : Fin n}

def solution (a : Sphere n) (G : Plane → ℝ) (t : ℝ) :=
  rotational a (slice (inLatitude G) t)

def density (a : Sphere n) (G : Plane → ℝ) (k : ℕ) (t : ℝ) :=
  rotational a (symmetricRadius n k (slice (inLatitude G) t))

def eigenvalues (a : Sphere n) (G : Plane → ℝ) (j : Fin n) (t : ℝ) (u : Sphere n) :=
  spectrum j (meridian (slice (inLatitude G) t) (latitude a u))
    (parallelRadius (slice (inLatitude G) t) (latitude a u))

def Strict (a : Sphere n) (G : Plane → ℝ) (j : Fin n) (t : ℝ) : Prop :=
  ∀ u, 0 < solution a G t u ∧ ∀ i, 0 < eigenvalues a G j t u i

private def position (a : Sphere n) (w : ℝ × Sphere n) : Plane :=
  (sin (latitude a w.2),w.1)

private theorem position_cont (a : Sphere n) : Continuous (position a) :=
  (continuous_sin.comp ((latitude_continuous a).comp continuous_snd)).prodMk continuous_fst

theorem solution_cont (a : Sphere n) (hs : ContDiff ℝ ∞ G) :
    Continuous (solution a G).uncurry := hs.continuous.comp (position_cont a)

theorem density_cont (a : Sphere n) (hs : ContDiff ℝ ∞ G) (hk : 0 < k) :
    Continuous (density a G k).uncurry := by
  have hm := (meridianHeight_cont hs).comp (position_cont a)
  have hp := (parallelHeight_cont hs).comp (position_cont a)
  change Continuous (fun w : ℝ × Sphere n => density a G k w.1 w.2)
  simp only [density,rotational,symmetricRadius,meridian_inLatitude hs,
    parallel_inLatitude hs,sigma_formula n k hk]
  exact ((continuous_const.mul (hp.pow _)).add
    (continuous_const.mul (hm.mul (hp.pow _)))).div_const _

private theorem eigenvalues_cont (a : Sphere n) (hs : ContDiff ℝ ∞ G) (j i : Fin n) :
    Continuous (fun w : ℝ × Sphere n => eigenvalues a G j w.1 w.2 i) := by
  simp only [eigenvalues,spectrum,meridian_inLatitude hs,parallel_inLatitude hs]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact (meridianHeight_cont hs).comp (position_cont a)
  · simp only [ite_eq_right h]
    exact (parallelHeight_cont hs).comp (position_cont a)

private theorem all_pos_open {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℝ × X → ℝ) (hf : Continuous f) :
    IsOpen {t : ℝ | ∀ x : X, 0 < f (t,x)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have hsub : ({t} : Set ℝ) ×ˢ (univ : Set X) ⊆ {w | 0 < f w} := by
    rintro ⟨s,u⟩ ⟨h,_⟩
    change s = t at h
    subst s
    exact ht u
  obtain ⟨W,V,hw,_,htw,hv,hsp⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ
      (isOpen_lt continuous_const hf) hsub
  have hW : t ∈ W := htw (mem_singleton _)
  refine mem_of_superset (hw.mem_nhds hW) ?_
  intro s hsw u
  exact hsp (show (s,u) ∈ W ×ˢ V from ⟨hsw,hv (mem_univ _)⟩)

theorem strict_open (a : Sphere n) (hs : ContDiff ℝ ∞ G) (j : Fin n) :
    IsOpen {t | Strict a G j t} := by
  let V (i : Fin n) := {t : ℝ | ∀ u, 0 < eigenvalues a G j t u i}
  have hv : ∀ i, IsOpen (V i) := fun i =>
    all_pos_open (fun w : ℝ × Sphere n => eigenvalues a G j w.1 w.2 i) (eigenvalues_cont a hs j i)
  have he : {t | Strict a G j t} =
      {t : ℝ | ∀ u, 0 < solution a G t u} ∩ ⋂ i, V i := by
    ext t
    simp only [mem_ofPred_eq,Strict,mem_inter_iff,mem_iInter,V]
    exact ⟨fun h => ⟨fun u => (h u).1,fun i u => (h u).2 i⟩,
      fun h u => ⟨h.1 u,fun i => h.2 i u⟩⟩
  rw [he]
  exact (all_pos_open (solution a G).uncurry (solution_cont a hs)).inter
    (isOpen_iInter_of_finite hv)

theorem strict_density (hs : ContDiff ℝ ∞ G) (ht : Strict a G j t) (k : ℕ) :
    HasDensity k (solution a G t) (density a G k t) := by
  intro u
  exact ⟨_,⟨(ht u).2,height_frame hs t j a u⟩,spectrum_sigma j _ _ k⟩

private theorem radius_pos {h s : Profile n} (hd : HasDensity k h s)
    {u v : Sphere n} {ho : ⟪u.val,v.val⟫ = 0} {r : ℝ} (hr : HasRadius u v ho h r) :
    0 < r := by
  obtain ⟨b,⟨hb,e,he⟩,_⟩ := hd u
  rw [radius_unique hr (he v ho)]
  have hn := e.sum_sq_inner_right (tangentVector u v ho)
  rw [show ‖tangentVector u v ho‖ = 1 from norm_eq_of_mem_sphere v,one_pow] at hn
  obtain ⟨i,hi,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn ▸ one_ne_zero :
    ∑ i, ⟪e i,tangentVector u v ho⟫ ^ 2 ≠ 0)
  exact Finset.sum_pos' (fun l _ => mul_nonneg (hb l).le (sq_nonneg _))
    ⟨i,hi,mul_pos (hb i) (lt_of_le_of_ne (sq_nonneg _) hne.symm)⟩

theorem strict_of_density (hs : ContDiff ℝ ∞ G) (j : Fin n) {s : Profile n}
    (hd : HasDensity k (solution a G t) s) (hp : ∀ u, 0 < solution a G t u) :
    Strict a G j t := by
  intro u
  refine ⟨hp u, fun i => ?_⟩
  obtain ⟨e,he⟩ := height_frame hs t j a u
  let v : Sphere n := ⟨e i, by rw [Metric.mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val,v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have heq : tangentVector u v ho = e i := rfl
  have hr := radius_pos hd (he v ho)
  rw [heq,Finset.sum_eq_single i,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,
    one_pow,mul_one] at hr
  · exact hr
  · intro l _ hl
    rw [e.orthonormal.inner_eq_zero hl,zero_pow (by decide : 2 ≠ 0),mul_zero]
  · simp

theorem strict_meridian (ht : Strict a G j t) : 0 < meridian (slice (inLatitude G) t) 0 := by
  obtain ⟨_,e,_⟩ := principal_constant a zero_lt_one
  let u : Sphere n := ⟨e j, by rw [Metric.mem_sphere,dist_zero_right]; exact e.norm_eq_one j⟩
  have ho : ⟪a.val,u.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e j).prop
  have h := (ht u).2 j
  rwa [eigenvalues,spectrum,ite_eq_left rfl,latitude,ho,arcsin_zero] at h

end RadiiFlow.Loss
