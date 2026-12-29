module

public import RadiiFlow.LossLocalBlowup
public import RadiiFlow.LossLocalGeometry

/-! # Example 4.1. Loss of smooth strict convexity

The common short-time solution and its dependence on the initial support
are proved in this project. A radius vanishes at r and a principal curvature becomes unbounded. By the later time
t the scalar equation (4.1) no longer gives a support function. Comparison
up to r excludes all classical strictly convex continuations. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.LossLocal

open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open RadiiFlow.Estimates
open RadiiFlow.Loss

variable {n k j : ℕ} {α : ℝ≥0} {p c T δ r : ℝ} {a : Directions n} {φ : Ambient n → ℝ}
    {D : Setup α j p φ (support a) T c}

theorem Path.initial_value (P : Path D δ) : P.h 0 = rotational a (perturbed δ) := by
  funext u
  simp only [Path.h,P.initial,support_value,rotational,perturbed]

/-- Short-time existence for (4.1) for the initial support and all
sufficiently small perturbations by balls. The support and matrix of
radii as functions on the common time slab depend smoothly on δ near zero. -/
theorem short_time_family (hj : j+1 < n) (p : ℝ) (a : Directions n) :
    ∃ (φ : Ambient n → ℝ) (T c : ℝ),
      (∀ u : Directions n, φ u.val = rotational a (Loss.weight (p+↑(j+1)-1)) u) ∧
      0 < T ∧ ∃ (D : Setup (1/2) j p φ (support a) T c) (U : ℝ → States n (1/2) T),
        ContDiffAt ℝ ∞ U 0 ∧ ∀ᶠ δ in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ U δ ∧ ∃ P : Path D δ,
          P.Y = U δ ∧ P.h 0 = rotational a (perturbed δ) := by
  obtain ⟨φ,hφ,hv⟩ := ambient_weight a (p+↑(j+1)-1)
  have hp (u : Directions n) : 0 < φ u.val := by rw [hv]; exact weight_pos _ _
  obtain ⟨c,hc⟩ := base_of_profile hj a
  obtain ⟨T,hT,⟨D⟩⟩ := short_problem (α := 1/2) (by norm_num) (by norm_num) hj.le p hφ hp hc
  obtain ⟨U,hU,h⟩ := D.family
  refine ⟨φ,T,c,hv,hT,D,U,hU,?_⟩
  filter_upwards [h] with δ hδ
  obtain ⟨P,hP⟩ := hδ.2
  exact ⟨hδ.1,P,hP,P.initial_value⟩

/-- Example 4.1 in the support function formulation. The initial function is
the integral on p. 16 plus a positive constant δ. The axis a is arbitrary. -/
theorem example_4_1 (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Directions n) :
    (∀ u, 0 < rotational a (Loss.weight (p+k-1)) u) ∧
    (∃ φ : Ambient n → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ u : Directions n, φ u.val = rotational a (Loss.weight (p+k-1)) u) ∧
    deriv (Loss.weight (p+k-1)) 0 = 0 ∧
    meridian (fun θ => Loss.weight (p+k-1) θ ^ (1 / (p+k-1) : ℝ)) 0 < 0 ∧
    ∀ d : ℝ, 0 < d → ∃ δ ∈ Ioo (0:ℝ) d, ∃ t ∈ Ioo (0:ℝ) d, ∃ r ∈ Ioo (0:ℝ) t,
      (∃ (X : C(Directions n, Ambient n)) (K : Set (Ambient n)),
        InitialHypersurface X ∧ Embedding.support X = rotational a (perturbed δ) ∧
        IsCompact K ∧ StrictConvex ℝ K ∧ 0 ∈ interior K ∧ Set.range X = frontier K ∧
        Support.IsSupport K (rotational a (perturbed δ))) ∧
      (∃ s : Ambient n → ℝ, Smooth s ∧
        ∀ x : Directions n, s x.val = rotational a (perturbed δ) x) ∧
      HasDensity k (rotational a (perturbed δ)) (rotational a (symmetricRadius n k (perturbed δ))) ∧
      ∃ H S : ℝ → Profile n, H 0 = rotational a (perturbed δ) ∧
        ExpandsOn k p (rotational a (Loss.weight (p+k-1))) (Ico 0 r) H S ∧
        ContinuousOn H.uncurry (slab (Sphere n) t) ∧ ContinuousOn S.uncurry (slab (Sphere n) t) ∧
        (∃ f : ℝ → Ambient n → ℝ, ∀ b ∈ Icc 0 t, ∀ u : Directions n,
          ContDiffAt ℝ 2 (f b) u.val ∧ H b u = f b u.val ∧
          S b u = Newton.density k (f b) u / (n.choose k : ℝ)) ∧
        (∀ b ∈ Icc 0 t, ∀ u : Directions n, 0 < H b u ∧
          HasDerivWithinAt (fun v => H v u)
            (RadiiFlow.speed p (rotational a (Loss.weight (p+k-1)) u) (H b u) (S b u))
            (Icc 0 t) b) ∧
        (∃ (x y : Directions n) (ho : ⟪x.val,y.val⟫ = 0), HasRadius x y ho (H r) 0 ∧
          ∀ M : ℝ, 0 < M → ∀ᶠ b in 𝓝[<] r, (∃ ρ, PrincipalRadii (H b) x ρ) ∧
            ∀ ρ, PrincipalRadii (H b) x ρ → ∃ i, M < (ρ i)⁻¹) ∧
        (∃ (x y : Directions n) (ho : ⟪x.val,y.val⟫ = 0) (z : ℝ), z < 0 ∧ HasRadius x y ho (H t) z) ∧
        (¬ ∃ K : Set (Ambient n), Support.IsSupport K (H t)) ∧
        ¬ ∃ F Z : ℝ → Profile n, F 0 = H 0 ∧
          ExpandsOn k p (rotational a (Loss.weight (p+k-1))) (Icc 0 r) F Z ∧
          ContinuousOn F.uncurry (slab (Sphere n) r) ∧ ContinuousOn Z.uncurry (slab (Sphere n) r) := by
  obtain ⟨hd,hneg⟩ := weight_condition hp
  refine ⟨fun _ => weight_pos _ _,ambient_weight a _,hd,hneg,?_⟩
  intro d hd'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨φ,T,c,hφ,_,D,_⟩ := short_time_family hkn p a
  obtain ⟨δ,hδ,t,ht,P,hno⟩ := nearby_failure hkn hp hφ D hd'
  have htT : t ∈ Ioo 0 T := ⟨ht.1,(lt_min_iff.mp ht.2).1⟩
  have hn := P.negative_of_failure ⟨htT.1.le,htT.2.le⟩ hno
  have hσ := perturbed_density ⟨j+1,hkn⟩ a (j+1) hδ.1
  have hpos : P.Strict 0 := P.strict_of_density (by rw [P.initial_value]; exact hσ)
  obtain ⟨r,hr,hstrict,hz⟩ := P.first_contact hpos htT hn
  have hrT : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans htT.2⟩
  have hw : (fun x : Directions n => φ x.val) =
      rotational a (Loss.weight (p+↑(j+1)-1)) := funext hφ
  have ht' : slab (Sphere n) t ⊆ slab (Sphere n) T :=
    prod_mono_left (Icc_subset_Icc_right htT.2.le)
  refine ⟨δ,hδ,t,⟨ht.1,(lt_min_iff.mp ht.2).2⟩,r,hr,initial_surface ⟨j+1,hkn⟩ a hδ.1,
    ⟨fun z => support a z + δ,fun x => (support_smooth a x).add contDiffAt_const,?_⟩,hσ,
    P.h,P.σ,P.initial_value,?_,P.joint.1.mono ht',P.joint.2.mono ht',
    ⟨P.u,fun b _ u => ⟨P.spatial b u,rfl,rfl⟩⟩,?_,?_,?_,hno,?_⟩
  · intro x
    simp only [support_value,rotational,perturbed]
  · rw [← hw]
    exact P.expands_before hrT.2.le hstrict
  · intro b hb u
    let B : Icc (0:ℝ) T := ⟨b,Icc_subset_Icc_right htT.2.le hb⟩
    rw [← hφ]
    exact ⟨P.positive u B,(P.equation u B).mono (Icc_subset_Icc_right htT.2.le)⟩
  · obtain ⟨x,y,ho,he⟩ := hz
    exact ⟨x,y,ho,he ▸ P.has_radius r x y ho,P.curvature_blowup hrT hstrict ho he⟩
  · obtain ⟨x,y,ho,he⟩ := hn
    exact ⟨x,y,ho,_,he,P.has_radius t x y ho⟩
  · rw [← hw]
    exact P.no_continuation hrT hstrict hz

end RadiiFlow.LossLocal
