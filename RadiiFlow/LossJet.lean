module

public import RadiiFlow.LossLocal
public import RadiiFlow.LossJetSpatial

/-! # The smooth scalar solution in Example 4.1 -/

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

/-- Example 4.1 in the support function formulation. The initial function is
the integral on p. 16 plus a positive constant δ. The axis a is arbitrary. -/
theorem example_4_1_smooth (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Directions n) :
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
        (∀ b ∈ Ioo (0:ℝ) r, Local.SmoothOn b H) ∧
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
  obtain ⟨d₀,hd₀,hnear⟩ := Path.small_perturbations D
  obtain ⟨δ,hδ,t,ht,P,hno⟩ := nearby_failure hkn hp hφ D (lt_min hd' hd₀)
  have hP := hnear δ ⟨hδ.1,(lt_min_iff.mp hδ.2).2⟩ P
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
  refine ⟨δ,⟨hδ.1,(lt_min_iff.mp hδ.2).1⟩,t,⟨ht.1,(lt_min_iff.mp (lt_min_iff.mp ht.2).2).1⟩,
    r,hr,initial_surface ⟨j+1,hkn⟩ a hδ.1,
    ⟨fun z => support a z + δ,fun x => (support_smooth a x).add contDiffAt_const,?_⟩,hσ,
    P.h,P.σ,P.initial_value,?_,fun b hb => P.smooth hP (hb.2.trans hrT.2).le,
    P.joint.1.mono ht',P.joint.2.mono ht',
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
