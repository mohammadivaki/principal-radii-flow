module

public import RadiiFlow.LossJet
public import RadiiFlow.MaximalMotion

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open Motion Orbit
variable {n k : ℕ} {p T : ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
  {D J : Set ℝ} {X Y : ℝ → Surface n} {ν μ : ℝ → Sphere n → Sphere n}
  {g : Profile n} {hk : 0 < k} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

open Loss

/-- Curvature becomes unbounded at a fixed normal. In particular no
smooth strictly convex solution with the prescribed initial surface
can continue through time T. -/
def CurvatureSingularity (k : ℕ) (p : ℝ) (g : Profile n)
    (Z : Surface n) (T : ℝ) : Prop :=
  ∃ X ν, X 0 = Z ∧ Solves k p g (Ico 0 T) X ν ∧
    (∃ x : Sphere n, ∀ M : ℝ, 0 < M → ∀ᶠ t in 𝓝[<] T,
      (∃ ρ, PrincipalRadii (Motion.support X t) x ρ) ∧
      ∀ ρ, PrincipalRadii (Motion.support X t) x ρ → ∃ i, M < (ρ i)⁻¹) ∧
    ∀ J Y μ, Lifetime J → Y 0 = Z → Solves k p g J Y μ →
      J ⊆ Ico 0 T ∧ EqOn X Y J ∧ EqOn ν μ J

/-- Example 4.1. The perturbation of the initial support by the support
of a ball can be taken arbitrarily small. -/
theorem example_4_1 (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Directions n) :
    let g := rotational a (Loss.weight (p+k-1))
    (∀ u, 0 < g u) ∧
    (∃ φ : Ambient n → ℝ, ContDiff ℝ ∞ φ ∧ restrictSphere φ = g) ∧
    deriv (Loss.weight (p+k-1)) 0 = 0 ∧
    meridian (fun θ => Loss.weight (p+k-1) θ ^ (1 / (p+k-1) : ℝ)) 0 < 0 ∧
    ∀ d : ℝ, 0 < d → ∃ δ ∈ Ioo (0:ℝ) d, ∃ T ∈ Ioo (0:ℝ) d,
      ∃ (Z : Surface n) (K : Set (Ambient n)), InitialHypersurface Z ∧
        Embedding.support Z = rotational a (perturbed δ) ∧ IsCompact K ∧
        StrictConvex ℝ K ∧ 0 ∈ interior K ∧ Set.range Z = frontier K ∧
        CurvatureSingularity k p g Z T := by
  intro g
  obtain ⟨hg,⟨φ,hφ,hφ'⟩,hd,hmer,hs⟩ := LossLocal.example_4_1_smooth hk hkn hp a
  have he : restrictSphere φ = g := funext hφ'
  have cg : Continuous g := he ▸ (hφ.continuous.comp continuous_subtypeVal :
    Continuous (restrictSphere φ))
  refine ⟨hg,⟨φ,hφ,he⟩,hd,hmer,fun d h => ?_⟩
  obtain ⟨δ,hδ,t,ht,r,hr,⟨Z,K,hZ,hz,hK,hcv,hi,hfr,_⟩,_,_,H,S,h₀,hF,hm,_,_,_,_,
    ⟨x,_,_,_,hb⟩,_,_,hno⟩ := hs d h
  have iw : Window (Ico 0 r) := Window.finite hr.1
  obtain ⟨X,ν,hX,hν,hH⟩ := Motion.reparametrize iw hkn.le hF
    (fun t h ht => hm t ⟨ht,h.2⟩) hZ (h₀.trans hz.symm)
  refine ⟨δ,hδ,r,⟨hr.1,hr.2.trans ht.2⟩,Z,K,hZ,hz,hK,hcv,hi,hfr,
    X,ν,hX,hν,⟨x,fun M hM => ?_⟩,?_⟩
  · filter_upwards [Ico_mem_nhdsLT hr.1,hb M hM] with u hu hu'
    rw [hH hu]
    exact hu'
  intro J Y μ hJ hY hμ
  have hsub : J ⊆ Ico 0 r := by
    intro b hb'
    have hh := hJ.slab hb'
    refine ⟨hh.1,lt_of_not_ge fun hbr => ?_⟩
    have hinc := (Icc_subset_Icc_right hbr).trans hh.2
    obtain ⟨R,hR,cy,cr⟩ := hμ.support_flow hJ.window hkn.le
    apply hno
    refine ⟨Motion.support Y,R,?_,hR.restrict hinc,cy.mono (prod_mono_left hinc),
      cr.mono (prod_mono_left hinc)⟩
    rw [Motion.support,hY,h₀,hz]
  exact ⟨hsub,(hν.restrict hsub).unique hμ hJ.window hkn.le hg cg (hX.trans hY.symm)⟩

end RadiiFlow
