module

public import RadiiFlow.Lifetime
public import RadiiFlow.Motion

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

theorem Lifetime.window (h : Lifetime D) : Window D := by
  rcases h with rfl|⟨t,ht,rfl⟩
  · exact Window.infinite
  · exact Window.finite ht

theorem Motion.Solves.restrict (h : Solves k p g D X ν) (hj : J ⊆ D) :
    Solves k p g J X ν := by
  refine ⟨fun _ ht => h.surface _ (hj ht),fun _ ht => h.outward _ (hj ht),
    fun _ ht => h.positive _ (hj ht),fun _ ht => h.smooth _ (hj ht),
    fun _ ht => h.normal _ (hj ht),fun t ht y => ?_⟩
  obtain ⟨κ,hκ,hr,hd⟩ := h.equation t (hj ht) y
  exact ⟨κ,hκ,hr,hd.mono hj⟩

/-- All other solutions with the same initial embedding are restrictions
of this solution, with the same parametrization and normal. -/
structure MaximalMotion (k : ℕ) (p : ℝ) (g : Profile n) (Z : Surface n)
    (D : Set ℝ) (X : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n) : Prop where
  domain : Lifetime D
  initial : X 0 = Z
  flow : Solves k p g D X ν
  unique : ∀ {J Y μ}, Lifetime J → Y 0 = Z → Solves k p g J Y μ →
    J ⊆ D ∧ EqOn X Y J ∧ EqOn ν μ J
  infinite : (k : ℝ) + 1 ≤ p → D = Ici 0
  expansion : ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < Motion.support X t u

theorem Motion.Solves.maximal (h : Solves k p g D X ν) (hD : Lifetime D)
    (hkn : k ≤ n) (hφ : ∀ u, 0 < g u) (cp : Continuous g) (hi : X 0 = Z)
    (hinf : (k : ℝ) + 1 ≤ p → D = Ici 0)
    (hex : ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < Motion.support X t u) :
    MaximalMotion k p g Z D X ν := by
  refine ⟨hD,hi,h,?_,hinf,hex⟩
  intro J Y μ hJ h₀ hY
  have he := hi.trans h₀.symm
  have hsub : J ⊆ D := by
    intro t ht
    have ht' := hJ.slab ht
    by_contra ht''
    have hinc : D ⊆ Icc 0 t := by
      intro r hr
      have hh := hD.slab hr
      exact ⟨hh.1,le_of_not_ge (fun htr => ht'' (hh.2 ⟨ht'.1,htr⟩))⟩
    have eq := (h.unique (hY.restrict (hinc.trans ht'.2)) hD.window hkn hφ cp he).1
    obtain ⟨_,_,ch,_⟩ := hY.support_flow hJ.window hkn
    obtain ⟨u⟩ := directions_nonempty n
    have hc := ch.mono (prod_mono ht'.2 (Subset.rfl : (univ : Set (Sphere n)) ⊆ univ))
    obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
    obtain ⟨r,hr,hx⟩ := hex M
    have hh := hx u
    rw [Motion.support,eq hr] at hh
    have hn : ‖Embedding.support (Y r) u‖ ≤ M := hM (r,u) ⟨hinc hr,mem_univ _⟩
    exact hh.not_ge ((Real.le_norm_self _).trans hn)
  exact ⟨hsub,(h.restrict hsub).unique hY hJ.window hkn hφ cp he⟩

theorem NormalizedSolution.motion (F : NormalizedSolution hk p φ s z) (hp : 2 ≤ p)
    (hφ : Newton.Smooth φ) (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (hZ : InitialHypersurface Z) (hi : restrictSphere s = Embedding.support Z) :
    ∃ D X ν, MaximalMotion k p (restrictSphere φ) Z D X ν ∧
      ∃ r : ℝ → ℝ, StrictMonoOn r D ∧ r '' D = Ici 0 ∧
        ∀ t ∈ D, rescaled p (restrictSphere φ) (Motion.support X) t = Parabolic.supp z (r t) := by
  obtain ⟨D,a,r,U⟩ := F.unscale hs hpos
  have he := (U.initial F hs hpos).trans hi
  obtain ⟨X,ν,h₀,hX,hh⟩ := Motion.reparametrize U.domain.window F.evolution.dim (U.expands F)
    (fun _ ht => U.smooth F hφ ht) hZ he
  have hx (M : ℝ) : ∃ t ∈ D, ∀ u, M < Motion.support X t u := by
    obtain ⟨t,ht,h⟩ := U.unbounded F hp M
    exact ⟨t,ht,by rw [hh ht]; exact h⟩
  refine ⟨D,X,ν,hX.maximal U.domain F.evolution.dim F.evolution.posφ F.evolution.contφ
    h₀ (U.infinite F) hx,r,U.mono,U.range,fun t ht => ?_⟩
  rw [← U.normalize F (by linarith : p ≠ 0) t ht]
  funext u
  rw [rescaled,rescaled,hh ht]

end RadiiFlow
