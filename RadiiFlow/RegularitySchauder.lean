module

public import RadiiFlow.RegularityJet
public import ChristoffelMinkowski.UniformDerivatives

/-! # The uniform estimates of all spatial orders in §3 -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation
open ChristoffelMinkowski.SpatialSchauder

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t s r b τ : ℝ} {φ : Ambient n → ℝ} {x : Ambient n}
    {I : Set ℝ} {B : ℝ → Body n}

set_option maxHeartbeats 1000000 in
/-- The radius and the support bounds in §2 imply all the spatial estimates
on a fixed interior annulus, after any positive waiting time. -/
theorem all_orders (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ)
    {A : Set (Ambient n)} (hA : IsCompact A) (hi : A ⊆ neighborhood n) (j : ℕ) :
    ∃ C ≥ 0, ∀ {I B}, Family I k p φ r b B → ∀ t, Icc (t-τ) t ⊆ I → ∀ x ∈ A,
      ‖iteratedFDeriv ℝ j (Cone.support (B t)) x‖ ≤ C := by
  obtain ⟨m,M₀,hm,hM,hc⟩ := coordinates hkn p hφ hφ₀ hr hb
  obtain ⟨α,hα,D,_,hD⟩ := jet_control hk hkn p hφ hφ₀ hr hb (half_pos hτ)
    (jetSet n k r b m M₀) (jetSet_compact _ _ _ _ _ _)
  obtain ⟨_,_,hs⟩ := setting hk hkn p hφ hφ₀ hr b hm hM hα
  obtain ⟨C,hC,h⟩ := hs.estimates D hA hi (half_pos hτ) j
  refine ⟨C,hC,?_⟩
  intro I B H t ht
  have hj : Ioc (t - τ/2) t ⊆ I :=
    fun s hs => ht ⟨by linarith [hs.1],hs.2⟩
  have hτ' (s) (hs : s ∈ Ioc (t-τ/2) t) : Icc (s-τ/2) s ⊆ I :=
    fun z hz => ht ⟨by linarith [hs.1,hz.1],hz.2.trans hs.2⟩
  obtain ⟨hF,h₁⟩ := hc H
  have he := solves hF h₁ hj
  have hj' := hD H (convex_Ioc _ _) hτ' he.range
  exact h (by linarith) he hj'

theorem sphere_estimates (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ) (j : ℕ) :
    ∃ C ≥ 0, ∀ {I B}, Family I k p φ r b B → ∀ t, Icc (t-τ) t ⊆ I → ∀ u : Sphere n,
      ‖iteratedFDeriv ℝ j (Cone.support (B t)) u.val‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := all_orders hk hkn p hφ hφ₀ hr hb hτ
    (isCompact_sphere _ _) (sphere_sub n) j
  exact ⟨C,hC,fun {_ _} H t ht u => h H t ht _ u.prop⟩

/-- On the compact interval up to the start of the interior estimates,
joint smoothness of the given solution suffices. -/
theorem initial_estimates {A : Set (Ambient n)} (hA : IsCompact A)
    (h : ∀ z ∈ A ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (uncurry (cone B)) z) (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ A,
      ‖iteratedFDeriv ℝ j (Cone.support (B t)) x‖ ≤ C := by
  let T := Icc (0:ℝ) 1
  have hf : JetBound (A ×ˢ T) (fun _ : T => uncurry (cone B)) j :=
    JetBound.fixed (hA.prod isCompact_Icc) Subset.rfl h
  have hx : JetBound A (fun _ : T => id) j :=
    JetBound.fixed hA Subset.rfl (fun _ _ => contDiffAt_id)
  have ht : JetBound A (fun t : T => fun _ => t.val) j := by
    refine ⟨fun _ _ _ => contDiffAt_const,fun a _ => ⟨1,?_⟩⟩
    intro t x _
    cases a with
    | zero =>
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg t.prop.1]
      exact t.prop.2
    | succ a =>
      rw [iteratedFDeriv_succ_const]
      simp
  obtain ⟨C,hC⟩ := (hf.comp (hx.pair ht) (fun t _ hy => ⟨hy,t.prop⟩)).bound j le_rfl
  exact ⟨C,fun t ht x hx => hC ⟨t,ht⟩ x hx⟩

end RadiiFlow.Regularity
