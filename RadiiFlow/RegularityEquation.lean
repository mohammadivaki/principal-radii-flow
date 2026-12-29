module

public import RadiiFlow.RegularitySpeed

/-! # The uniform parabolic estimate for the speed in §3 -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Regularity

variable {d k : ℕ} {u : V d → ℝ → ℝ} {g : V d → ℝ} {η : ℝ → ℝ}
    {x : V d} {t p m B : ℝ} {z : V d × ℝ} {K : Set (M d)} {S : Set (V d × ℝ)}

/-- In homogeneous coordinates, g depends only on the space variable.
The bounds are of order at most two. -/
structure Solution (S : Set (V d × ℝ)) (k : ℕ) (p : ℝ) (g : V d → ℝ) (η : ℝ → ℝ)
    (u : V d → ℝ → ℝ) (m B : ℝ) (K : Set (M d)) : Prop where
  domain : IsOpen S
  smooth : ∀ z ∈ S, ContDiffAt ℝ ∞ (uncurry u) z
  datum : ∀ z ∈ S, ContDiffAt ℝ ∞ g z.1
  dataBounds : ∀ z ∈ S, g z.1 ∈ Icc m B
  supports : ∀ z ∈ S, u z.1 z.2 ∈ Icc m B
  matrices : ∀ z ∈ S, hess u z.1 z.2 ∈ K
  drift : ∀ z ∈ S, |η z.2| ≤ B
  evolves : ∀ z ∈ S, deriv (u z.1) z.2 = F k p g u z.1 z.2 - η z.2 * u z.1 z.2

structure FirstBounds (S : Set (V d × ℝ)) (u : V d → ℝ → ℝ) (g : V d → ℝ) (B : ℝ) : Prop where
  datum : ∀ z ∈ S, ‖fderiv ℝ g z.1‖ ≤ B
  support : ∀ z ∈ S, ‖fderiv ℝ (fun y => u y z.2) z.1‖ ≤ B

theorem Solution.equation (H : Solution S k p g η u m B K)
    (hk : 0 < k) (hm : 0 < m) (hK : ∀ R ∈ K, IsStrictKAdmKW k R)
    (hx : (x,t) ∈ S) :
    Parabolic.operator (symbol k (theta p (g x) (u x t)) (hess u x t)) 0 (F k p g u) x t =
      source k p (η t) (u x t) (F k p g u x t) := by
  have hs : ∀ᶠ z in 𝓝 (x,t), z ∈ S := H.domain.mem_nhds hx
  refine speed_equation hk (H.datum _ hx) (hs.mono H.smooth) (hm.trans_le (H.supports _ hx).1)
    (hK _ (H.matrices _ hx)) ?_
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hs] with y hy
  exact H.evolves (y,t) hy

/-- All constants are chosen before the solution or time interval. -/
theorem parabolic_equation (hk : 0 < k) (hkd : k ≤ d) (hc : IsCompact K)
    (hK : ∀ R ∈ K, IsStrictKAdmKW k R) (hm : 0 < m) (B p : ℝ) :
    ∃ l L a b : ℝ, 0 < l ∧ l ≤ L ∧ 0 < a ∧ a ≤ b ∧
    ∀ {S g η u}, Solution S k p g η u m B K →
      (∀ z ∈ S, F k p g u z.1 z.2 ∈ Icc a b) ∧
      Parabolic.Equation S l L 0 b b (F k p g u) := by
  obtain ⟨a,b,ha,hb,hbnd⟩ := scalar_controls hk hc hK hm B p
  obtain ⟨l,L,hl,hL,hell⟩ := speed_ellipticity hk hkd hc hK ha hb
  refine ⟨l,L,a,b,hl,hL,ha,hb,?_⟩
  intro S g η u H
  have hx (z) (hz : z ∈ S) := hbnd _ (H.dataBounds z hz) _ (H.supports z hz)
    _ (H.matrices z hz) _ (H.drift z hz)
  refine ⟨fun z hz => (hx z hz).2.1,fun z hz => smooth_F k p (H.datum z hz)
    (H.smooth z hz) (hm.trans_le (H.supports z hz).1),?_,?_⟩
  · intro z hz
    have hh : F k p g u z.1 z.2 ∈ Icc a b := (hx z hz).2.1
    rw [abs_of_pos (ha.trans_le hh.1)]
    exact hh.2
  · intro z hz
    refine ⟨_,_,coefficients (hell _ (H.matrices z hz) _ (hx z hz).1),?_⟩
    rw [H.equation hk hm hK hz]
    exact (hx z hz).2.2

/-- Interior Hölder continuity of the speed by Krylov–Safonov. -/
theorem speed_holder (hk : 0 < k) (hkd : k ≤ d) (hc : IsCompact K)
    (hK : ∀ R ∈ K, IsStrictKAdmKW k R) (hm : 0 < m) (B p : ℝ) :
    ∃ L a b : ℝ, 0 < L ∧ 0 < a ∧ a ≤ b ∧
    ∀ ρ > 0, ∃ β ∈ Ioo (0:ℝ) 1, ∃ C ≥ 0,
    ∀ {S T g η u}, Solution S k p g η u m B K → T ⊆ S →
      (∀ z ∈ T, Parabolic.Room S L ρ z) →
      (∀ z ∈ T, F k p g u z.1 z.2 ∈ Icc a b) ∧ Parabolic.Holder T β C (F k p g u) := by
  obtain ⟨l,L,a,b,hl,hL,ha,hb,h⟩ := parabolic_equation hk hkd hc hK hm B p
  refine ⟨L,a,b,hl.trans_le hL,ha,hb,fun ρ hρ => ?_⟩
  have hb' := ha.le.trans hb
  obtain ⟨β,hβ,C,hC,hc'⟩ := parabolic_estimate (hk.trans_le hkd) hl hL hb' hb' hρ
  exact ⟨β,hβ,C,hC,fun {_ _ _ _ _} H hi hr =>
    ⟨fun z hz => (h H).1 _ (hi hz),hc' (h H).2 hi hr⟩⟩

end RadiiFlow.Regularity
