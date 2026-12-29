module

public import RadiiFlow.RegularityEquation

/-! # The uniform spatial estimate of order 2 + α in §3 -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Regularity

variable {d k : ℕ} {u : V d → ℝ → ℝ} {g : V d → ℝ} {η : ℝ → ℝ}
    {x : V d} {t p m B : ℝ} {z : V d × ℝ} {K : Set (M d)} {S T : Set (V d × ℝ)}
    {β C r ρ L a b : ℝ}

theorem close_values {f : V d → ℝ} {y z : V d} (hr : r ≤ 1/2) (hβ : β ≤ 1)
    (hB : 0 ≤ B) (hd : ∀ w ∈ closedBall x r, DifferentiableAt ℝ f w)
    (hf : ∀ w ∈ closedBall x r, ‖fderiv ℝ f w‖ ≤ B)
    (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    ‖f y - f z‖ ≤ B * dist y z ^ β := by
  have hh := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd hf hz hy
  rw [← dist_eq_norm y z] at hh
  have hdist : dist y z ≤ 1 := (dist_triangle_right y z x).trans
    ((add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hz)).trans (by linarith))
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one dist_nonneg hdist hβ) hB)

theorem slice_speed (ht : ∀ y ∈ closedBall x r, (y,t) ∈ T)
    (h : Parabolic.Holder T β C (F k p g u)) (y) (hy : y ∈ closedBall x r)
    (z) (hz : z ∈ closedBall x r) :
    ‖F k p g u y t - F k p g u z t‖ ≤ C * dist y z ^ β := by
  simpa only [parabolicDist_def,sub_self,abs_zero,Real.sqrt_zero,add_zero,dist_eq_norm,
    Real.norm_eq_abs] using h (y,t) (ht y hy) (z,t) (ht z hz)

theorem slice_root (hm : 0 < m) (hB : 0 ≤ B)
    (H : Solution S k p g η u m B K) (H₁ : FirstBounds S u g B)
    (hr : r ≤ 1/2) (hβ : β ≤ 1) (hi : T ⊆ S) (ht : ∀ y ∈ closedBall x r, (y,t) ∈ T)
    (hf : ∀ z ∈ T, F k p g u z.1 z.2 ∈ Icc a b)
    (hs : Parabolic.Holder T β C (F k p g u))
    (hL : 0 ≤ L)
    (hl : ∀ q ∈ Icc m B ×ˢ Icc m B ×ˢ Icc a b,
      ∀ w ∈ Icc m B ×ˢ Icc m B ×ˢ Icc a b, |rhs k p q - rhs k p w| ≤ L * ‖q - w‖)
    (y) (hy : y ∈ closedBall x r) (z) (hz : z ∈ closedBall x r) :
    |Hessian.root k (hess u y t) - Hessian.root k (hess u z t)| ≤
      L * max B C * dist y z ^ β := by
  let q := fun v => (g v,u v t,F k p g u v t)
  have he (v) (hv : v ∈ closedBall x r) : q v ∈ Icc m B ×ˢ Icc m B ×ˢ Icc a b :=
    ⟨H.dataBounds _ (hi (ht _ hv)),H.supports _ (hi (ht _ hv)),hf _ (ht _ hv)⟩
  have he' (v) (hv : v ∈ closedBall x r) : rhs k p (q v) = Hessian.root k (hess u v t) :=
    rhs_speed k p (hm.trans_le (he v hv).1.1) (hm.trans_le (he v hv).2.1.1) _
  rw [← he' _ hy,← he' _ hz,mul_assoc]
  refine (hl _ (he _ hy) _ (he _ hz)).trans (mul_le_mul_of_nonneg_left ?_ hL)
  have hd (w) (hw : w ∈ closedBall x r) := hi (ht _ hw)
  have hc : B * dist y z ^ β ≤ max B C * dist y z ^ β :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (close_values hr hβ hB (fun v hv => (H.datum (v,t) (hd _ hv)).differentiableAt
      (by simp)) (fun v hv => H₁.datum _ (hd v hv)) hy hz).trans hc
  · exact (close_values hr hβ hB (fun v hv =>
      (smooth_slice (H.smooth (v,t) (hd _ hv))).differentiableAt (by simp))
      (fun v hv => H₁.support _ (hd v hv)) hy hz).trans hc
  · exact (slice_speed ht hs y hy z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

/-- The order two bounds on the solution and the fixed datum determine all
constants. The time interval, the solution and the center of the spatial ball
are chosen afterwards. -/
theorem interior_estimate (hk : 0 < k) (hkd : k ≤ d) (hc : IsCompact K)
    (hK : ∀ R ∈ K, IsStrictKAdmKW k R) (hm : 0 < m) (hB : m ≤ B) (p : ℝ) :
    ∃ L > 0, ∀ ρ > 0, ∃ β ∈ Ioo (0:ℝ) 1, ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧
    ∀ r ∈ Ioc (0:ℝ) (1/2), ∃ C ≥ 0, ∃ D ≥ 0,
    ∀ {S T g η u}, Solution S k p g η u m B K → FirstBounds S u g B → T ⊆ S →
      (∀ z ∈ T, Parabolic.Room S L ρ z) →
      Parabolic.Holder T β C (F k p g u) ∧
      ∀ x t, (∀ y ∈ closedBall x r, (y,t) ∈ T) →
      ∀ y ∈ closedBall x r, dist (iteratedFDeriv ℝ 2 (fun w => u w t) y)
        (iteratedFDeriv ℝ 2 (fun w => u w t) x) ≤ D * dist y x ^ α := by
  obtain ⟨L,a,b,hL,ha,_,he⟩ := speed_holder hk hkd hc hK hm B p
  obtain ⟨N,hN,hn⟩ := rhs_lip k p hm ha B b
  refine ⟨L,hL,fun ρ hρ => ?_⟩
  obtain ⟨β,hβ,C,hC,hc'⟩ := he ρ hρ
  obtain ⟨α,hα,hαβ,hd⟩ := spatial_estimate hk hkd hc hK hβ.1
  refine ⟨β,hβ,α,hα,hαβ,fun r hr => ?_⟩
  have hm' := hm.le.trans hB
  obtain ⟨D,hD,h⟩ := hd r hr.1 (N * max B C) (mul_nonneg hN (le_max_of_le_left hm'))
  refine ⟨C,hC,D,hD,?_⟩
  intro S T g η u H H₁ hi hroom
  obtain ⟨hf,hs⟩ := hc' H hi hroom
  refine ⟨hs,fun x t ht => h ?_ ?_ (slice_root hm hm' H H₁ hr.2 hβ.2.le hi ht hf hs hN hn)⟩
  · exact fun y hy => smooth_slice (H.smooth _ (hi (ht y hy)))
  · exact fun y hy => H.matrices _ (hi (ht y hy))

end RadiiFlow.Regularity
