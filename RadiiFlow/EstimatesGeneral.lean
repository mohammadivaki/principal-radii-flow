module

public import RadiiFlow.EstimatesStandaloneFlow
public import RadiiFlow.Reflection
public import RadiiFlow.UniformBounds

/-! # The uniform estimates for Theorem 1.3 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow

open Parabolic
variable {n l k : ℕ} {z : ℝ → Spherical.Space n} {p a b : ℝ} {D : Set ℝ} {φ : Profile n}

/-- Section 3, Theorem 1.3. Apply the reflection estimate, then use the
nonhomogeneous tests and the constant lower support for the least radius. -/
theorem estimates_1_3 (hk : 0 < k) (hkn : k ≤ n) (hp : 2 ≤ p) :
    EstimatesFor (n:=n) k p (fun _ => 1) := by
  intro D z hc h₀ hi hm F
  have hs : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hd := F.diff hs
  obtain ⟨a,b,ha,hh⟩ := Reflection.uniform_support hk hkn hp hc h₀ F.cont hd F.eqn hm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨f,hf⟩ := datum_lift hs
  have hroot : Estimates.PositiveRoot (p + ((l+1:ℕ):ℝ) - 1) (fun _ : Sphere n => 1) := by
    intro u v ho
    simp
  obtain ⟨A,hA,hlo⟩ := Estimates.lemma_2_9_full (Nat.succ_pos _) hkn hs (fun _ => zero_lt_one)
    hc h₀ hi F.cont hd F.eqn ha hh
  obtain ⟨B,hB⟩ := Estimates.supports_on F.eqn
  obtain ⟨v⟩ := directions_nonempty n
  have hb := (ha.trans_le (hh _ h₀ le_rfl v).1).trans_le (hh _ h₀ le_rfl v).2
  let ε := min (a^2) (1/b^2)
  have hε : 0 < ε := by unfold ε; positivity
  have hr (t) (ht : t ∈ D) (ht₀ : 0 ≤ t) (u) :
      Estimates.distanceSq z (t,u) ∈ Icc ε (1/ε) := by
    have hr := Estimates.Spatial.distance_bounds (hB t ht).2.1 (hB t ht).1 ha (hh t ht ht₀) u
    refine ⟨(min_le_left _ _).trans hr.1,hr.2.trans ?_⟩
    rw [le_div_iff₀ hε,mul_comm]
    exact (le_div_iff₀ (pow_pos hb 2)).mp (min_le_right _ _)
  obtain ⟨d,_,hhi⟩ := Estimates.lemma_2_10_full (Nat.succ_pos _) hkn hs (fun _ => zero_lt_one)
    hc h₀ hi F.cont hd F.eqn hε hr
  obtain ⟨m,M,h₁,h₂,h'⟩ := Estimates.remark_2_8_2 (d:=d) hkn hp f hf (fun _ => zero_lt_one)
    hroot hc h₀ hi F.cont hd F.eqn ha hh hA
    (fun s hst ht u => ⟨hlo s hst ht u,hhi s hst ht u⟩)
  exact bounds_of_inverse ha h₁ h₂ (fun t ht => hh t ht (F.times ht))
    (fun t ht => h' t ht (F.times ht))

end RadiiFlow

