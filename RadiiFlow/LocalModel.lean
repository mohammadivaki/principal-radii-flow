module

public import RadiiFlow.LocalSpeed
public import ChristoffelMinkowski.ShortCutoff
public import ChristoffelMinkowski.ShortPerturbation

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace Local
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal
variable {n k j : ℕ} {α : ℝ≥0} {p c T M : ℝ} {φ s : Ambient n → ℝ}

def domain (n : ℕ) (c M : ℝ) : Set (State n) :=
  closedBall 0 (M+1) ∩ {u | c/2 ≤ u.2.1}

structure Model (k : ℕ) (p c M : ℝ) (φ : Ambient n → ℝ) (P : Nonlinear n α T) : Prop where
  value : ∀ (u : States n α T) q, u q ∈ domain n c M → P u q = rhs k p φ (u q)
  rate : ∀ (z u : States n α T) q, z q ∈ domain n c M →
    fderiv ℝ P z u q = fderiv ℝ (rhs k p φ) (z q) (u q)

theorem model (k : ℕ) (p : ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) (T : ℝ), ∃ P : Nonlinear n α T,
      Model k p c M φ P ∧ ∀ Z : States n α T, ‖Z‖ ≤ M →
      ∀ {K : ℝ} (W : Response n α T), ‖W‖ ≤ K → Contraction.Frozen P Z W K L := by
  let U := {z : State n | 0 < z.2.1}
  have hh : Continuous (fun z : State n => z.2.1) := continuous_snd.fst
  have ho : IsOpen U := isOpen_lt continuous_const hh
  have hk : IsCompact (domain n c M) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hh)
  have hu : domain n c M ⊆ U := fun _ hz => (half_pos hc).trans_le hz.2
  obtain ⟨G,hs,hg,he⟩ := extend_smooth (rhs k p φ) hk ho hu
    (fun z hz => (rhs_smooth (z := z) hφ.contDiffAt hz k p).contDiffWithinAt)
  obtain ⟨B,hB,h⟩ := post_exists hs hg hM
  refine ⟨B,hB,fun α T => ?_⟩
  obtain ⟨P,hP⟩ := h α (Cyl (Directions n) T) inferInstance
  refine ⟨P,⟨?_,?_⟩,fun _ hz _ _ hw => hP.frozen hw hz⟩
  · intro u q hq
    exact (hP.value _ _).trans (he _ hq).self_of_nhds
  · intro z u q hq
    rw [hP.rate,(he _ hq).fderiv_eq]

theorem near {Z Y : States n α T} {R : ℝ} (hZ : Trace s M Z)
    (hs : ∀ x : Directions n, c ≤ s x.val)
    (hc : R ≤ c/2) (hr : R ≤ 1) (hy : Y ∈ closedBall Z R) (q) :
    Y q ∈ domain n c M := by
  rw [mem_closedBall, dist_eq_norm] at hy
  have hd : ‖Y q - Z q‖ ≤ R := ((Y-Z).norm_apply_le q).trans hy
  constructor
  · rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add (Y q) (Z q)).trans
      ((add_le_add (hd.trans hr) ((Z.norm_apply_le _).trans hZ.bound)).trans_eq (add_comm _ _))
  · rw [Prod.norm_def,Prod.snd_sub,Prod.norm_def,max_le_iff,max_le_iff] at hd
    have hl : ‖(Y q).2.1 - (Z q).2.1‖ ≤ R := hd.2.1
    rw [Real.norm_eq_abs,abs_le,hZ.value] at hl
    change c/2 ≤ (Y q).2.1
    change -R ≤ (Y q).2.1 - s q.val.space.val ∧ _ at hl
    linarith [hs q.val.space,hl.1]

/-- Subtract the initial speed times t. Its norm tends to zero with the time interval. -/
theorem seed_small {f : Ambient n → ℝ} {ε : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hε : 0 < ε) (hf : Smooth f) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ T : ℝ, 0 < T → T ≤ τ →
      ∃ b : States n α T, ‖b‖ ≤ ε ∧
        ∀ x : Directions n, ∀ t : Icc (0:ℝ) T, b (slabMk x t) =
          variation (fun y => (t:ℝ) * f y) x.val := by
  obtain ⟨A,_,ha⟩ := static_smooth hα hα₁ (variation_smooth hf)
  obtain ⟨τ,hτ,hτ₁,he⟩ := short_scale A hε
  refine ⟨τ,hτ,fun T hT ht => ?_⟩
  obtain ⟨V,hV,hv⟩ := time_field n hα hα₁ hT (ht.trans hτ₁)
  obtain ⟨F,hF,hf'⟩ := ha T
  refine ⟨product V F, (product_norm V F).trans ((mul_le_mul hv hf' (norm_nonneg _)
      (by positivity)).trans (he T hT ht)),fun x t => ?_⟩
  rw [product_apply,hV,hF,space_slabMk,time_slabMk,variation_smul ((hf x).of_le (by simp))]

end Local
end RadiiFlow
