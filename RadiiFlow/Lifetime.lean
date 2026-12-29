module

public import RadiiFlow.StretchSmooth
public import RadiiFlow.EntropyEta

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open LabelFlow Continuation Spherical.Newton Parabolic
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
variable {n k : ℕ} {p T : ℝ} {φ : Ambient n → ℝ} {s : Ambient n → ℝ}
  {z : ℝ → Spherical.Space n}
variable {hk : 0 < k} {D : Set ℝ} {a r : ℝ → ℝ}
variable {H S : ℝ → Profile n}

namespace Unscale
variable (U : Unscale k p φ s z D a r)
include U

theorem growth_lower (F : NormalizedSolution hk p φ s z) (hp : 2 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, 0 ≤ t → a 0 + c*t ≤ a t := by
  have E := F.evolution
  obtain ⟨m,M,h₀,he⟩ := Entropy.lemma_2_2 hk E.dim hp E.contφ E.posφ
    (convex_Ici _) le_rfl E.path E.motion E.init
  have hd : DifferentiableOn ℝ a (interior (Ici 0)) :=
    fun t ht => (U.growth t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have h (t) (ht : t ∈ interior (Ici (0:ℝ))) : a t * m ≤ deriv a t := by
    have hh := interior_subset ht
    rw [(U.growth _ hh).deriv]
    exact mul_le_mul_of_nonneg_left (he t hh hh).1 (U.pos t).le
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici _) U.cont hd
    (fun t ht => (mul_pos (U.pos t) h₀).le.trans (h t ht))
  refine ⟨a 0 * m,mul_pos (U.pos _) h₀,fun t ht => ?_⟩
  have hx := (convex_Ici (0:ℝ)).mul_sub_le_image_sub_of_le_deriv U.cont hd
    (C := a 0*m) (fun u hu => (mul_le_mul_of_nonneg_right
      (hm le_rfl (interior_subset hu) (interior_subset hu)) h₀.le).trans (h u hu)) 0 le_rfl t ht ht
  linarith

theorem unbounded (F : NormalizedSolution hk p φ s z) (hp : 2 ≤ p) :
    ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < stretched a r (supp z) t u := by
  obtain ⟨c,hc,h⟩ := U.growth_lower F hp
  obtain ⟨H⟩ := F.estimates
  intro M
  have h₀ := H.ha
  obtain ⟨τ,hτ,ht⟩ := exists_gt (max (0:ℝ) (M / H.a / c)) |>.imp fun τ h => max_lt_iff.mp h
  have hτ' : τ ∈ r '' D := by rw [U.range]; exact hτ.le
  obtain ⟨t,ht',rfl⟩ := hτ'
  refine ⟨t,ht',fun u => ?_⟩
  have hm := (div_lt_iff₀ h₀).mp ((div_lt_iff₀ hc).mp ht)
  have he : r t*c ≤ a (r t) := by linarith [h _ hτ.le,U.pos 0]
  exact hm.trans_le (mul_le_mul he (H.lower (z (r t)) ⟨r t,hτ.le,rfl⟩ u)
    h₀.le (U.pos _).le)

theorem infinite (F : NormalizedSolution hk p φ s z) (hp : (k : ℝ)+1 ≤ p) :
    D = Ici 0 := by
  have hp' : 2 ≤ p := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  obtain ⟨c,hc,h⟩ := U.growth_lower F hp'
  rcases U.domain with he | ⟨T,hT,rfl⟩
  · exact he
  let L := (Entropy.timeRate k p (a 0))⁻¹
  have hl : 0 < L := inv_pos.mpr (Real.rpow_pos_of_pos (U.pos _) _)
  have hd : DifferentiableOn ℝ r (interior (Ico 0 T)) :=
    fun t ht => (U.clock t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hu (t) (ht : t ∈ interior (Ico 0 T)) : deriv r t ≤ L := by
    have hr : 0 ≤ r t := U.maps (interior_subset ht)
    rw [(U.clock t (interior_subset ht)).deriv]
    unfold L Entropy.timeRate
    apply (inv_le_inv₀ (Real.rpow_pos_of_pos (U.pos _) _)
      (Real.rpow_pos_of_pos (U.pos _) _)).mpr
    exact Real.rpow_le_rpow (U.pos _).le
      ((le_add_of_nonneg_right (mul_nonneg hc.le hr)).trans (h _ hr)) (by linarith)
  have hh : L*T+1 ∈ r '' Ico 0 T := by rw [U.range]; exact show 0 ≤ L*T+1 by positivity
  obtain ⟨t,ht,he⟩ := hh
  have hy := (convex_Ico _ _).image_sub_le_mul_sub_of_deriv_le U.inverse_cont hd hu
    0 U.domain.initial t ht ht.1
  linarith [U.zero,mul_lt_mul_of_pos_left ht.2 hl]

end Unscale
end RadiiFlow
