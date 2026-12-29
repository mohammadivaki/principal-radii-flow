module

public import RadiiFlow.EstimatesClassical

/-! # The multiplicity of the least principal radius in Lemma 2.7 -/

@[expose] public section
noncomputable section

open Metric Filter Topology
open Finset hiding diag
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Least

open Spherical.Newton GuanMa GuanMa.Parallel
variable {n : ℕ} (B : WeakLimit.Support (Ambient n) n)
    (u : Directions n) (i a : Fin n) {f : ℝ → ℝ}

def cluster := univ.filter (fun j => B.radii u j = B.radii u i)

theorem mem_cluster (j : Fin n) : j ∈ cluster B u i ↔ B.radii u j = B.radii u i := by
  simp [cluster]

theorem null_gradient (hf : ContDiffAt ℝ ∞ f 0) (h₀ : f 0 = B.radii u i)
    (hm : ∀ t p, f t ≤ B.radii (point B u a t) p) (j : Fin n) (hj : j ∈ cluster B u i) :
    covariant B u i a j = if i=j then deriv f 0 else 0 := by
  let d := covariant B u i a j - if i=j then deriv f 0 else 0
  let Q := second B u a i - twice f
  have he (v : ℝ) : 4*v*d ≤ Q := by
    have h := vary B u i a hf h₀ hm (Pi.single j v)
    rw [sum_eq_single j,Pi.single_eq_same,(mem_cluster B u i j).mp hj,sub_self,mul_zero,
      sub_zero,interchange B u a i j] at h
    · unfold d Q
      linarith only [h]
    · intro l _ hl
      simp [hl]
    · simp
  by_contra h
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  have hx := he ((Q+1)/d)
  rw [mul_assoc (4:ℝ), div_mul_cancel₀ _ hd] at hx
  linarith [he 0]

theorem gap_inequality (hf : ContDiffAt ℝ ∞ f 0) (h₀ : f 0 = B.radii u i)
    (hm : ∀ t p, f t ≤ B.radii (point B u a t) p) :
    2 * (∑ j ∈ (cluster B u i)ᶜ, (covariant B u i a j)^2/(B.radii u j-B.radii u i)) ≤
      second B u a i - twice f := by
  let v (j) := if j ∈ cluster B u i then 0 else
    covariant B u i a j / (B.radii u j-B.radii u i)
  apply le_trans _ (vary B u i a hf h₀ hm v)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [← sum_add_sum_compl (cluster B u i) (fun j =>
    2*v j*(covariant B u a i j - if i=j then deriv f 0 else 0) -
      (v j)^2*(B.radii u j-B.radii u i))]
  have hz : (∑ j ∈ cluster B u i,
    (2*v j*(covariant B u a i j - if i=j then deriv f 0 else 0) -
      (v j)^2*(B.radii u j-B.radii u i))) = 0 := by
    exact sum_eq_zero fun j hj => by simp [v,hj]
  rw [hz,zero_add]
  apply sum_le_sum
  intro j hj
  have h := mem_compl.mp hj
  have hn := mt (mem_cluster B u i j).mpr h
  have hi : i ≠ j := fun he => hn (he ▸ rfl)
  have hd : B.radii u j - B.radii u i ≠ 0 := sub_ne_zero.mpr hn
  rw [interchange B u a i j,ite_eq_right hi,show v j = _ from ite_eq_right h]
  apply le_of_eq
  field_simp
  ring

end RadiiFlow.Estimates.Least
