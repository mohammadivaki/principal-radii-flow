module

public import RadiiFlow.EstimatesMultiplicity

/-! # The constant lower support and the radius tensor -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.Least

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel
variable {n : ℕ} (B : WeakLimit.Support (Ambient n) n)
    (u : Directions n) (i a : Fin n) {ξ : ℝ}

def supportLine (s : ℝ) := B.s (point B u a s).val

@[simp] theorem support_zero : supportLine B u a 0 = B.s u.val := by simp [supportLine]

theorem support_smooth : ContDiffAt ℝ ∞ (supportLine B u a) 0 := by
  apply (B.smooth (point B u a 0)).comp (f:=fun s => (point B u a s).val) 0
  simp only [point,circle]
  fun_prop

theorem support_jet :
    CircleJet (supportLine B u a) 0 (deriv (supportLine B u a) 0 / B.s u.val)
      (B.radii u a / B.s u.val - 1) := by
  have hc := (support_smooth B u a).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have he := component_radius B B.smooth u a
  rw [Parabolic.component_at_principal] at he
  obtain ⟨d,hd,hd'⟩ := he
  have he' : deriv (supportLine B u a) =ᶠ[𝓝 (0:ℝ)] d :=
    hd.mono fun _ hx => hx.deriv
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hc.eventually (by simp)] with s hs
    exact hs.differentiableAt one_ne_zero
  · rw [support_zero,mul_div_cancel₀ _ (B.positive u).ne']
    exact (hc.differentiableAt one_ne_zero).hasDerivAt
  · rw [support_zero,mul_sub,mul_div_cancel₀ _ (B.positive u).ne',mul_one]
    exact hd'.congr_of_eventuallyEq he'

def barrier (ξ : ℝ) (s : ℝ) := ξ / supportLine B u a s

theorem barrier_smooth (ξ : ℝ) : ContDiffAt ℝ ∞ (barrier B u a ξ) 0 :=
  contDiffAt_const.div (support_smooth B u a) (by rw [support_zero]; exact (B.positive u).ne')

theorem barrier_jet (hx : ξ = B.s u.val * B.radii u i) :
    barrier B u a ξ 0 = B.radii u i ∧
    deriv (barrier B u a ξ) 0 = -B.radii u i * (deriv (supportLine B u a) 0 / B.s u.val) ∧
    twice (barrier B u a ξ) = B.radii u i *
      (1-B.radii u a / B.s u.val + 2 * (deriv (supportLine B u a) 0 / B.s u.val)^2) := by
  have hp : 0 < supportLine B u a 0 := by rw [support_zero]; exact B.positive u
  have ht := (support_jet B u a).power hp (-1)
  have he : barrier B u a ξ = fun s => ξ * (supportLine B u a s ^ (-1:ℝ)) := by
    funext s
    rw [barrier,Real.rpow_neg_one,div_eq_mul_inv]
  have hv : barrier B u a ξ 0 = B.radii u i := by
    rw [barrier,support_zero,hx,mul_div_cancel_left₀ _ (B.positive u).ne']
  have hq : ξ * supportLine B u a 0 ^ (-1:ℝ) = B.radii u i := (congrFun he 0).symm.trans hv
  refine ⟨hv,?_,?_⟩
  · rw [he,(ht.first.const_mul ξ).deriv,← mul_assoc,hq]
    ring
  · have hd : deriv (barrier B u a ξ) =ᶠ[𝓝 (0:ℝ)]
        fun s => ξ * deriv (fun s => supportLine B u a s ^ (-1:ℝ)) s := by
      rw [he]
      filter_upwards [ht.diff] with s hs
      exact (hs.hasDerivAt.const_mul ξ).deriv
    rw [twice,hd.deriv_eq,(ht.second.const_mul ξ).deriv,← mul_assoc,
      hq]
    ring

def gradientLoss := B.s u.val * covariant B u i a i

def row := (∑ j ∈ (cluster B u i)ᶜ, (covariant B u i a j)^2/(B.radii u j-B.radii u i)) +
    (gradientLoss B u i a)^2 / (B.radii u i * B.s u.val ^ 2)

theorem row_bound (hs : B.Strict) (hx : ξ = B.s u.val * B.radii u i)
    (hm : ∀ t j, barrier B u a ξ t ≤ B.radii (point B u a t) j) :
    2 * row B u i a + (1 - B.radii u i / B.s u.val) * B.radii u a ≤ second B u i a := by
  obtain ⟨hf,hd,hdd⟩ := barrier_jet B u i a hx
  have he := null_gradient B u i a (barrier_smooth B u a ξ) hf hm i
    ((mem_cluster B u i i).mpr rfl)
  rw [ite_eq_left rfl,hd] at he
  have h := gap_inequality B u i a (barrier_smooth B u a ξ) hf hm
  have hc := commutator B u i a
  change second B u i a - second B u a i = _ at hc
  rw [hdd] at h
  have hg : (gradientLoss B u i a)^2 / (B.radii u i * B.s u.val ^ 2) =
      B.radii u i * (deriv (supportLine B u a) 0 / B.s u.val)^2 := by
    have hh := B.positive u
    have hr := hs u i
    rw [gradientLoss,he]
    field_simp
  rw [row,hg]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [hc,h]

theorem contraction_bound {k : ℕ} (hk : k+1 ≤ n) (hs : B.Strict)
    (hx : ξ = B.s u.val * B.radii u i)
    (hm : ∀ a t j, barrier B u a ξ t ≤ B.radii (point B u a t) j) :
    2 * lowerSupportTerms (cluster B u i) i (B.radii u) (gradientLoss B u i)
      (weights (k+1) (B.radii u)) (covariant B u i) (B.s u.val) +
      (1-B.radii u i/B.s u.val) * ((k+1:ℕ):ℝ) ≤
      linearRatio (k+1) (B.radii u) (second B u i) := by
  let r := B.radii u
  let c := 1-r i/B.s u.val
  have h := linearRatio_mono hk (hs u)
    (show (2:ℝ) • row B u i + c • r ≤ second B u i from
      fun a => row_bound B u i a hs hx (hm a))
  have hlin (v w : Fin n → ℝ) :
      linearRatio (k+1) r (v+w) = linearRatio (k+1) r v + linearRatio (k+1) r w := by
    simp only [linearRatio,map_add,add_div]
  rw [hlin,linearRatio_mul,linearRatio_mul,normalized_euler hk (hs u)] at h
  have he : linearRatio (k+1) (B.radii u) (row B u i) =
      lowerSupportTerms (cluster B u i) i (B.radii u) (gradientLoss B u i)
        (weights (k+1) (B.radii u)) (covariant B u i) (B.s u.val) := by
    rw [linearRatio,derivative_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weights,linearRatio,div_mul_eq_mul_div]
    rfl
  rw [he] at h
  exact h

end RadiiFlow.Estimates.Least
