module

public import RadiiFlow.EstimatesComplete

/-! # The constant lower support for the least radius when k = 1

In Remark 2.8(4) one tests the largest reciprocal radius directly.
Equivalently we use a constant lower support for the least radius. Its
first two derivatives vanish. The commutator contributes 1 − r₁/σ₁
after division by σ₁. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Remark
open Estimates Estimates.Least Spherical.Newton Homotopy GuanMa GuanMa.Parallel Parabolic

variable {n : ℕ} (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) {z : ℝ → Spherical.Space n} {t p c : ℝ}
    {D : Set ℝ} {w : Spherical.Space n} {φ : Profile n}

def gapRow (a : Fin n) :=
  ∑ j ∈ (cluster B u i)ᶜ, (covariant B u i a j)^2/(B.radii u j-B.radii u i)

theorem radius_contraction (hn : 1 ≤ n) (hs : B.Strict)
    (hm : ∀ v j, B.radii u i ≤ B.radii v j) :
    2 * linearRatio 1 (B.radii u) (gapRow u B i) + 1 - B.radii u i / sigma 1 (B.radii u) ≤
      linearRatio 1 (B.radii u) (second B u i) := by
  let r := B.radii u
  have ha (a) : 2 * gapRow u B i a + r a - r i ≤ second B u i a := by
    have hg := gap_inequality B u i a (f:=fun _ => B.radii u i) contDiffAt_const rfl
      (fun t j => hm _ j)
    simp only [twice,deriv_const',sub_zero] at hg
    have hc := commutator B u i a
    change second B u i a - second B u a i = B.radii u a - B.radii u i at hc
    unfold r gapRow
    linarith only [hg,hc]
  have h := linearRatio_mono (k:=0) hn (hs u)
    (show (2:ℝ) • gapRow u B i + r - (fun _ => r i) ≤ second B u i from ha)
  have he : linearRatio 1 r (fun _ => r i) = r i / sigma 1 r := by
    rw [linearRatio,← coeff_sum 0]
    simp [coeff_zero,sigma,div_div_eq_mul_div]
    ring
  have hlin (v w q : Fin n → ℝ) :
      linearRatio 1 r (v+w-q) = linearRatio 1 r v + linearRatio 1 r w - linearRatio 1 r q := by
    simp only [linearRatio,map_add,map_sub,add_div,sub_div]
  change linearRatio 1 r _ ≤ _ at h
  rw [hlin,linearRatio_mul,normalized_euler (k:=0) hn (hs u),he] at h
  simpa only [Nat.zero_add,Nat.cast_one] using h

theorem radius_quadratic (hn : 1 ≤ n) (hs : B.Strict)
    (hm : ∀ v j, B.radii u i ≤ B.radii v j) :
    (1+1:ℝ)/1 * densityFirst 1 (B.radii u) (covariant B u i)^2 ≤
      2 * linearRatio 1 (B.radii u) (gapRow u B i) +
        densitySecond 1 (B.radii u) (covariant B u i) := by
  have hz (a) (j) (hj : j ∈ cluster B u i) : covariant B u i a j = 0 := by
    have h := null_gradient B u i a (f:=fun _ => B.radii u i) contDiffAt_const rfl
      (fun _ l => hm _ l) j hj
    simpa using h
  have hi := (mem_cluster B u i i).mpr rfl
  have hw (a) : 0 ≤ weights 1 (B.radii u) a := by
    apply linearRatio_nonneg (k:=0) hn (hs u)
    intro b
    by_cases he : b = a <;> simp [he]
  have hg (j) (hj : j ∉ cluster B u i) : B.radii u i < B.radii u j :=
    lt_of_le_of_ne (hm _ _) (Ne.symm (mt (mem_cluster B u i j).mpr hj))
  have hR := remainder_nonneg (l:=0) (w:=covariant B u i) hi (hs u i) one_pos
    (fun a => by rw [hz _ _ hi, mul_zero]; rfl) (fun a j hj _ => hz a j hj) hg hw
  have he : linearRatio 1 (B.radii u) (gapRow u B i) =
      lowerSupportTerms (cluster B u i) i (B.radii u) 0 (weights 1 (B.radii u))
        (covariant B u i) 1 := by
    rw [linearRatio,derivative_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [weights,linearRatio,div_mul_eq_mul_div,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
      zero_div,add_zero]
    rfl
  rw [he,split_remainder]
  have hq := eq_2_2_sigma (k:=1) one_pos hn (hs u) (symmetric B u i)
  simpa only [Nat.cast_one] using hq.trans (le_add_of_nonneg_left (mul_nonneg zero_le_two hR))

theorem radius_reaction (hn : 1 ≤ n) (hp : 2 ≤ p) (f : Spherical.Space n)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hcond : ∀ x, c ≤ rootCoefficient p f x)
    (hs : B.Strict) (hb : B.s = Spatial.extSupport (z t))
    (hσ : ∀ v, sigma 1 (B.radii v) = dens 1 z t v)
    (hz : HasDerivAt z w t)
    (hf : NormalizedOn 1 p (Spherical.Space.S n f) D (supp z) (dens 1 z))
    (ht : t ∈ interior D) (hm : ∀ v j, B.radii u i ≤ B.radii v j)
    (hd : directionalRadius w (principalAxis u B i) ≤ 0) :
    let V := speed p (Spherical.Space.S n f u) (supp z t u) (dens 1 z t u)
    let E := eta (Spherical.Space.S n f) (supp z t) (dens 1 z t)
    V * c ≤ ((p-2)*(V/supp z t u) + E + V/dens 1 z t u) * B.radii u i := by
  let x := principalAxis u B i
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hh := B.positive u
  have h₀ : 0 < supportLine B u i 0 := (support_zero B u i).symm ▸ hh
  have hc : ∀ y, c ≤ rootCoefficient (p+1-1) f y := by simpa using hcond
  have ha := great_circle_lower (k:=1) one_pos hp (restriction_jet _ x hφ)
    (support_jet B u i) (hφ _) h₀ (radius_quadratic u B i hn hs hm) (hc x)
  rw [velocity_radius (l:=0) u B i hz hf ht hb,
    speed_second u B i 1 p f hφ hn hs hb hσ] at hd
  have hu := radius_contraction u B i hn hs hm
  rw [hσ] at hu
  let V := speed p (Spherical.Space.S n f u) (supp z t u) (dens 1 z t u)
  have hv : 0 < V := mul_pos
    (mul_pos (hφ _) (Real.rpow_pos_of_pos ((hf _ (interior_subset ht)).2 u).1 _))
    ((hf _ (interior_subset ht)).1.pos hn _)
  have h₁ := mul_le_mul_of_nonneg_left ha hv.le
  have h₂ := mul_le_mul_of_nonneg_left hu hv.le
  rw [he] at h₁
  dsimp only [V,x,thetaLine,twice] at h₁ h₂ hd ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ hd ⊢
  linarith only [h₁,h₂,hd]

end RadiiFlow.Remark
