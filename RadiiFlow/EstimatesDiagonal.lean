module

public import RadiiFlow.EstimatesRate
public import RadiiFlow.EstimatesSupport

/-! # The principal frame in Lemma 2.5 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace

namespace RadiiFlow.Estimates

variable {n k : ℕ} {p a b C T V : ℝ} {φ : Profile n} {H S : ℝ → Profile n}
variable {r v w : Fin n → ℝ} {g : ℝ × Sphere n → ℝ}

theorem linearRatio_mono (hk : k+1 ≤ n) (hr : ∀ i, 0 < r i) (hw : v ≤ w) :
    linearRatio (k+1) r v ≤ linearRatio (k+1) r w :=
  div_le_div_of_nonneg_right (derivative_mono hk hr hw) (pk_pos hk hr).le

theorem linearRatio_nonneg (hk : k+1 ≤ n) (hr : ∀ i, 0 < r i) (hw : 0 ≤ w) :
    0 ≤ linearRatio (k+1) r w := by
  simpa only [linearRatio,map_zero,zero_div] using linearRatio_mono hk hr hw

theorem diagonal_le (hk : k+1 ≤ n) (hr : ∀ i, 0 < r i) (i : Fin n) :
    linearRatio (k+1) r (Pi.single i 1) * (r i)^2 ≤
      linearRatio (k+1) r (fun j => (r j)^2) := by
  have he : (r i)^2 • (Pi.single i 1 : Fin n → ℝ) ≤ fun j => (r j)^2 := by
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj,sq_nonneg]
  have h := linearRatio_mono hk hr he
  rw [linearRatio,map_smul,smul_eq_mul,mul_div_assoc,mul_comm] at h
  exact h

theorem gradient_endpoint {h f s : ℝ} (hh : 0 < h) (hf : a ≤ f) (ha : 0 < a)
    (hr : ∀ i, 0 < r i) (hkn : k ≤ n) (hσ : s = sigma k (fun i => h*r i))
    (hq : rate ((k:ℝ)+1) f h s ≤ C) : sigma k r ≤ C/a := by
  have hs : rate ((k:ℝ)+1) f h s = f * sigma k r := by
    rw [hσ,sigma_scale,rate,show 1-((k:ℝ)+1) = -(k:ℝ) by ring,
      Real.rpow_neg hh.le,Real.rpow_natCast,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ hh.ne')]
  rw [hs] at hq
  rw [le_div_iff₀ ha,mul_comm]
  exact (mul_le_mul_of_nonneg_right hf (sigma_pos hkn hr).le).trans hq

/-- At contact, a = r/h is diagonal and its entry in the gradient direction
is 1 + |∇ log h|². The diagonal entries w of the Hessian of ρ² − Ah²
are computed along the principal great circles. -/
def GradientContact (j : ℕ) (p : ℝ) (φ : Profile n) (H S : ℝ → Profile n)
    (g : ℝ × Sphere n → ℝ) (t : ℝ) (u : Sphere n) : Prop :=
  let q := rateOn p φ H S (t,u)
  let G := gradientTest (Function.uncurry H) g (1+g (t,u)^2)
  ∃ (r w : Fin n → ℝ) (i : Fin n) (d B : ℝ),
    (∀ l, 0 < r l) ∧ r i = 1+g (t,u)^2 ∧ S t u = sigma j (fun l => H t u * r l) ∧
    (∃ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
      HasDerivAt (fun s => Real.log (φ (Homotopy.circle u v ho s))) B 0) ∧
    (∀ l, ∃ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
      Homotopy.HasRadius u v ho (fun z => G (t,z)) (w l)) ∧
    Dt G t u d ∧ d = q * linearRatio j r w + (2 * H t u ^ 2 * q) *
      gradientReaction j p (g (t,u)) B (linearRatio j r (Pi.single i 1))
        (linearRatio j r 1) (linearRatio j r (fun l => (r l)^2))

theorem gradient_hessian {u : Sphere n} {t : ℝ} (hv : ∀ z, 0 ≤ g (t,z))
    (hm : MaxAt g t u)
    (hw : ∀ l, ∃ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
      Homotopy.HasRadius u v ho (fun z =>
        gradientTest (Function.uncurry H) g (1+g (t,u)^2) (t,z)) (w l)) : w ≤ 0 := by
  let G := gradientTest (Function.uncurry H) g (1+g (t,u)^2)
  have he : G (t,u) = 0 := by simp [G,gradientTest]
  have hg (z) : G (t,z) - 0 ≤ G (t,u) - 0 := by
    rw [he,sub_zero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr (add_le_add_right (pow_le_pow_left₀ (hv z) (hm z) 2) _))
  intro l
  obtain ⟨v,ho,hr⟩ := hw l
  have h : w l ≤ 0 + (G (t,u) - 0) := radius_difference hr (radius_constant 0) hg
  rw [he,sub_zero,add_zero] at h
  exact h

def gradientBound (k p C b V : ℝ) :=
  max 1 (max V ((2*k+b)/(if p = k+1 then k/C^(1/k) else p-k-1)))

/-- Lemma 2.5 from the diagonal form of the evolution of ρ² − Ah².
At p = k+1 the bound C for φ h^(1-p) σₖ comes from Lemma 2.4. -/
theorem lemma_2_5_normalized (hk : k+1 ≤ n) (hp : ((k+1:ℕ):ℝ) + 1 ≤ p)
    (ha : 0 < a) (hφ : ∀ u, a ≤ φ u) (hB : LogGradient φ b)
    (F : NormalizedOn (k+1) p φ (Icc 0 T) H S)
    (hC : 0 < C) (hQ : ∀ z ∈ slab (Sphere n) T, rateOn p φ H S z ≤ C)
    (hv : ∀ z ∈ slab (Sphere n) T, 0 ≤ g z) (hc : ContinuousOn g (slab (Sphere n) T))
    (h₀ : ∀ x, g (0,x) ≤ V)
    (he : ∀ t ∈ Ioc 0 T, ∀ u, MaxAt g t u → 1 < g (t,u) →
      GradientContact (k+1) p φ H S g t u) :
    ∀ z ∈ slab (Sphere n) T, g z ≤ gradientBound (k+1:ℕ) p (C/a) b V := by
  apply lemma_2_5 (h:=Function.uncurry H) (by positivity) hp (div_pos hC ha) hv hc h₀
  intro t ht u hm hu
  obtain ⟨r,w,i,d,B,hr,hi,hσ,⟨v,ho,hD⟩,hw,hd,hde⟩ := he t ht u hm hu
  obtain ⟨B',hD',hB'⟩ := hB u v ho
  have hB₀ : B ≤ b := by rw [hD.unique hD']; exact (le_abs_self _).trans hB'
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  have hh := ((F t ht').2 u).1
  have hq : 0 < rateOn p φ H S (t,u) := mul_pos
    (mul_pos (ha.trans_le (hφ u)) (Real.rpow_pos_of_pos hh _)) ((F t ht').1.pos hk u)
  have hw₀ := gradient_hessian (H:=H) (fun z => hv (t,z) ⟨ht',mem_univ _⟩) hm hw
  have hL : linearRatio (k+1) r w ≤ 0 := by
    simpa only [linearRatio,map_zero,zero_div] using linearRatio_mono hk hr hw₀
  have hS : 0 ≤ (Pi.single i 1 : Fin n → ℝ) := by
    intro l
    by_cases h : l = i <;> simp [h]
  refine ⟨_,_,_,_,_,_,_,sigma (k+1) r,hd,hde,
    mul_nonpos_of_nonneg_of_nonpos hq.le hL,by positivity,hB₀,
    linearRatio_nonneg hk hr hS,?_,linearRatio_nonneg hk hr zero_le_one,
    sigma_pos hk hr,trace_bound (by omega) hk hr,?_⟩
  · rw [← hi]
    exact diagonal_le hk hr i
  · intro hp'
    have h := hQ (t,u) ⟨ht',mem_univ _⟩
    rw [hp'] at h
    exact gradient_endpoint hh (hφ u) ha hr hk hσ h

end RadiiFlow.Estimates
