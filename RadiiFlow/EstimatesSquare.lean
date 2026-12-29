module

public import RadiiFlow.Estimates

/-! # The great-circle computation in the first proof of Lemma 2.7 -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace RadiiFlow.Estimates

/-- At arc length s, x and y denote f'/f and f''/f. -/
structure CircleJet (f : ℝ → ℝ) (s x y : ℝ) : Prop where
  diff : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ f u
  first : HasDerivAt f (f s * x) s
  second : HasDerivAt (deriv f) (f s * y) s

variable {f g : ℝ → ℝ} {s x y u v p k : ℝ}

theorem CircleJet.mul (hf : CircleJet f s x y) (hg : CircleJet g s u v) :
    CircleJet (f*g) s (x+u) (y+2*x*u+v) := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hf.diff,hg.diff] with t ht ht'
    exact ht.mul ht'
  · convert hf.first.mul hg.first using 1
    simp only [Pi.mul_apply]
    ring
  · have h := (hf.second.mul hg.first).add (hf.first.mul hg.second)
    rw [hf.first.deriv,hg.first.deriv] at h
    have h' : HasDerivAt (deriv f * g + f * deriv g) ((f*g) s * (y+2*x*u+v)) s := by
      convert h using 1
      simp only [Pi.mul_apply]
      ring
    apply h'.congr_of_eventuallyEq
    filter_upwards [hf.diff,hg.diff] with t ht ht'
    exact deriv_mul ht ht'

theorem CircleJet.power (hf : CircleJet f s x y) (hf₀ : 0 < f s) (a : ℝ) :
    CircleJet (fun t => f t ^ a) s (a*x) (a*y + a*(a-1)*x^2) := by
  have hn := hf.first.continuousAt.eventually (lt_mem_nhds hf₀)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hf.diff,hn] with t ht ht'
    exact ht.rpow_const (Or.inl (ne_of_gt ht'))
  · convert hf.first.rpow_const (p:=a) (Or.inl hf₀.ne') using 1
    rw [Real.rpow_sub_one hf₀.ne']
    field_simp
  · have h := (hf.second.mul_const a).mul
      (hf.first.rpow_const (p:=a-1) (Or.inl hf₀.ne'))
    have h' : HasDerivAt ((fun t => deriv f t * a) * (fun t => f t ^ (a-1)))
        (f s ^ a * (a*y + a*(a-1)*x^2)) s := by
      convert h using 1
      rw [hf.first.deriv,Real.rpow_sub_one hf₀.ne' (a-1),Real.rpow_sub_one hf₀.ne' a]
      field_simp
    apply h'.congr_of_eventuallyEq
    filter_upwards [hf.diff,hn] with t ht ht'
    exact (ht.hasDerivAt.rpow_const (p:=a) (Or.inl (ne_of_gt ht'))).deriv

/-- The factor on the left is q times the relative spherical Hessian of φ^(1/q)
in the chosen unit direction. -/
theorem power_hessian {q : ℝ} (hq : 0 < q) (hf : CircleJet f s x y) (hf₀ : 0 < f s) :
    q * (1 + deriv (deriv (fun t => f t ^ (1 / q))) s / f s ^ (1 / q)) =
      q + y - (q - 1) / q * x ^ 2 := by
  rw [(hf.power hf₀ (1/q)).second.deriv]
  have hpos := Real.rpow_pos_of_pos hf₀ (1/q)
  field_simp
  ring

/-- The cross term is 2(2−p)xy. Hence the square on pp. 10–11 contains a minus. -/
theorem complete_square (hk : 0 < k) (hp : 2 ≤ p) (x y u v : ℝ) :
    (k+1) + (y + 2*x*((2-p)*u) + ((2-p)*v + (2-p)*(2-p-1)*u^2))
       - k/(k+1)*(x+(2-p)*u)^2 + (1-k)*(1+v) =
      (p+k-1 + y - (p+k-1-1)/(p+k-1)*x^2) - (p+k-3)*(1+v) +
      (p-2)/((k+1)*(p+k-1))*((p+k-1)*u-x)^2 := by
  have hq : 0 < p+k-1 := by linarith
  field_simp
  ring

/-- The Schwarz estimate following (2.2), in logarithmic derivatives. -/
theorem inverse_concavity_cross {J D : ℝ} (hk : 0 < k)
    (hinv : (k+1)/k * D^2 ≤ J) (E : ℝ) :
    -(k/(k+1)*E^2) ≤ 2*E*D+J := by
  have hs : 0 ≤ (k+1)/k * D^2 + 2*E*D + k/(k+1)*E^2 := by
    have hid : (k+1)/k * D^2 + 2*E*D + k/(k+1)*E^2 =
        ((k+1)*D+k*E)^2 / (k*(k+1)) := by
      field_simp
      ring
    rw [hid]
    positivity
  linarith only [hs,hinv]

def weight (p : ℝ) (φ h : ℝ → ℝ) := φ * (fun t => h t ^ (2-p))

/-- Lower bound obtained on a unit-speed great circle. The input J is the normalized
quadratic contraction of the derivatives of the radii, D = (log σₖ)'. -/
theorem great_circle_lower {J D c : ℝ} (hk : 0 < k) (hp : 2 ≤ p)
    (hf : CircleJet f s x y) (hg : CircleJet g s u v) (hf₀ : 0 < f s) (hg₀ : 0 < g s)
    (hinv : (k+1)/k * D^2 ≤ J)
    (hφ : c ≤ (p+k-1) * (1 +
      deriv (deriv (fun t => f t ^ (1 / (p+k-1)))) s / f s ^ (1 / (p+k-1)))) :
    c - (p+k-3)*(1+v) ≤
      (k+1) + deriv (deriv (weight p f g)) s / weight p f g s +
      2 * (deriv (weight p f g) s / weight p f g s) * D + J + (1-k)*(1+v) := by
  have hq : 0 < p+k-1 := by linarith
  rw [power_hessian hq hf hf₀] at hφ
  have hj := hf.mul (hg.power hg₀ (2-p))
  have hθ : 0 < weight p f g s := mul_pos hf₀ (Real.rpow_pos_of_pos hg₀ _)
  have he := hj.first.deriv
  have he' := hj.second.deriv
  change deriv (weight p f g) s = weight p f g s * _ at he
  change deriv (deriv (weight p f g)) s = weight p f g s * _ at he'
  rw [he,he',mul_div_cancel_left₀ _ hθ.ne',mul_div_cancel_left₀ _ hθ.ne']
  have hs := mul_nonneg (div_nonneg (sub_nonneg.mpr hp)
    (mul_pos (show 0 < k+1 by positivity) hq).le) (sq_nonneg ((p+k-1)*u-x))
  linarith only [complete_square hk hp x y u v,hs,hφ,
    inverse_concavity_cross hk hinv (x+(2-p)*u)]

end RadiiFlow.Estimates
