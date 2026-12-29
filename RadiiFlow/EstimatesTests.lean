module

public import RadiiFlow.EstimatesLower
public import RadiiFlow.EstimatesUpper
public import RadiiFlow.EstimatesDiagonal

/-! # The spatial tests for Lemmas 2.9 and 2.10 -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace RadiiFlow.Estimates

variable {X : Type*} {n k : ℕ} {p t ε A h η G : ℝ} {x : X} {r : Fin n → ℝ}
variable {V R₂ S : ℝ × X → ℝ} {c : Fin n → ℝ → X}

/-- Directional derivatives in a principal frame. The curves are the principal
great circles through x. -/
def DirectionsAt (c : Fin n → ℝ → X) (x : X) (f : X → ℝ) (v w : Fin n → ℝ) : Prop :=
  ∀ i, c i 0 = x ∧ ∃ d : ℝ → ℝ, d 0 = v i ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun a => f (c i a)) (d s) s) ∧ HasDerivAt d (w i) 0

theorem DirectionsAt.contact {f g : X → ℝ} {u U v W : Fin n → ℝ} {a b : ℝ}
    (hf : DirectionsAt c x f u U) (hg : DirectionsAt c x g v W)
    (hm : ∀ y, a*f x - b*g x ≤ a*f y - b*g y) (i : Fin n) :
    a*u i = b*v i ∧ b*W i ≤ a*U i := by
  obtain ⟨he,d,hd,hd',hd''⟩ := hf i
  obtain ⟨_,e,he₁,he',he''⟩ := hg i
  let F (s) := a*f (c i s) - b*g (c i s)
  let D (s) := a*d s - b*e s
  have hmin (s) : F 0 ≤ F s := by unfold F; rw [he]; exact hm _
  have hder : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt F (D s) s := by
    filter_upwards [hd',he'] with s hs hs'
    exact (hs.const_mul a).sub (hs'.const_mul b)
  have hzero := (show IsLocalMin F 0 from Eventually.of_forall hmin).hasDerivAt_eq_zero
    hder.self_of_nhds
  rw [show D 0 = a*u i - b*v i by simp [D,hd,he₁],sub_eq_zero] at hzero
  exact ⟨hzero,sub_nonneg.mp (ChristoffelMinkowski.WeakLimit.second_nonneg hmin hder
    ((hd''.const_mul a).sub (he''.const_mul b)))⟩

theorem linearRatio_mul (j : ℕ) (r w : Fin n → ℝ) (a : ℝ) :
    linearRatio j r (a • w) = a * linearRatio j r w := by
  rw [linearRatio,linearRatio,map_smul,smul_eq_mul,mul_div_assoc]

/-- At a maximum of χ = S/(1−ερ²/2), the first derivatives give (2.7).
The second derivatives give the sign needed to eliminate the two diffusion terms. -/
theorem eq_2_7 {g u U W : Fin n → ℝ}
    (hS : DirectionsAt c x (fun y => S (t,y)) u U)
    (hR : DirectionsAt c x (fun y => R₂ (t,y)/2) (fun i => r i*g i) W)
    (hD : ∀ y, 0 < 1 - ε*R₂ (t,y)/2)
    (hm : MaxAt (upperTest ε S R₂) t x) :
    (∀ i, u i = -(upperTest ε S R₂ (t,x)*ε*r i*g i)) ∧
    U ≤ (-(upperTest ε S R₂ (t,x)*ε)) • W := by
  let m := upperTest ε S R₂ (t,x)
  have hc (y) : -(m*ε)*(R₂ (t,x)/2) - 1*S (t,x) ≤ -(m*ε)*(R₂ (t,y)/2) - 1*S (t,y) := by
    have hu : S (t,y) ≤ m*(1-ε*R₂ (t,y)/2) := (div_le_iff₀ (hD y)).mp (hm y)
    have he : m*(1-ε*R₂ (t,x)/2) = S (t,x) := div_mul_cancel₀ _ (hD x).ne'
    linarith only [hu, he]
  have hi := hR.contact hS hc
  constructor
  · intro i
    change u i = -(m*ε*r i*g i)
    linarith only [(hi i).1]
  · intro i
    exact (one_mul _).symm.le.trans (hi i).2

/-- Equations (2.6) and (2.7) from the evolutions of S and ρ²/2. -/
theorem eq_2_6 {g u U W : Fin n → ℝ}
    (hk : k+1 ≤ n) (hr : ∀ i, 0 < r i) (hh : 0 < h) (hε : 0 < ε)
    (hq : 0 < S (t,x))
    (hS : DirectionsAt c x (fun y => S (t,y)) u U)
    (hR : DirectionsAt c x (fun y => R₂ (t,y)/2) (fun i => r i*g i) W)
    (hD : ∀ y, 0 < 1 - ε*R₂ (t,y)/2)
    (hm : MaxAt (upperTest ε S R₂) t x)
    (hdS : Dt S t x
      (h*S (t,x)*linearRatio (k+1) r U +
        2*S (t,x)*linearRatio (k+1) r (fun i => u i*g i) +
        reaction (k+1:ℕ) p η (S (t,x))))
    (hdR : HasDerivWithinAt (fun s => R₂ (s,x)/2)
      (h*S (t,x)*linearRatio (k+1) r W +
        (((k+1:ℕ):ℝ)+1)*h^2*S (t,x) - η*R₂ (t,x) + h*S (t,x)*G -
        h*S (t,x)*linearRatio (k+1) r (fun i => (r i)^2)) (Iio t) t) :
    ∃ d drift, Dt (upperTest ε S R₂) t x d ∧ drift ≤ 0 ∧
      d ≤ upperReaction (k+1:ℕ) p ε (S (t,x)) (1-ε*R₂ (t,x)/2) η (R₂ (t,x)) h G
        (linearRatio (k+1) r (fun i => (r i)^2)) drift := by
  obtain ⟨he,hle⟩ := eq_2_7 hS hR hD hm
  let m := upperTest ε S R₂ (t,x)
  have hm' : 0 < m := div_pos hq (hD x)
  have hgrad : (fun i => u i*g i) ≤ (0 : Fin n → ℝ) := by
    intro i
    change u i*g i ≤ (0:ℝ)
    rw [he]
    change -(m*ε*r i*g i)*g i ≤ (0:ℝ)
    rw [show -(m*ε*r i*g i)*g i = -(m*ε*r i*(g i)^2) by ring]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg hm'.le hε.le) (hr i).le) (sq_nonneg _))
  have hs : linearRatio (k+1) r (fun i => u i*g i) ≤ 0 := by
    simpa only [linearRatio,map_zero,zero_div] using linearRatio_mono hk hr hgrad
  have hl := linearRatio_mono hk hr hle
  rw [linearRatio_mul] at hl
  have hd := (hdR.const_mul ε).const_sub 1
  have hd' := show 0 < 1 - ε*(R₂ (t,x)/2) by rw [← mul_div_assoc]; exact hD _
  unfold Dt at hdS
  have hdQ := hdS.div hd hd'.ne'
  simp only [← mul_div_assoc] at hdQ
  refine ⟨_,_,hdQ,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*S (t,x) by positivity) hs,?_⟩
  unfold upperReaction reaction
  unfold upperTest at hl
  have h₀ := hD x
  generalize 1 - ε*R₂ (t,x)/2 = D at hl h₀ ⊢
  field_simp at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl hh.le]

theorem DirectionsAt.log {f : X → ℝ} {u U : Fin n → ℝ}
    (hf : DirectionsAt c x f u U) (hp : 0 < f x) :
    DirectionsAt c x (fun y => Real.log (f y)) (fun i => u i / f x)
      (fun i => U i / f x - (u i / f x)^2) := by
  intro i
  obtain ⟨he,d,hd,hd',hd''⟩ := hf i
  have hp' : f (c i 0) ≠ 0 := by rw [he]; exact hp.ne'
  have hc := hd'.self_of_nhds.continuousAt.eventually_ne hp'
  refine ⟨he,fun s => d s / f (c i s),by simp only [he,hd],?_,?_⟩
  · filter_upwards [hd',hc] with t ht ht'
    exact ht.log ht'
  · apply (hd''.div hd'.self_of_nhds hp').congr_deriv
    rw [he,hd]
    field_simp

/-- At the minimum of log V − Aρ²/2, the positive square in the evolution
of log V gives A V ∇ᵢᵢ(ρ²/2) ≤ ∇ᵢᵢV in each principal direction. -/
theorem lower_contact {u g U W : Fin n → ℝ}
    (hk : k+1 ≤ n) (hr : ∀ i, 0 < r i) (hh : 0 < h) (hA : 0 < A)
    (hq : 0 < V (t,x))
    (hV : DirectionsAt c x (fun y => V (t,y)) u U)
    (hR : DirectionsAt c x (fun y => R₂ (t,y)/2) g W)
    (hm : MinAt (lowerTest A V R₂) t x)
    (hdV : Dt V t x
      (V (t,x)*linearRatio (k+1) r U + (2-p)*V (t,x)^2/h +
        V (t,x)^2*linearRatio (k+1) r 1 - (2+((k+1:ℕ):ℝ)-p)*η*V (t,x)))
    (hdR : HasDerivWithinAt (fun s => R₂ (s,x)/2)
      (V (t,x)*linearRatio (k+1) r W +
        (((k+1:ℕ):ℝ)+1)*h*V (t,x) - η*R₂ (t,x) + V (t,x)*G -
        V (t,x)*linearRatio (k+1) r (fun i => (r i)^2)) (Iio t) t) :
    ∃ d N, Dt (lowerTest A V R₂) t x d ∧ 0 ≤ N ∧
      d = lowerReaction p (k+1:ℕ) A h η (V (t,x)) (R₂ (t,x)) N G := by
  have hc (y) : 1*Real.log (V (t,x)) - A*(R₂ (t,x)/2) ≤
      1*Real.log (V (t,y)) - A*(R₂ (t,y)/2) := by
    simpa only [one_mul,← mul_div_assoc,lowerTest] using hm y
  have hi := (hV.log hq).contact hR hc
  have hw : (A*V (t,x)) • W ≤ U := by
    intro i
    have h₁ := (hi i).2
    rw [one_mul] at h₁
    have h₂ := (le_div_iff₀ hq).mp (h₁.trans (sub_le_self _ (sq_nonneg _)))
    change A*V (t,x)*W i ≤ U i
    linarith only [h₂]
  have hl := linearRatio_mono hk hr hw
  rw [linearRatio_mul] at hl
  have h₁ := linearRatio_nonneg hk hr (zero_le_one : (0 : Fin n → ℝ) ≤ 1)
  have h₂ := linearRatio_nonneg hk hr (show 0 ≤ fun i => (r i)^2 from fun _ => sq_nonneg _)
  unfold Dt at hdV
  have hd := (hdV.log hq.ne').sub (hdR.const_mul A)
  simp only [← mul_div_assoc] at hd
  refine ⟨_,(linearRatio (k+1) r U - A*V (t,x)*linearRatio (k+1) r W) +
    V (t,x)*linearRatio (k+1) r 1 + A*V (t,x)*linearRatio (k+1) r (fun i => (r i)^2),
    hd,add_nonneg (add_nonneg (sub_nonneg.mpr hl) (mul_nonneg hq.le h₁))
      (mul_nonneg (mul_nonneg hA.le hq.le) h₂),?_⟩
  unfold lowerReaction
  field_simp
  ring

end RadiiFlow.Estimates
