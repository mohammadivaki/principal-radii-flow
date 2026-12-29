module

public import RadiiFlow.EstimatesNewton
public import RadiiFlow.EstimatesGradient
public import ChristoffelMinkowski.NewtonRecursion

/-! # Evolution of the quotient in (2.1)

We keep the principal frame fixed while differentiating the matrix of radii.
The signs of the spatial terms follow by second differentiation of the
difference between the speed and a multiple of the support function.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace

namespace RadiiFlow.Estimates

variable {n k : ℕ} {p a b t T : ℝ} {φ : Profile n} {H S : ℝ → Profile n}
variable {r v w : Fin n → ℝ}

theorem derivative_mono (hk : k + 1 ≤ n) (hr : ∀ i, 0 < r i) (hw : v ≤ w) :
    fderiv ℝ (pk (k + 1)) r v ≤ fderiv ℝ (pk (k + 1)) r w := by
  rw [← Newton.coeff_sum, ← Newton.coeff_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) ?_
  exact (NewtonInequality.P_pos (by simp; omega) hr).le

theorem radial_derivative (k : ℕ) (r : Fin n → ℝ) (c : ℝ) :
    fderiv ℝ (pk (k+1)) r (c • r) / (n.choose (k+1) : ℝ) =
    c * ((k:ℝ) + 1) * sigma (k+1) r := by
  have he : fderiv ℝ (pk (k+1)) r r = ((k:ℝ) + 1) * pk (k+1) r := by
    rw [← Newton.coeff_sum]
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      (NewtonInequality.sum_marked Finset.univ k r).symm
  rw [map_smul, smul_eq_mul, he, sigma, mul_assoc, mul_div_assoc, mul_div_assoc]

/-- At time t, M(s) represents the radii matrix at t+s in the frame principal
at t. The diagonal of its time derivative is obtained by differentiating
the support function in (1.4) twice along each principal great circle. -/
def RadiiEvolution (k : ℕ) (p : ℝ) (φ : Profile n) (H S : ℝ → Profile n)
    (t : ℝ) (u : Sphere n) : Prop :=
  ∃ (r : Fin n → ℝ) (M : ℝ → Newton.Mat n) (D : Newton.Mat n),
    (∀ i, 0 < r i) ∧ M 0 = Newton.diag r ∧
    (∀ i j, HasDerivAt (fun s => M s i j) (D i j) 0) ∧
    (∀ᶠ s in 𝓝 t, S s u =
      Newton.scalar k (Newton.tensor k (M (s-t))) (M (s-t)) / (n.choose (k+1) : ℝ)) ∧
    ∀ i, ∃ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
      Homotopy.HasRadius u v ho (H t) (r i) ∧
      Homotopy.HasRadius u v ho (fun z => speed p (φ z) (H t z) (S t z))
        (D i i + eta φ (H t) (S t) * r i)

theorem density_variation {u : Sphere n} (j : RadiiEvolution k p φ H S t u) :
    ∃ (r w : Fin n → ℝ), (∀ i, 0 < r i) ∧ S t u = sigma (k+1) r ∧
      HasDerivAt (fun s => S s u)
        (fderiv ℝ (pk (k+1)) r w / (n.choose (k+1) : ℝ)) t ∧
      ∀ i, ∃ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
        Homotopy.HasRadius u v ho (H t) (r i) ∧
        Homotopy.HasRadius u v ho (fun z => speed p (φ z) (H t z) (S t z))
          (w i + eta φ (H t) (S t) * r i) := by
  obtain ⟨r,M,D,hr,hM,hD,he,hv⟩ := j
  refine ⟨r,Newton.diagonal D,hr,?_,?_,hv⟩
  · simpa only [sub_self,hM,Newton.tensor_diag,Newton.scalar_diag,sigma] using he.self_of_nhds
  · have hh := (Newton.scalar_deriv hM hD k (Newton.tensor_deriv hM hD k)).div_const
      (n.choose (k+1) : ℝ)
    have hd := (hasDerivAt_id' t).sub_const t
    exact ((hh.comp_of_eq t hd (sub_self t).symm).congr_deriv (mul_one _)).congr_of_eventuallyEq he

def rateOn (p : ℝ) (φ : Profile n) (H S : ℝ → Profile n) (z : ℝ × Sphere n) : ℝ :=
  rate p (φ z.2) (H z.1 z.2) (S z.1 z.2)

theorem rate_derivative {h s : ℝ → ℝ} {f E d K : ℝ} (hh : 0 < h t)
    (hd : HasDerivWithinAt h (speed p f (h t) (s t) - h t * E) (Iio t) t)
    (hs : HasDerivAt s d t) :
    HasDerivWithinAt (fun x => rate p f (h x) (s x))
      (f * h t ^ (1-p) * (d - (rate p f (h t) (s t) - E) * K * s t) +
        reaction K p E (rate p f (h t) (s t))) (Iio t) t := by
  apply (((hd.rpow_const (p:=1-p) (Or.inl hh.ne')).const_mul f).mul
    hs.hasDerivWithinAt).congr_deriv
  rw [speed_eq _ _ _ hh,Real.rpow_sub_one hh.ne']
  unfold rate reaction
  field_simp
  ring

/-- Lemma 2.4 for (1.4) using the first variation of σₖ. -/
theorem lemma_2_4_of_variation (hk : k+1 ≤ n) (hp : ((k:ℝ)+1) + 1 ≤ p)
    (hφ : ∀ u, 0 < φ u) (F : NormalizedOn (k+1) p φ (Icc 0 T) H S)
    (hc : ContinuousOn (rateOn p φ H S) (slab (Sphere n) T))
    (h₀ : ∀ u, rateOn p φ H S (0,u) ∈ Icc a b)
    (hη : ∀ t ∈ Ioc 0 T, eta φ (H t) (S t) ∈ Icc a b)
    (hj : ∀ t ∈ Ioc 0 T, ∀ u,
    ∃ (r w : Fin n → ℝ), (∀ i, 0 < r i) ∧ S t u = sigma (k+1) r ∧
      HasDerivAt (fun s => S s u)
        (fderiv ℝ (pk (k+1)) r w / (n.choose (k+1) : ℝ)) t ∧
      ∀ i, ∃ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
        Homotopy.HasRadius u v ho (H t) (r i) ∧
        Homotopy.HasRadius u v ho (fun z => speed p (φ z) (H t z) (S t z))
          (w i + eta φ (H t) (S t) * r i)) :
    ∀ z ∈ slab (Sphere n) T, rateOn p φ H S z ∈ Icc a b := by
  refine lemma_2_4 (η:=fun t => eta φ (H t) (S t)) hp hc ?_ h₀ hη ?_
  · intro z hz
    obtain ⟨hS,hH⟩ := F _ hz.1
    exact mul_pos (mul_pos (hφ _) (Real.rpow_pos_of_pos (hH _).1 _)) (hS.pos hk _)
  intro t ht u
  let V := fun z => speed p (φ z) (H t z) (S t z)
  let q := rateOn p φ H S (t,u)
  let E := eta φ (H t) (S t)
  have hH := (F t ⟨ht.1.le,ht.2⟩).2
  obtain ⟨r,w,hr,hσ,hd,hv⟩ := hj t ht u
  have hdH := (hH u).2.mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (Ico_mem_nhdsLT ht.1) fun _ hx => ⟨hx.1,hx.2.le.trans ht.2⟩)
  have he (z) : V z = rateOn p φ H S (t,z) * H t z := speed_eq _ _ _ (hH z).1
  have heq : V u = q * H t u := he u
  have hfac := (mul_pos (hφ u) (Real.rpow_pos_of_pos (hH u).1 (1-p))).le
  have hden : 0 ≤ (n.choose (k+1) : ℝ) := by positivity
  have hdq := rate_derivative (h:=fun s => H s u) (p:=p) (f:=φ u) (E:=E) (K:=(k:ℝ)+1)
    (hH u).1 hdH hd
  refine ⟨_,_,hdq,rfl,?_,?_⟩
  · intro hm
    apply mul_nonpos_of_nonneg_of_nonpos hfac
    apply sub_nonpos.mpr
    rw [hσ,← radial_derivative,← hσ]
    apply div_le_div_of_nonneg_right _ hden
    apply derivative_mono hk hr
    intro i
    obtain ⟨v,ho,hrv,hwv⟩ := hv i
    have hle (z) : V z - q * H t z ≤ V u - q * H t u := by
      rw [heq,sub_self,he]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (hm z) (hH z).1.le)
    have h := radius_difference hwv (radius_scale q hrv) hle
    change w i + E * r i ≤ q * r i + (V u - q * H t u) at h
    change w i ≤ (q-E)*r i
    rw [heq] at h
    linarith
  · intro hm
    apply mul_nonneg hfac
    apply sub_nonneg.mpr
    rw [hσ,← radial_derivative,← hσ]
    apply div_le_div_of_nonneg_right _ hden
    apply derivative_mono hk hr
    intro i
    obtain ⟨v,ho,hrv,hwv⟩ := hv i
    have hle (z) : q * H t z - V z ≤ q * H t u - V u := by
      rw [heq,sub_self,he]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (hm z) (hH z).1.le)
    have h := radius_difference (radius_scale q hrv) hwv hle
    change q * r i ≤ w i + E * r i + (q * H t u - V u) at h
    change (q-E)*r i ≤ w i
    rw [heq] at h
    linarith

/-- Lemma 2.4 for (1.4) under differentiability of the radii matrix. -/
theorem lemma_2_4_normalized (hk : k+1 ≤ n) (hp : ((k:ℝ)+1) + 1 ≤ p)
    (hφ : ∀ u, 0 < φ u) (F : NormalizedOn (k+1) p φ (Icc 0 T) H S)
    (hc : ContinuousOn (rateOn p φ H S) (slab (Sphere n) T))
    (h₀ : ∀ u, rateOn p φ H S (0,u) ∈ Icc a b)
    (hη : ∀ t ∈ Ioc 0 T, eta φ (H t) (S t) ∈ Icc a b)
    (hj : ∀ t ∈ Ioc 0 T, ∀ u, RadiiEvolution k p φ H S t u) :
    ∀ z ∈ slab (Sphere n) T, rateOn p φ H S z ∈ Icc a b := by
  exact lemma_2_4_of_variation hk hp hφ F hc h₀ hη fun t ht u =>
    density_variation (hj t ht u)

end RadiiFlow.Estimates
