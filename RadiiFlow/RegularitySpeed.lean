module

public import RadiiFlow.RegularityBounds
public import RadiiFlow.RegularityDerivatives

/-! # The speed equation in the homogeneous coordinates of §3

The spatial factor g is independent of time. The term involving η is
kept separate from the speed, so no regularity of η in time is needed.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Regularity

variable {d k : ℕ} {u : V d → ℝ → ℝ} {g : V d → ℝ} {η : ℝ → ℝ}
    {x : V d} {t p : ℝ} {z : V d × ℝ} {R S : M d}

def F (k : ℕ) (p : ℝ) (g : V d → ℝ) (u : V d → ℝ → ℝ) (x : V d) (t : ℝ) : ℝ :=
  speed k p (g x) (u x t) (hess u x t)

theorem smooth_F (k : ℕ) (p : ℝ) (hg : ContDiffAt ℝ ∞ g x)
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x,t)) (hp : 0 < u x t) :
    ContDiffAt ℝ ∞ (uncurry (F k p g u)) (x,t) :=
  ((hg.comp (f := Prod.fst) (x,t) contDiffAt_fst).mul
    (hu.rpow_const_of_ne hp.ne')).mul
      ((Hessian.density_smooth k).contDiffAt.comp (x,t) (smooth_hess hu))

theorem diff_poly (hk : 0 < k) {A : ℝ → M d} (hA : HasDerivAt A S t)
    (hr : IsStrictKAdmKW k (A t)) :
    HasDerivAt (fun s => elemSymmMatrix k (A s)) (Parabolic.contract (symbol k 1 (A t)) S) t := by
  have hc := (Hessian.density_smooth (d := d) k).differentiable (by simp) (A t)
  have he : matrixPartialDeriv (elemSymmMatrix k) (A t) = symbol k 1 (A t) := by
    simpa only [one_mul] using poly_linearization hk hr 1
  have hd := hc.hasFDerivAt.comp_hasDerivAt t hA
  have hlin := fderiv_matrix_eq_sum_matrixPartialDeriv hc S
  rw [he] at hlin
  exact hd.congr_deriv hlin

theorem contract_split (hk : 0 < k) (hr : R.IsSymm) (c η : ℝ) (S : M d) :
    c * Parabolic.contract (symbol k 1 R) (S - η • R) =
      Parabolic.contract (symbol k c R) S - η * ((k:ℝ) * (c * elemSymmMatrix k R)) := by
  unfold Parabolic.contract
  rw [← symbol_euler hk hr c]
  simp only [symbol,Matrix.smul_apply,smul_eq_mul,one_mul,Matrix.sub_apply,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The equation for the speed in Lemma 2.3 after homogeneous extension. -/
theorem diff_F (hk : 0 < k) (hg : ContDiffAt ℝ ∞ g x)
    (hu : ∀ᶠ z in 𝓝 (x,t), ContDiffAt ℝ ∞ (uncurry u) z) (hp : 0 < u x t)
    (hr : IsStrictKAdmKW k (hess u x t))
    (he : ∀ᶠ y in 𝓝 x, deriv (u y) t = F k p g u y t - η t * u y t) :
    HasDerivAt (F k p g u x)
      (Parabolic.contract (symbol k (theta p (g x) (u x t)) (hess u x t))
         (hess (F k p g u) x t) + source k p (η t) (u x t) (F k p g u x t)) t := by
  have hc := hu.self_of_nhds
  have hf := smooth_F k p hg hc hp
  have hA := diff_hess_of_eq hu hf he
  have hb := diff_poly hk hA hr
  have hd := ((smooth_line hc).differentiableAt (by simp)).hasDerivAt
  have ht := (hd.rpow_const (p := 2-p) (Or.inl hp.ne')).const_mul (g x)
  apply (ht.mul hb).congr_deriv
  have hr' := ((isStrictKAdmKW_iff _ _).mp hr).1.isSymm
  rw [he.self_of_nhds,Real.rpow_sub_one hp.ne',
    contract_split hk hr' (g x * u x t ^ (2 - p))]
  unfold F source speed theta
  field_simp [hp.ne']
  ring

theorem speed_equation (hk : 0 < k) (hg : ContDiffAt ℝ ∞ g x)
    (hu : ∀ᶠ z in 𝓝 (x,t), ContDiffAt ℝ ∞ (uncurry u) z) (hp : 0 < u x t)
    (hr : IsStrictKAdmKW k (hess u x t))
    (he : ∀ᶠ y in 𝓝 x, deriv (u y) t = F k p g u y t - η t * u y t) :
    Parabolic.operator (symbol k (theta p (g x) (u x t)) (hess u x t)) 0 (F k p g u) x t =
      source k p (η t) (u x t) (F k p g u x t) := by
  rw [Parabolic.operator, (diff_F hk hg hu hp hr he).deriv, inner_zero_left, sub_zero,
    hess,hess,add_sub_cancel_left]

end RadiiFlow.Regularity
