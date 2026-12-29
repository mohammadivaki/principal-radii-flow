module

public import RadiiFlow.RegularityTime

/-! # Time regularity of η in (1.4) -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t s r b τ d α A D : ℝ} {φ : Ambient n → ℝ} {x y : Ambient n}
    {I J : Set ℝ} {B : ℝ → Body n}

def integrand (n k : ℕ) (q : ℝ × M (n+1)) :=
  q.1 * (elemSymmMatrix k q.2 / (n.choose k : ℝ))

def pair (P : Body n) (u : Sphere n) : ℝ × M (n+1) :=
  (Cone.support P u.val,hessianMatrix (Cone.support P) u.val)

theorem integrand_smooth (n k : ℕ) : ContDiff ℝ ∞ (integrand n k) :=
  contDiff_fst.mul (((Hessian.density_smooth k).comp contDiff_snd).div_const _)

theorem pair_cont (P : Body n) : Continuous (pair P) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hn := tube_ne (tube_sphere n u.prop)
  have hc := Cone.smooth P hn
  have hw : ContDiffAt ℝ ∞ (uncurry (fun x (_ : ℝ) => Cone.support P x)) (u.val,0) :=
    hc.comp (f := Prod.fst) _ contDiffAt_fst
  exact (hc.continuousAt.comp continuousAt_subtypeVal).prodMk
    ((smooth_hess hw).continuousAt.comp (f := fun v : Sphere n => (v.val,(0:ℝ))) (continuousAt_subtypeVal.prodMk continuousAt_const))

theorem integrand_pair (hkn : k ≤ n) {P : Body n} (hp : P.Strict) (u : Sphere n) :
    integrand n k (pair P u) = Entropy.bodyH P u * Entropy.bodyS k P u := by
  have hn := tube_ne (tube_sphere n u.prop)
  have he : unit u.val = u.val := by simp [Continuation.unit,norm_eq_of_mem_sphere u]
  simp only [integrand,pair,Cone.restrict,symmetric_density hkn hp hn u he,
    norm_eq_of_mem_sphere u,inv_one,one_pow,one_mul]
  rfl

theorem pair_mem (hr : 0 < r) {P : Body n} (H : Pinched P r b) (u : Sphere n) (k : ℕ) :
    pair P u ∈ Icc r b ×ˢ matrixSet n k r b := by
  refine ⟨?_,H.member hr k (tube_sphere n u.prop)⟩
  rw [pair,Cone.restrict]
  exact H.support u

theorem multiplier_pair (hkn : k ≤ n) (hp : (B t).Strict) :
    multiplier k φ B t =
      (∫ u, integrand n k (pair (B t) u) ∂dω n) / Entropy.mass (dω n) (profile φ) := by
  simp only [integrand_pair hkn hp]
  rfl

theorem multiplier_lip (hkn : k ≤ n) (hr : 0 < r) (b : ℝ) (φ : Ambient n → ℝ) :
    ∃ C ≥ 0, ∀ {B : ℝ → Body n} {t s : ℝ}, Pinched (B t) r b → Pinched (B s) r b →
      ∀ {E : ℝ}, (∀ u : Sphere n, Parts B t s u.val u.val E) →
        |multiplier k φ B t - multiplier k φ B s| ≤ C * E := by
  have hc := isCompact_Icc (a := r) (b := b) |>.prod (matrixSet_compact n k r b)
  obtain ⟨_,L,_,hL,_,hl⟩ := exists_bound_and_lipschitz_on_compact hc
    (fun q _ => ((integrand_smooth n k).contDiffAt (x := q)).of_le (by simp))
  let m := Entropy.mass (dω n) (profile φ)
  have hω : 0 ≤ (dω n).real univ := measureReal_nonneg
  refine ⟨L * (dω n).real univ / |m|,by positivity,?_⟩
  intro B t s ht hs E he
  have hi (v) : Integrable (fun u => integrand n k (pair (B v) u)) (dω n) :=
    Entropy.int_of_cont ((integrand_smooth n k).continuous.comp (pair_cont _))
  rw [multiplier_pair hkn (ht.strict hr),multiplier_pair hkn (hs.strict hr),
    ← sub_div,abs_div,← integral_sub (hi t) (hi s),← Real.norm_eq_abs]
  have hv : ‖∫ u, integrand n k (pair (B t) u) - integrand n k (pair (B s) u) ∂dω n‖ ≤
      L * E * (dω n).real univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    refine (hl _ (pair_mem hr ht u k) _ (pair_mem hr hs u k)).trans
      (mul_le_mul_of_nonneg_left ?_ hL)
    rw [Prod.norm_def]
    exact max_le (he u).value (he u).hessian
  exact (div_le_div_of_nonneg_right hv (abs_nonneg m)).trans_eq (by ring)

end RadiiFlow.Regularity
