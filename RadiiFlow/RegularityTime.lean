module

public import RadiiFlow.RegularityInterpolation

/-! # The estimates on the spatial derivatives in the parabolic metric -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t s r b τ d α A D : ℝ} {φ : Ambient n → ℝ} {x y : Ambient n}
    {I J : Set ℝ} {B : ℝ → Body n}

/-- The bounded speed and the bounds on η and the support imply a uniform
Lipschitz estimate in time. -/
theorem time_lip (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) :
    ∃ A ≥ 0, ∀ {I B}, Family I k p φ r b B → ∀ {t s : ℝ}, uIcc t s ⊆ I → ∀ x ∈ collar n,
      ‖Cone.support (B t) x - Cone.support (B s) x‖ ≤ A * |t-s| := by
  obtain ⟨m,M₀,hm,hM,hc⟩ := coordinates hkn p hφ hφ₀ hr hb
  obtain ⟨_,_,a,b',_,_,ha,hb',h⟩ := parabolic_equation hk (Nat.le_succ_of_le hkn)
    (matrixSet_compact n k r b) (matrixSet_strict hkn hr) hm M₀ p
  have hp := hm.trans_le hM
  have hp' := ha.trans_le hb'
  refine ⟨b'+M₀*M₀,by positivity,?_⟩
  intro I B H t s ht x hx
  have hu := (hc H).1
  have hi (z) (hz : z ∈ uIcc t s) : (x,z) ∈ tube n ×ˢ I := ⟨collar_tube n hx,ht hz⟩
  rw [Real.norm_eq_abs]
  refine abs_val_sub_time_le (f := cone B x) (fun z hz =>
    (smooth_line (H.smooth _ (hi z hz))).differentiableAt (by simp)) ?_
  intro z hz
  have hd := hu.evolves (x,z) (hi z hz)
  have he := (h hu).2.bounded _ (hi z hz)
  have h₁ := hu.supports _ (hi z hz)
  rw [hd]
  refine (abs_sub _ _).trans (add_le_add he ?_)
  rw [abs_mul,abs_of_pos (hm.trans_le h₁.1)]
  exact mul_le_mul (hu.drift _ (hi z hz)) h₁.2 (hm.le.trans h₁.1) hp.le

theorem Pinched.twice_bound {P : Body n} (H : Pinched P r b) (hr : 0 < r) (hb : r ≤ b)
    (hx : x ∈ collar n) : ‖twice (Cone.support P) x‖ ≤ (n:ℝ) * (2*b) := by
  have he := H.hessian_bound hr hb (collar_tube n hx)
  rwa [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at he

theorem hessian_le {v q : Ambient n → ℝ} (x y : Ambient n) :
    ‖hessianMatrix v x - hessianMatrix q y‖ ≤ ‖twice v x - twice q y‖ := by
  refine (Matrix.norm_le_iff (A := hessianMatrix v x - hessianMatrix q y) (norm_nonneg (twice v x - twice q y))).mpr ?_
  intro i j
  let L := twice v x - twice q y
  let e (i : Fin (n+1)) := EuclideanSpace.single i (1:ℝ)
  have he (i) : ‖e i‖ = 1 := by simp [e]
  rw [Matrix.sub_apply,hessianMatrix_apply,hessianMatrix_apply]
  change ‖L (e i) (e j)‖ ≤ ‖L‖
  exact ((L (e i)).le_opNorm _).trans (by rw [he,mul_one]; simpa [he] using L.le_opNorm (e i))

theorem grad_norm {v : Ambient n → ℝ} (x : Ambient n) :
    ‖gradient v x‖ = ‖fderiv ℝ v x‖ := by
  rw [gradient,LinearIsometryEquiv.norm_map]

theorem grad_norm_sub {v q : Ambient n → ℝ} (x y : Ambient n) :
    ‖gradient v x - gradient q y‖ = ‖fderiv ℝ v x - fderiv ℝ q y‖ := by
  rw [gradient,gradient,← map_sub,LinearIsometryEquiv.norm_map]

structure Parts (B : ℝ → Body n) (t s : ℝ) (x y : Ambient n) (C : ℝ) : Prop where
  value : ‖Cone.support (B t) x - Cone.support (B s) y‖ ≤ C
  gradient : ‖_root_.gradient (Cone.support (B t)) x - _root_.gradient (Cone.support (B s)) y‖ ≤ C
  hessian : ‖hessianMatrix (Cone.support (B t)) x - hessianMatrix (Cone.support (B s)) y‖ ≤ C

def secondHolder (B : ℝ → Body n) (t α D : ℝ) := ∀ x ∈ collar n, ∀ y ∈ collar n,
    ‖twice (Cone.support (B t)) x - twice (Cone.support (B t)) y‖ ≤ D * dist x y ^ α

def partsConstant (n : ℕ) (b A D : ℝ) : ℝ :=
  let Z := (n:ℝ) * (2*b)
  let G := 2*Z+64*A
  max (b+A) (max (Z+G) (D+(2*D+64*G)))

theorem parts (hr : 0 < r) (hb : r ≤ b) (hα : α ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ A) (hD : 0 ≤ D)
    (ht : Pinched (B t) r b) (hs : Pinched (B s) r b)
    (ht' : secondHolder B t α D) (hs' : secondHolder B s α D)
    (he : ∀ z ∈ collar n, ‖Cone.support (B t) z - Cone.support (B s) z‖ ≤ A * |t-s|)
    (hx : x ∈ neighborhood n) (hy : y ∈ neighborhood n)
    (hd : d ∈ Ioc (0:ℝ) (1/32)) (hxy : dist x y ≤ d) (hts : |t-s| ≤ d^2) :
    Parts B t s x y (partsConstant n b A D * d ^ (α/2)) := by
  have hp := hr.trans_le hb
  let Z := (n:ℝ) * (2*b)
  let G := 2*Z+64*A
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hg : 0 ≤ G := by unfold G; positivity
  have h₀ : d ∈ Ioc (0:ℝ) 1 := ⟨hd.1,hd.2.trans (by norm_num)⟩
  have hpow := Real.self_le_rpow_of_le_one h₀.1.le h₀.2 (by linarith [hα.2] : α/2 ≤ 1)
  have hl := Real.rpow_nonneg h₀.1.le (α/2)
  have he' (z) (hz : z ∈ collar n) := (he z hz).trans (mul_le_mul_of_nonneg_left hts ha)
  have hsm (t : ℝ) (z) (hz : z ∈ collar n) := Cone.smooth (B t) (tube_ne (collar_tube n hz))
  have g' (z) (hw : z ∈ middle n) :=
    diff_gradient hw h₀ ha hz (hsm t) (hsm s)
      (fun _ hw => ht.twice_bound hr hb hw) (fun _ hw => hs.twice_bound hr hb hw) he'
  have tw := diff_twice hy h₀ hα hg hD (hsm t) (hsm s) ht' hs' g'
  have hmid := neighborhood_sub n hy
  have hc := middle_sub n hmid
  have hball : x ∈ closedBall y (1/32) := mem_closedBall.mpr (hxy.trans hd.2)
  have hlip := local_lip hmid (fun z hw => (hsm t z hw).differentiableAt (by simp))
    (fun z hw => ht.gradient hr (collar_tube n hw)) hball
  have hlip' := local_lip (f := fderiv ℝ (Cone.support (B t))) hmid
    (fun z hw => ((hsm t z hw).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    (fun _ hw => ht.twice_bound hr hb hw) hball
  have hv : dist x y ^ α ≤ d ^ (α/2) :=
    (Real.rpow_le_rpow dist_nonneg hxy hα.1.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hd.1 h₀.2 (by linarith [hα.1]))
  change Parts B t s x y (max (b+A) (max (Z+G) (D+(2*D+64*G))) * d ^ (α/2))
  constructor
  · have hsq : d ^ 2 ≤ d := by nlinarith [h₀.1,h₀.2]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Cone.support (B t) y) _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hl))
    rw [add_mul]
    exact add_le_add (hlip.trans (mul_le_mul_of_nonneg_left (hxy.trans hpow) hp.le))
      ((he' y hc).trans (mul_le_mul_of_nonneg_left (hsq.trans hpow) ha))
  · rw [grad_norm_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (Cone.support (B t)) y) _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hl))
    rw [add_mul]
    exact add_le_add (hlip'.trans (mul_le_mul_of_nonneg_left (hxy.trans hpow) hz))
      ((g' y hmid).trans (mul_le_mul_of_nonneg_left hpow hg))
  · refine (hessian_le x y).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ (twice (Cone.support (B t)) y) _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hl)))
    rw [add_mul]
    exact add_le_add ((ht' x (middle_sub n (neighborhood_sub n hx)) y hc).trans
      (mul_le_mul_of_nonneg_left hv hD)) tw

end RadiiFlow.Regularity
