module

public import RadiiFlow.RegularityCoordinates

/-! # Uniform estimates on a fixed neighborhood of the sphere -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation
open ChristoffelMinkowski.Spherical.Newton

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t r b τ : ℝ} {φ : Ambient n → ℝ} {x : Ambient n} {I J : Set ℝ}
    {B : ℝ → Body n}

/-- Smooth solutions of (1.4) satisfying the support and radius bounds of §2. -/
structure Family (I : Set ℝ) (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (r b : ℝ)
    (B : ℝ → Body n) : Prop where
  domain : IsOpen I
  smooth : ∀ z ∈ tube n ×ˢ I, ContDiffAt ℝ ∞ (uncurry (cone B)) z
  bounds : ∀ t ∈ I, Pinched (B t) r b
  normalized : Motion I k p φ B

theorem coordinates (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) :
    ∃ m M₀ : ℝ, 0 < m ∧ m ≤ M₀ ∧ ∀ {I B}, Family I k p φ r b B →
      Solution (tube n ×ˢ I) k p (datum k p φ) (multiplier k φ B) (cone B) m M₀
        (matrixSet n k r b) ∧ FirstBounds (tube n ×ˢ I) (cone B) (datum k p φ) M₀ := by
  obtain ⟨a,A,ha,hA⟩ := datum_bounds hkn p hφ hφ₀
  let D := b * b ^ k * (dω n).real univ / |Entropy.mass (dω n) (profile φ)|
  let M₀ := max (max A D) (2*b)
  have h₁ : A ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : D ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : 2*b ≤ M₀ := le_max_right _ _
  have h₄ : b ≤ M₀ := (show b ≤ 2*b by linarith).trans h₃
  refine ⟨min a (r/2),M₀,lt_min ha (half_pos hr),
    (min_le_right _ _).trans ((show r/2 ≤ b by linarith).trans h₄),?_⟩
  intro I B H
  refine ⟨⟨(tube_open n).prod H.domain,H.smooth,fun z hz =>
    datum_smooth hkn p hφ (tube_ne hz.1),?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro z hz
    exact Icc_subset_Icc (min_le_left _ _) h₁ (hA z.1 hz.1).1
  · intro z hz
    exact Icc_subset_Icc (min_le_right _ _) h₃ ((H.bounds _ hz.2).cone_bounds hr hz.1)
  · exact fun z hz => (H.bounds _ hz.2).member hr k hz.1
  · exact fun z hz => ((H.bounds _ hz.2).eta_bound hr hkn (profile φ)).trans h₂
  · exact fun z hz => H.normalized.evolves H.domain hkn hz.2 ((H.bounds _ hz.2).strict hr)
      (tube_ne hz.1)
  · exact fun z hz => (hA z.1 hz.1).2.trans h₁
  · exact fun z hz => ((H.bounds _ hz.2).gradient hr hz.1).trans h₄

def strip (n : ℕ) := {x : Ambient n | ‖x‖ ∈ Icc (3/4 : ℝ) (5/4)}
def collar (n : ℕ) := {x : Ambient n | ‖x‖ ∈ Icc (7/8 : ℝ) (9/8)}

theorem strip_sub (n : ℕ) : strip n ⊆ tube n :=
  fun _ h => ⟨lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 3/4) h.1,
    lt_of_le_of_lt h.2 (by norm_num : (5:ℝ)/4 < 2)⟩

theorem collar_sub (n : ℕ) : collar n ⊆ strip n :=
  fun _ h => ⟨le_trans (by norm_num : (3:ℝ)/4 ≤ 7/8) h.1,
    le_trans h.2 (by norm_num : (9:ℝ)/8 ≤ 5/4)⟩

theorem sphere_collar (u : Sphere n) : u.val ∈ collar n := by
  simp [collar,norm_eq_of_mem_sphere u]
  norm_num

theorem ball_strip (hx : x ∈ collar n) : closedBall x (1/8) ⊆ strip n := by
  intro y hy
  have he : |‖y‖ - ‖x‖| ≤ 1/8 := (abs_norm_sub_norm_le y x).trans
    (by rw [← dist_eq_norm]; exact mem_closedBall.mp hy)
  have hx' : ‖x‖ ∈ Icc (7/8:ℝ) (9/8) := hx
  exact ⟨by linarith [(abs_le.mp he).1,hx'.1],by linarith [(abs_le.mp he).2,hx'.2]⟩

theorem strip_room (n : ℕ) {L : ℝ} (hL : 0 < L) (hτ : 0 < τ) :
    ∃ ρ > 0, ∀ {I J : Set ℝ}, (∀ t ∈ J, Icc (t-τ) t ⊆ I) →
      ∀ z ∈ strip n ×ˢ J, Parabolic.Room (tube n ×ˢ I) L ρ z := by
  let A := 10 * √((n+1 : ℕ) : ℝ)
  let H := 8 * parabolicTimeScale (n+1) L
  have ha : 0 < A := by unfold A; positivity
  have hh : 0 < H := mul_pos (by norm_num) (parabolicTimeScale_pos (Nat.succ_pos n) hL)
  refine ⟨min (1/8 / A) (√(τ / H)),lt_min (by positivity) (by positivity),?_⟩
  rintro I J hi ⟨x,t⟩ ⟨hx,ht⟩ s ⟨hs,hs'⟩ ⟨y,v⟩ hy
  rw [mem_parabolicCylinder] at hy
  have h₁ : A * s ≤ 1 / 8 := by
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp (hs'.trans (min_le_left _ _))
  have h₂ : H * s ^ 2 ≤ τ := by
    have hu := pow_le_pow_left₀ hs.le (hs'.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity)] at hu
    rw [mul_comm]
    exact (le_div_iff₀ hh).mp hu
  have hx' : ‖x‖ ∈ Icc (3/4 : ℝ) (5/4) := hx
  have he : |‖y‖ - ‖x‖| ≤ 1 / 8 := (abs_norm_sub_norm_le y x).trans
    (by rw [← dist_eq_norm]; exact (mem_closedBall.mp hy.1).trans h₁)
  have ht' : t - H * s ^ 2 ≤ v := hy.2.1
  refine ⟨⟨?_,?_⟩,hi t ht ⟨?_,hy.2.2⟩⟩
  · linarith [hx'.1,(abs_le.mp he).1]
  · linarith [hx'.2,(abs_le.mp he).2]
  · exact (sub_le_sub_left h₂ t).trans ht'

theorem Pinched.hessian_bound {P : Body n} (H : Pinched P r b) (hr : 0 < r) (hb : r ≤ b)
    (hx : x ∈ tube n) : ‖iteratedFDeriv ℝ 2 (Cone.support P) x‖ ≤ (n:ℝ) * (2*b) := by
  have hn := tube_ne hx
  let u : Directions n := ⟨_,unit_mem hn⟩
  have hp := hr.trans_le hb
  have hi : ‖x‖⁻¹ ≤ 2 := by
    have hw : 1/2 < ‖x‖ := hx.1
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)]
    linarith
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [Cone.second P (H.strict hr) hn _ _ u rfl]
  refine (norm_sum_le _ _).trans ?_
  have hd (i : Fin n) : ‖direction P u i‖ = 1 := (basis P u).norm_eq_one i
  calc
    _ ≤ ∑ _ : Fin n, 2 * b * ‖v‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hc : ‖‖x‖⁻¹ * P.radii u i‖ ≤ 2 * b := by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (H.strict hr u i).le)]
        exact mul_le_mul hi (H.radii u i).2 (H.strict hr u i).le (by norm_num)
      have hd' (y : Ambient n) : ‖⟪y,direction P u i⟫‖ ≤ ‖y‖ := by
        simpa [hd] using norm_inner_le_norm (𝕜 := ℝ) y (direction P u i)
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul hc (hd' v) (norm_nonneg _) (by positivity))
        (hd' w) (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

end RadiiFlow.Regularity
