module

public import RadiiFlow.Restart
public import RadiiFlow.EstimatesComplete
public import RadiiFlow.RegularityOrbit

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open LabelFlow Continuation Spherical.Newton Parabolic
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
variable {n k : ℕ} {p T : ℝ} {φ : Ambient n → ℝ} {s : Ambient n → ℝ}
  {z : ℝ → Spherical.Space n}

variable {D : Set ℝ}
/-- All principal radii and the support stay in a compact subinterval
of the positive reals. -/
def UniformBounds (D : Set ℝ) (z : ℝ → Spherical.Space n) : Prop :=
  ∃ r b : ℝ, 0 < r ∧
    (∀ t ∈ D, ∀ u, supp z t u ∈ Icc r b) ∧
    ∀ t ∈ D, ∀ u R, PrincipalRadii (supp z t) u R → ∀ i, R i ∈ Icc r b

theorem bounds_of_inverse {a b c C : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hh : ∀ t ∈ D, ∀ u, supp z t u ∈ Icc a b)
    (hκ : ∀ t ∈ D, ∀ u R, PrincipalRadii (supp z t) u R → ∀ i, (R i)⁻¹ ∈ Icc c C) :
    UniformBounds D z := by
  refine ⟨min a C⁻¹,max b c⁻¹,lt_min ha (inv_pos.mpr hC),
    fun t ht v => Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hh t ht v),?_⟩
  intro t ht v R hR i
  have h := hκ t ht v R hR i
  have hl := one_div_le_one_div_of_le (inv_pos.mpr (hR.1 i)) h.2
  have hu := one_div_le_one_div_of_le hc h.1
  simp only [one_div,inv_inv] at hl hu
  exact ⟨(min_le_right _ _).trans hl,hu.trans (le_max_right _ _)⟩

def EstimatesFor (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) : Prop :=
  ∀ (D : Set ℝ) (z : ℝ → Spherical.Space n), Convex ℝ D → 0 ∈ D →
    (∀ t ∈ D, 0 < t → t ∈ interior D) → massCondition p φ (z 0) →
    Trajectory k p φ D z → UniformBounds D z

theorem datum_lift (hφ : Smooth φ) :
    ∃ f : Spherical.Space n, ⇑(Spherical.Space.S n f) = fun v => φ v.val := by
  let g : C(Sphere n,ℝ) := ⟨_,hφ.cont⟩
  have hs : Smooth (extend g) := Regularity.smooth_datum φ (fun _ => rfl) hφ
  obtain ⟨f,hf⟩ := Spherical.Space.lift g hs
  exact ⟨f,by rw [hf]; rfl⟩

open Estimates

theorem support_density (hk : 0 < k) (hkn : k ≤ n) (hp : (k : ℝ)+1 ≤ p)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hc : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ t ∈ D, 0 < t → t ∈ interior D)
    (hm : massCondition p φ (z 0)) (F : Trajectory k p φ D z) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < c ∧ ∀ t ∈ D, ∀ u,
      supp z t u ∈ Icc a b ∧ dens k z t u ∈ Icc c d := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.cast_succ] at hp
  obtain ⟨f,hf⟩ := datum_lift hφ
  have hfp (u) : 0 < Spherical.Space.S n f u := by rw [hf]; exact hφ₀ u
  obtain ⟨b,hb⟩ := gradient_bounded hfp
  have hlog := gradient_to_log hfp hb
  rw [hf] at hlog
  obtain ⟨a,b,c,d,ha,hc',h⟩ := classical_uniform_support_density hkn hp hφ.cont hφ₀ hlog
    hc h₀ hi F.cont (F.diff hφ) F.eqn hm
  exact ⟨a,b,c,d,ha,hc',fun t ht => h t ht (F.times ht)⟩

theorem estimates_1_1 (hk : 0 < k) (hkn : k ≤ n) (hp : (k : ℝ)+1 ≤ p)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hroot : PositiveRoot (p + k - 1) (fun u : Sphere n => φ u.val)) :
    EstimatesFor k p φ := by
  intro D z hc h₀ hi hm F
  obtain ⟨a,b,c,d,ha,_,h⟩ := support_density hk hkn hp hφ hφ₀ hc h₀ hi hm F
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.cast_succ] at hp
  obtain ⟨f,hf⟩ := datum_lift hφ
  have hfp (u) : 0 < Spherical.Space.S n f u := by rw [hf]; exact hφ₀ u
  have hr : PositiveRoot (p + ((l+1:ℕ):ℝ) - 1) (Spherical.Space.S n f) := hf.symm ▸ hroot
  have hκ := classical_uniform_curvatures hkn hp f hfp hr hc h₀ hi F.cont (F.diff hφ)
  rw [hf] at hκ
  obtain ⟨m,M,h₁,h₂,h'⟩ := hκ F.eqn hm
  exact bounds_of_inverse ha h₁ h₂ (fun t ht u => (h t ht u).1)
    (fun t ht => h' t ht (F.times ht))

end RadiiFlow
