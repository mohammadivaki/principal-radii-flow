module

public import RadiiFlow.Basic
public import ChristoffelMinkowski.ShortPrincipal

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace Local
open Metric Spherical.Newton ChristoffelMinkowski.Short TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal
variable {n k j : ℕ} {α : ℝ≥0} {p c T M : ℝ} {φ s : Ambient n → ℝ}

/-- The factor 1 / choose n k converts the Newton polynomial to σₖ. -/
def multiplier (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (z : State n) : ℝ :=
  φ z.1 * z.2.1 ^ (2-p) / (n.choose k : ℝ)

def rhs (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (z : State n) : ℝ :=
  multiplier k p φ z * polynomial k z

def potential (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (z : State n) : ℝ :=
  (2-p) * rhs k p φ z / z.2.1

def symbol (j : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (z : State n) : Short.Array n :=
  fun i l => multiplier (j+1) p φ z * ⟪axes n i,newton z j (axes n l)⟫

theorem rhs_state (k : ℕ) (p : ℝ) (φ s : Ambient n → ℝ) (x : Directions n) :
    rhs k p φ (state s x.val) =
      speed p (φ x.val) (s x.val) (Newton.density k s x / (n.choose k : ℝ)) := by
  rw [rhs,multiplier,polynomial_state,speed]
  simp only [state]
  ring

variable {z : State n}

theorem multiplier_smooth (hφ : ContDiffAt ℝ ∞ φ z.1) (hz : 0 < z.2.1) (k : ℕ) (p : ℝ) :
    ContDiffAt ℝ ∞ (multiplier k p φ) z :=
  ((hφ.comp z contDiffAt_fst).mul
    ((contDiffAt_snd.fst).rpow_const_of_ne hz.ne')).div_const _

theorem rhs_smooth (hφ : ContDiffAt ℝ ∞ φ z.1) (hz : 0 < z.2.1) (k : ℕ) (p : ℝ) :
    ContDiffAt ℝ ∞ (rhs k p φ) z :=
  (multiplier_smooth hφ hz k p).mul (polynomial_smooth _).contDiffAt

theorem potential_smooth (hφ : ContDiffAt ℝ ∞ φ z.1) (hz : 0 < z.2.1) (k : ℕ) (p : ℝ) :
    ContDiffAt ℝ ∞ (potential k p φ) z :=
  (contDiffAt_const.mul (rhs_smooth hφ hz k p)).div (contDiffAt_snd.fst) hz.ne'

theorem symbol_smooth (hφ : ContDiffAt ℝ ∞ φ z.1) (hz : 0 < z.2.1) (j : ℕ) (p : ℝ) :
    ContDiffAt ℝ ∞ (symbol j p φ) z :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    (multiplier_smooth hφ hz (j+1) p).mul
      (contDiffAt_const.inner ℝ (newton_smooth _ contDiff_const).contDiffAt)

theorem rhs_rate (hφ : ContDiffAt ℝ ∞ φ z.1) (hz : 0 < z.2.1) (k : ℕ) (p : ℝ)
    (v : State n) (hv : v.1 = 0) :
    fderiv ℝ (rhs k p φ) z v =
      multiplier k p φ z * fderiv ℝ (polynomial k) z v + potential k p φ z * v.2.1 := by
  have hd : HasDerivAt (fun t : ℝ => rhs k p φ (z + t • v))
      (fderiv ℝ (rhs k p φ) z v) 0 :=
    ((rhs_smooth hφ hz k p).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _
  have hP : HasDerivAt (fun t : ℝ => polynomial k (z + t • v))
      (fderiv ℝ (polynomial k) z v) 0 :=
    ((polynomial_smooth _).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  have hx : HasDerivAt (fun t : ℝ => z.2.1 + t * v.2.1) v.2.1 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v.2.1).const_add z.2.1)
  have hc := (((hx.rpow_const (p := 2-p) (Or.inl (by simpa using hz.ne'))).const_mul
    (φ z.1)).div_const (n.choose k : ℝ)).mul hP
  apply hd.unique
  change HasDerivAt (fun t : ℝ => φ (z.1 + t • v.1) * (z.2.1 + t * v.2.1) ^ (2-p) /
    (n.choose k : ℝ) * polynomial k (z + t • v)) _ 0
  simp only [hv,smul_zero,add_zero]
  apply hc.congr_deriv
  have hzero : z + (0:ℝ) • v = z := (congrArg (z + ·) (zero_smul ℝ v)).trans (add_zero z)
  simp only [zero_mul,add_zero,hzero,Real.rpow_sub_one hz.ne',potential,rhs,multiplier]
  have ht := hz.ne'
  field_simp
  ring


theorem representation {x : Directions n} {a : Fin n → Ambient n} {r : Fin n → ℝ}
    (j : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (ha : Frame x.val a)
    (hA : (fun i l => form s x.val (a i) (a l)) = diag r) :
    symbol j p φ (state s x.val) =
      weighted a (fun i => multiplier (j+1) p φ (state s x.val) * coeff j r i) := by
  have hc := ha.newton s j
  rw [hA,tensor_diag] at hc
  have hh (v : Ambient n) : ambientTensor s j x.val v =
      ∑ m, (coeff j r m * ⟪a m,v⟫) • a m := by
    have hg (m) : ⟪a m,ambientTensor s j x.val v⟫ = coeff j r m * ⟪a m,v⟫ := by
      rw [hc.coord]
      simp [diag,ite_mul]
    simp only [← hg,ha.expansion,Newton.project,hc.normal,zero_smul,sub_zero]
  funext i l
  simp only [symbol,newton_state,hh,inner_sum,real_inner_smul_right,
    weighted,Finset.mul_sum]
  have haxis (v : Ambient n) (m) : ⟪axes n m,v⟫ = v m := by
    simp only [axes,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul]
  exact Finset.sum_congr rfl fun m _ => by rw [real_inner_comm (axes n l) (a m),haxis,haxis]; ring

theorem linearization {x : Directions n} {a : Fin n → Ambient n} {r : Fin n → ℝ}
    (j : ℕ) (p : ℝ) (hφ : ContDiffAt ℝ ∞ φ x.val)
    (ha : Frame x.val a) (hA : (fun i l => form s x.val (a i) (a l)) = diag r)
    (hs : ContDiffAt ℝ 2 s x.val) (hpos : 0 < s x.val)
    {g : Ambient n → ℝ} (hg : ContDiffAt ℝ 2 g x.val) :
    fderiv ℝ (rhs (j+1) p φ) (state s x.val) (variation g x.val) =
      angular (symbol j p φ (state s x.val)) g x.val +
      potential (j+1) p φ (state s x.val) * g x.val := by
  rw [rhs_rate (z := state s x.val) hφ hpos _ _ _ rfl, polynomial_rate j hs hg ha hA,
    representation j p φ ha hA,weighted_angular,Finset.mul_sum]
  simp only [mul_assoc,variation_eq]

end Local
end RadiiFlow
