module

public import RadiiFlow.RegularityMultiplier
public import ChristoffelMinkowski.SchauderBase
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-! # The uniformly parabolic operator for spatial Schauder estimates

The time slot of the jet records η. The linearization in the Hessian is
the one used for the speed equation.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation
open ChristoffelMinkowski.SpatialSchauder

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t s r b τ d α m B : ℝ} {φ : Ambient n → ℝ} {x y : Ambient n}
    {I J : Set ℝ} {P : ℝ → Body n}

def jetSet (n k : ℕ) (r b m B : ℝ) : Set (Jets (n+1)) :=
  collar n ×ˢ Icc (-B) B ×ˢ Icc m B ×ˢ closedBall 0 B ×ˢ matrixSet n k r b

def admissible (n : ℕ) : Set (Jets (n+1)) := {q | q.1 ∈ tube n ∧ 0 < q.2.2.1}

def operator (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (q : Jets (n+1)) : ℝ :=
  speed k p (datum k p φ q.1) q.2.2.1 q.2.2.2.2 - q.2.1 * q.2.2.1

theorem collar_compact (n : ℕ) : IsCompact (collar n) := by
  refine (isCompact_closedBall (0 : Ambient n) (9/8)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  exact fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem jetSet_compact (n k : ℕ) (r b m B : ℝ) : IsCompact (jetSet n k r b m B) :=
  (collar_compact n).prod (isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (matrixSet_compact _ _ _ _))))

theorem admissible_open (n : ℕ) : IsOpen (admissible n) :=
  ((tube_open n).preimage continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd.snd.fst)

theorem jetSet_sub (hm : 0 < m) : jetSet n k r b m B ⊆ admissible n :=
  fun _ h => ⟨collar_tube n h.1,hm.trans_le h.2.2.1.1⟩

theorem operator_smooth (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (q) (hq : q ∈ admissible n) :
    ContDiffAt ℝ ∞ (operator k p φ) q := by
  have hc := datum_smooth hkn p hφ (tube_ne hq.1)
  exact (((hc.comp (f := Prod.fst) q contDiffAt_fst).mul
    (contDiffAt_snd.snd.fst.rpow_const_of_ne hq.2.ne')).mul
      ((Hessian.density_smooth k).contDiffAt.comp (f := fun z : Jets (n+1) => z.2.2.2.2) q
        contDiffAt_snd.snd.snd.snd)).sub (contDiffAt_snd.fst.mul contDiffAt_snd.snd.fst)

theorem operator_lin (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val)
    (q) (hq : q ∈ admissible n) (hR : IsStrictKAdmKW k q.2.2.2.2) :
    lin (operator k p φ) q =
      symbol k (theta p (datum k p φ q.1) q.2.2.1) q.2.2.2.2 := by
  rw [← poly_linearization hk hR]
  ext i j
  let V : Jets (n+1) := (0,0,0,0,Matrix.single i j 1)
  have hc := (operator_smooth hkn p hφ q hq).differentiableAt (by simp)
  have ht : HasDerivAt (fun s : ℝ => q + s • V) V 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const V).const_add q)
  have hg : HasFDerivAt (operator k p φ) (fderiv ℝ (operator k p φ) q) (q + (0:ℝ) • V) := by
    simpa only [zero_smul,add_zero] using! hc.hasFDerivAt
  have he := (hg.comp_hasDerivAt (0:ℝ) ht).deriv
  rw [matrixPartialDeriv_def,Matrix.of_apply]
  change fderiv ℝ (operator k p φ) q V = _
  refine he.symm.trans ?_
  simp only [Function.comp_def,operator,V,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,speed,deriv_sub_const]

theorem setting (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (b : ℝ) (hm : 0 < m) (hB : m ≤ B) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ l L, Setting (neighborhood n) (jetSet n k r b m B) (operator k p φ) α l L := by
  obtain ⟨a,A,ha,hA⟩ := datum_bounds hkn p hφ hφ₀
  let m' := min a m
  let B' := max A B
  have hm' : 0 < m' := lt_min ha hm
  have hb' : 0 ≤ B' := (hm.le.trans hB).trans (le_max_right _ _)
  have hK := matrixSet_strict (b := b) hkn hr
  have hc := matrixSet_compact n k r b
  obtain ⟨l,L,hl,hL,hcoef⟩ := scalar_controls hk hc hK hm' B' p
  obtain ⟨lo,up,hlo,hup,h⟩ := speed_ellipticity hk (Nat.le_succ_of_le hkn) hc hK hl hL
  refine ⟨lo,up,neighborhood_open n,jetSet_compact _ _ _ _ _ _,
    ⟨_,admissible_open n,jetSet_sub hm,
      fun q hq => (operator_smooth hkn p hφ q hq).contDiffWithinAt⟩,hα,hlo,hup,?_⟩
  intro q hq
  have hR := hq.2.2.2.2
  rw [operator_lin hk hkn p hφ q (jetSet_sub hm hq) (hK _ hR)]
  have hg : datum k p φ q.1 ∈ Icc m' B' :=
    Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hA _ (collar_tube n hq.1)).1
  have hu : q.2.2.1 ∈ Icc m' B' :=
    Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) hq.2.2.1
  exact h _ hR _ (hcoef _ hg _ hu _ hR 0 (by simpa using hb')).1

theorem variable_eq {d : ℕ} (u : V d → ℝ → ℝ) (η : ℝ → ℝ) (z : V d × ℝ) :
    variableJet η u z = (z.1,η z.2,u z.1 z.2,gradient (fun y => u y z.2) z.1,
      hessianMatrix (fun y => u y z.2) z.1) := by
  rfl

theorem solves
    (H : Solution (tube n ×ˢ I) k p (datum k p φ) (multiplier k φ P) (cone P) m B
      (matrixSet n k r b)) (H₁ : FirstBounds (tube n ×ˢ I) (cone P) (datum k p φ) B)
    (hi : Ioc s t ⊆ I) :
    Solves (neighborhood n) (jetSet n k r b m B) (operator k p φ) s t (cone P)
      (multiplier k φ P) := by
  have hsub : neighborhood n ×ˢ Ioc s t ⊆ tube n ×ˢ I :=
    prod_mono (((neighborhood_sub n).trans (middle_sub n)).trans (collar_tube n)) hi
  refine ⟨fun z hz => H.smooth z (hsub hz),?_,?_⟩
  · intro z hz
    rw [variable_eq]
    refine ⟨middle_sub n (neighborhood_sub n hz.1),abs_le.mp (H.drift _ (hsub hz)),
      H.supports _ (hsub hz),?_,H.matrices _ (hsub hz)⟩
    rw [mem_closedBall_zero_iff,grad_norm]
    exact H₁.support _ (hsub hz)
  · intro z hz
    rw [variable_eq]
    exact H.evolves _ (hsub hz)

end RadiiFlow.Regularity
