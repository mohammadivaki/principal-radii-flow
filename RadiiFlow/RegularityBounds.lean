module

public import RadiiFlow.RegularityInterior

/-! # Bounds for the coefficients and the right hand side of the elliptic equation -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski.Spherical

namespace RadiiFlow.Regularity

variable {d k : ℕ} {R : M d} {m M₀ l L p : ℝ} {K : Set (M d)}

/-- With u the homogeneous extension of h, the function g contains the fixed
radial factor and the binomial normalization. -/
def theta (p g u : ℝ) : ℝ := g * u ^ (2 - p)

def speed (k : ℕ) (p g u : ℝ) (R : M d) : ℝ := theta p g u * elemSymmMatrix k R

def source (k : ℕ) (p η u F : ℝ) : ℝ :=
  (2 - p) * F ^ 2 / u - (2 - p + k) * η * F

theorem theta_pos {g u : ℝ} (hg : 0 < g) (hu : 0 < u) (p : ℝ) :
    0 < theta p g u := mul_pos hg (Real.rpow_pos_of_pos hu _)

theorem speed_pos (hk : 0 < k) {g u : ℝ} (hg : 0 < g) (hu : 0 < u) (p : ℝ)
    (hR : IsStrictKAdmKW k R) : 0 < speed k p g u R :=
  mul_pos (theta_pos hg hu p) (((isStrictKAdmKW_iff _ _).mp hR).2 _ hk le_rfl)

theorem scalar_controls (hk : 0 < k) (hc : IsCompact K)
    (hK : ∀ R ∈ K, IsStrictKAdmKW k R) (hm : 0 < m) (M₀ p : ℝ) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ g ∈ Icc m M₀, ∀ u ∈ Icc m M₀,
      ∀ R ∈ K, ∀ η : ℝ, |η| ≤ M₀ →
      theta p g u ∈ Icc l L ∧ speed k p g u R ∈ Icc l L ∧
        |source k p η u (speed k p g u R)| ≤ L := by
  let J := Icc m M₀ ×ˢ Icc m M₀ ×ˢ K ×ˢ Icc (-M₀) M₀
  let T (q : ℝ × ℝ × M d × ℝ) := theta p q.1 q.2.1
  let F (q : ℝ × ℝ × M d × ℝ) := speed k p q.1 q.2.1 q.2.2.1
  let B (q : ℝ × ℝ × M d × ℝ) := |source k p q.2.2.2 q.2.1 (F q)|
  have hJ : IsCompact J := isCompact_Icc.prod (isCompact_Icc.prod (hc.prod isCompact_Icc))
  have h₁ (q) (hq : q ∈ J) : 0 < q.1 := hm.trans_le hq.1.1
  have h₂ (q) (hq : q ∈ J) : 0 < q.2.1 := hm.trans_le hq.2.1.1
  have ht : ContinuousOn T J := continuous_fst.continuousOn.mul
    (continuous_snd.fst.continuousOn.rpow_const (fun q hq => Or.inl (h₂ q hq).ne'))
  have hf : ContinuousOn F J := ht.mul
    (((Hessian.density_smooth k).continuous.comp continuous_snd.snd.fst).continuousOn)
  have hb : ContinuousOn B J :=
    (((continuousOn_const.mul (hf.pow 2)).div continuous_snd.fst.continuousOn
      (fun q hq => (h₂ q hq).ne')).sub
      ((continuousOn_const.mul continuous_snd.snd.snd.continuousOn).mul hf)).abs
  rcases J.eq_empty_or_nonempty with hE|hN
  · refine ⟨1,1,one_pos,le_rfl,?_⟩
    intro g hg u hu R hr η hη
    have hh : (g,u,R,η) ∈ J := ⟨hg,hu,hr,abs_le.mp hη⟩
    rw [hE] at hh
    contradiction
  have hlo : ContinuousOn (fun q => min (T q) (F q)) J := ht.inf hf
  have hhi : ContinuousOn (fun q => max (max (T q) (F q)) (B q)) J := (ht.sup hf).sup hb
  obtain ⟨x,hx,hmin⟩ := hJ.exists_isMinOn hN hlo
  obtain ⟨y,_,hmax⟩ := hJ.exists_isMaxOn hN hhi
  refine ⟨min (T x) (F x),max (max (T y) (F y)) (B y),lt_min
    (theta_pos (h₁ x hx) (h₂ x hx) p)
    (speed_pos hk (h₁ x hx) (h₂ x hx) p (hK _ hx.2.2.1)),?_,?_⟩
  · exact (min_le_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hmax hx)))
  intro g hg u hu R hr η hη
  have hh : (g,u,R,η) ∈ J := ⟨hg,hu,hr,abs_le.mp hη⟩
  have hl := le_min_iff.mp (hmin hh)
  have hL := max_le_iff.mp (hmax hh)
  exact ⟨⟨hl.1,(max_le_iff.mp hL.1).1⟩,⟨hl.2,(max_le_iff.mp hL.1).2⟩,hL.2⟩

/-- Recover the kth root of the unweighted elementary symmetric polynomial
from the speed. All arguments remain in positive compact intervals. -/
def rhs (k : ℕ) (p : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (q.2.2 / theta p q.1 q.2.1) ^ ((k:ℝ)⁻¹)

theorem rhs_speed (k : ℕ) (p : ℝ) {g u : ℝ} (hg : 0 < g) (hu : 0 < u) (R : M d) :
    rhs k p (g,u,speed k p g u R) = Hessian.root k R := by
  unfold rhs speed
  simp only [mul_div_cancel_left₀ _ (theta_pos hg hu p).ne']
  rfl

theorem rhs_lip (k : ℕ) (p : ℝ) (hm : 0 < m) (hl : 0 < l) (M₀ L : ℝ) :
    ∃ C ≥ 0, ∀ x ∈ Icc m M₀ ×ˢ Icc m M₀ ×ˢ Icc l L,
      ∀ y ∈ Icc m M₀ ×ˢ Icc m M₀ ×ˢ Icc l L,
        |rhs k p x - rhs k p y| ≤ C * ‖x - y‖ := by
  let J := Icc m M₀ ×ˢ Icc m M₀ ×ˢ Icc l L
  have hJ : IsCompact J := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hd : ∀ q ∈ J, ContDiffAt ℝ (1:ℕ) (rhs k p) q := by
    intro q hq
    have hg := hm.trans_le hq.1.1
    have hu := hm.trans_le hq.2.1.1
    have hf := hl.trans_le hq.2.2.1
    have ht := theta_pos hg hu p
    have hc : ContDiffAt ℝ (1:ℕ) (fun z : ℝ × ℝ × ℝ => theta p z.1 z.2.1) q :=
      contDiffAt_fst.mul (contDiffAt_snd.fst.rpow_const_of_ne hu.ne')
    exact (contDiffAt_snd.snd.div hc ht.ne').rpow_const_of_ne (div_pos hf ht).ne'
  obtain ⟨_,C,_,hC,_,h⟩ := exists_bound_and_lipschitz_on_compact hJ hd
  exact ⟨C,hC,h⟩

end RadiiFlow.Regularity
