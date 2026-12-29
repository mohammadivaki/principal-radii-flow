module

public import RadiiFlow.EstimatesPrincipal

/-! # Bounds for the distance and the drift in Lemmas 2.9 and 2.10 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates

open Spherical.Newton Homotopy Parabolic
variable {n l : ℕ} {u : Directions n} {B : WeakLimit.Support (Ambient n) n}
    {z : ℝ → Spherical.Space n} {t p a b M : ℝ} {D : Set ℝ} {φ : Profile n}

theorem distance_continuous (hc : ContinuousOn z D)
    (hp : ∀ t ∈ D, ∀ u, 0 < supp z t u) :
    ContinuousOn (distanceSq z) (D ×ˢ univ) := by
  have hx : ContinuousOn (fun a : ℝ × Sphere n => z a.1) (D ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have he := ((Spherical.Space.S n).continuous.comp_continuousOn hx).eval
    continuous_snd.continuousOn
  exact (he.pow 2).mul (continuousOn_const.add ((gradient_continuous hc hp).pow 2))

namespace Spatial

theorem distance_eq (e : Basis u) (hb : B.s = extSupport (z t)) (hh : 0 < supp z t u) :
    distanceSq z (t,u) = (supp z t u)^2 + ∑ i, component B.s u e i ^ 2 := by
  rw [hb]
  exact (div_left_inj₀ (show (2:ℝ) ≠ 0 by norm_num)).mp (half_square z t u e hh)

/-- At a maximum of ρ² every component of the gradient of h vanishes. -/
theorem distance_max (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (hh : ∀ v, 0 < supp z t v)
    (hm : ∀ v, distanceSq z (t,v) ≤ distanceSq z (t,u)) :
    distanceSq z (t,u) = (supp z t u)^2 := by
  let e := basis B u
  have hp := full_distance_jet u B e hb hh (principal_basis u B)
  have hg (i) : component B.s u e i = 0 := by
    obtain ⟨he,d,hd,hd',_⟩ := hp i
    have hu : IsLocalMax (fun s => distanceSq z (t,point u e i s)/2) 0 :=
      Eventually.of_forall fun s => by dsimp only; rw [he]; exact div_le_div_of_nonneg_right (hm _) (by norm_num)
    have h := hu.hasDerivAt_eq_zero hd'.self_of_nhds
    rw [hd] at h
    exact (mul_eq_zero.mp h).resolve_left (hs u i).ne'
  simp [distance_eq e hb (hh u),hg]

theorem distance_bounds (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (ha : 0 < a) (hh : ∀ x, supp z t x ∈ Icc a b) (x : Directions n) :
    distanceSq z (t,x) ∈ Icc (a^2) (b^2) := by
  have hp (v) := ha.trans_le (hh v).1
  constructor
  · rw [distance_eq (basis B x) hb (hp x)]
    exact (pow_le_pow_left₀ ha.le (hh x).1 2).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hc : Continuous (fun v => distanceSq z (t,v)) :=
    (distance_continuous (D:={t}) (continuousOn_singleton z t)
      (by rintro s (rfl : s = t); exact hp)).comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨rfl,mem_univ _⟩)
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩ hc.continuousOn
  refine (hv (mem_univ x)).trans ?_
  dsimp only
  rw [distance_max hb hs hp (fun _ => hv (mem_univ _))]
  exact pow_le_pow_left₀ (hp v).le (hh v).2 2

def driftBound (n : ℕ) (p a b M : ℝ) := (n : ℝ)*b*(|M|+|2-p| *(b/a))

theorem driftBound_nonneg (n : ℕ) (p M : ℝ) (ha : 0 < a) (hB : 0 < b) :
    0 ≤ driftBound n p a b M := by unfold driftBound; positivity

theorem drift_bound {A : Fin n → ℝ} (p : ℝ) (hb : B.s = extSupport (z t)) (hs : B.Strict)
    (ha : 0 < a) (hh : ∀ x, supp z t x ∈ Icc a b)
    (hA : ∀ i, |A i| ≤ M) :
    drift u B (basis B u) p A ≤ driftBound n p a b M := by
  have hx := ha.trans_le (hh u).1
  have he : B.s u.val = supp z t u := by rw [hb]; exact extend_dir _ _
  have hu := (distance_bounds hb hs ha hh u).2
  rw [distance_eq (basis B u) hb hx] at hu
  have hB := hx.trans_le (hh u).2
  let g := component B.s u (basis B u)
  have hg (i) : |g i| ≤ b := by
    have hi : g i ^ 2 ≤ ∑ j, g j ^ 2 := Finset.single_le_sum (f:=fun i => g i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    apply le_of_sq_le_sq _ hB.le
    rw [sq_abs]
    exact hi.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans hu)
  have hi (i) : g i * (A i + (2-p) * (g i / B.s u.val)) ≤ b*(|M|+|2-p| *(b/a)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hg _) ?_ (abs_nonneg _) hB.le
    refine (abs_add_le _ _).trans (add_le_add ((hA i).trans (le_abs_self _)) ?_)
    rw [abs_mul,abs_div,abs_of_pos (B.positive u),he]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (hg i) hx.le).trans (div_le_div_of_nonneg_left hB.le ha (hh u).1)) (abs_nonneg _)
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,driftBound,
    mul_assoc] using! h

end Spatial
end RadiiFlow.Estimates
