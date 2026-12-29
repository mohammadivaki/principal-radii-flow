module

public import RadiiFlow.LossLocalProblem
public import ChristoffelMinkowski.LabelFlowResponse

/-! # Uniqueness at the weakly convex profile

In the great-circle argument of ChristoffelMinkowski.LabelFlow we increase
the exponent by an upper bound for the potential in the linearization of
φ h^(2-p) σₖ. This controls the full zeroth-order coefficient.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Spherical.Newton ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace RadiiFlow.LossLocal.Setup

open RadiiFlow.Local

variable {n j : ℕ} {u : Directions n} {s φ f g : Ambient n → ℝ}
    {α : ℝ≥0} {p T c : ℝ} (D : Setup α j p φ s T c)
    {w : ℝ → Ambient n → ℝ} {F : Round n α T}

include D

private theorem angular_max {a : ℝ} (hf : ContDiffAt ℝ 2 f u.val)
    (hm : ∀ y : Directions n, a * f y.val ≤ a * f u.val) :
    a * angular (symbol j p φ (state s u.val)) f u.val ≤
      Short.trace (symbol j p φ (state s u.val)) * (a * f u.val) := by
  obtain ⟨l,hl,hl'⟩ := D.data.principal
  obtain ⟨b,r,hb,hA,hr⟩ := hl' u
  have hq : 0 < multiplier (j+1) p φ (state s u.val) :=
    div_pos (mul_pos (D.posφ u) (Real.rpow_pos_of_pos (D.data.pos u) _))
      (Nat.cast_pos.mpr (Nat.choose_pos D.dim))
  rw [representation j p φ hb hA,weighted_angular,weighted_trace,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hn : ⟪b i,b i⟫ = 1 := by rw [hb.orth,ite_eq_left rfl]
  have hu : b i ∈ sphere (0:Ambient n) 1 := by
    rw [mem_sphere,dist_zero_right,frame_unit hb i]
  rw [hn,mul_one,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (LabelFlow.form_max hf ⟨_,hu⟩ (hb.normal i) hm)
    (mul_nonneg hq.le (hl.le.trans (hr i)))

private theorem operator_sub (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val) :
    angular (symbol j p φ (state s u.val)) (fun y => f y - g y) u.val +
        potential (j+1) p φ (state s u.val) * (f u.val - g u.val) =
      (angular (symbol j p φ (state s u.val)) f u.val +
        potential (j+1) p φ (state s u.val) * f u.val) -
      (angular (symbol j p φ (state s u.val)) g u.val +
        potential (j+1) p φ (state s u.val) * g u.val) := by
  obtain ⟨b,r,hb,hA,_⟩ := D.data.principal.choose_spec.2 u
  have he {v : Ambient n → ℝ} (hv : ContDiffAt ℝ 2 v u.val) :=
    linearization j p D.datum.contDiffAt hb hA
      ((D.data.smooth u).of_le (by simp)) (D.data.pos u) hv
  rw [← he hf,← he hg,← map_sub,← LabelFlow.variation_sub hf hg]
  exact (he (hf.sub hg)).symm

private theorem signed_bound (w0 : ∀ u : Directions n, w 0 u.val = 0)
    (spatial : ∀ t : Icc (0:ℝ) T, ∀ u : Directions n, ContDiffAt ℝ 2 (w t) u.val)
    (hw : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val))
    (rate : ∀ u : Directions n, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (fun r => w r u.val)
      (angular (symbol j p φ (state s u.val)) (w t) u.val +
        potential (j+1) p φ (state s u.val) * w t u.val) (Icc 0 T) t)
    (a : ℝ) (t : Icc (0:ℝ) T) (u : Directions n) : a * w t u.val ≤ 0 := by
  obtain ⟨l,M,_,_,hA,hV⟩ := D.data.coefficients (φ:=φ) (fun _ => D.datum.contDiffAt)
    D.posφ D.dim p D.exponent D.exponent_lt.le
  obtain ⟨v,hv,hv'⟩ := hV T
  let C := ((n:ℝ) + 1) * M + 1 + M
  let H := fun q : Directions n × Icc (0:ℝ) T =>
    Real.exp (-C * q.2) * (a * w q.2 q.1.val)
  have hc : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtypeVal.comp continuous_snd))).mul (continuous_const.mul hw)
  obtain ⟨⟨y,r⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (Directions n × Icc (0:ℝ) T)).Nonempty from
      ⟨(u,⟨0,le_rfl,D.time.le⟩),mem_univ _⟩) hc.continuousOn
  by_contra! hpos
  have hm' : 0 < H (y,r) :=
    (mul_pos (Real.exp_pos _) hpos).trans_le (hm (mem_univ (u,t)))
  have hr : 0 < (r:ℝ) := by
    rcases r.prop.1.eq_or_lt with he | he
    · simp [H,← he,w0] at hm'
    exact he
  have hw' : 0 < a * w r y.val := pos_of_mul_pos_right hm' (Real.exp_pos _).le
  have hmax (z : Directions n) : a * w r z.val ≤ a * w r y.val :=
    le_of_mul_le_mul_left (hm (mem_univ (z,r))) (Real.exp_pos _)
  have hpot : potential (j+1) p φ (state s y.val) ≤ M := by
    have hu := (Real.le_norm_self _).trans ((v.norm_apply_le (slabMk y r)).trans hv)
    rw [hv',space_slabMk] at hu
    exact hu
  have hb : a * (angular (symbol j p φ (state s y.val)) (w r) y.val +
      potential (j+1) p φ (state s y.val) * w r y.val) < C * (a * w r y.val) := by
    rw [mul_add,mul_left_comm a (potential _ _ _ _)]
    unfold C
    rw [add_mul]
    exact add_lt_add_of_lt_of_le ((D.angular_max (spatial r y) hmax).trans_lt
      (mul_lt_mul_of_pos_right (LabelFlow.trace_upper hA y) hw'))
      (mul_le_mul_of_nonneg_right hpot hw'.le)
  have hd := ((hasDerivAt_id' (r:ℝ)).const_mul (-C)).exp
  rw [mul_one] at hd
  have hs := hd.hasDerivWithinAt.mul ((rate y r).const_mul a)
  have hn := LabelFlow.left_time_derivative ⟨hr,r.prop.2⟩ hs
    (fun s hs => hm (mem_univ (y,⟨s,hs⟩)))
  linarith only [hn,mul_lt_mul_of_pos_left hb (Real.exp_pos (-C * r))]

/-- A classical solution with the prescribed trace and forcing gives D.W F
on the sphere, including its first and second tangential derivatives. -/
theorem response_unique (w0 : ∀ u : Directions n, w 0 u.val = 0)
    (spatial : ∀ t : Icc (0:ℝ) T, ∀ u : Directions n, ContDiffAt ℝ 2 (w t) u.val)
    (hw : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val))
    (rate : ∀ u : Directions n, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (fun r => w r u.val)
      (angular (symbol j p φ (state s u.val)) (w t) u.val +
        potential (j+1) p φ (state s u.val) * w t u.val + F (slabMk u t)) (Icc 0 T) t)
    (x : Directions n) (t : Icc (0:ℝ) T) :
    D.W F (slabMk x t) = variation (w t) x.val := by
  obtain ⟨v,h0,hv,hv'⟩ := D.solve.solve F
  have hc : Continuous (fun q : Directions n × Icc (0:ℝ) T => v q.2 q.1.val) := by
    apply (((D.W F).continuous.comp continuous_slabMk).snd.fst).congr
    rintro ⟨u,r⟩
    change (D.W F (slabMk u r)).2.1 = v r u.val
    rw [(hv' u r).1]
    rfl
  have he (r : Icc (0:ℝ) T) (y : Directions n) : v r y.val - w r y.val = 0 := by
    have hi (a : ℝ) : a * (v r y.val - w r y.val) ≤ 0 := by
      apply D.signed_bound (w := fun s z => v s z - w s z) _ _ _ _ a r y
      · intro u
        rw [h0,w0,Pi.zero_apply,sub_zero]
      · exact fun s u => (hv s).contDiffAt.sub (spatial s u)
      · exact hc.sub hw
      · intro u s
        rw [D.operator_sub (hv s).contDiffAt (spatial s u)]
        exact ((hv' u s).2.sub (rate u s)).congr_deriv (add_sub_add_right_eq_sub _ _ _)
    linarith [hi 1,hi (-1)]
  rw [(hv' x t).1]
  exact LabelFlow.variation_congr (hv t).contDiffAt (spatial t x) (fun u => sub_eq_zero.mp (he t u))

end RadiiFlow.LossLocal.Setup
