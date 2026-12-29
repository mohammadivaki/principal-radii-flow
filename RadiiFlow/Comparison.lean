module

public import RadiiFlow.Basic
public import RadiiFlow.Estimates

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow

open Estimates

variable {n k : ℕ} {p T : ℝ} {φ h g s z : Profile n}

/-- At the maximum of log h − log g the larger hypersurface touches a dilate
of the other. The exponent in the reaction term is k + 1 − p. -/
theorem rate_at_max (hs : HasDensity k h s) (hz : HasDensity k g z)
    (hh : ∀ u, 0 < h u) (hg : ∀ u, 0 < g u) (hφ : ∀ u, 0 < φ u)
    {u : Sphere n} (hm : ∀ v, Real.log (h v) - Real.log (g v) ≤
      Real.log (h u) - Real.log (g u)) (p : ℝ) :
    rate p (φ u) (h u) (s u) ≤
      Real.exp ((1 + k - p) * (Real.log (h u) - Real.log (g u))) *
      rate p (φ u) (g u) (z u) := by
  let c := h u / g u
  have hc : 0 < c := div_pos (hh _) (hg _)
  have he : h u = c * g u := (div_mul_cancel₀ _ (hg u).ne').symm
  have hle (v) : h v ≤ c * g v := by
    have H := hm v
    rw [← Real.log_div (hh _).ne' (hg _).ne', ← Real.log_div (hh _).ne' (hg _).ne'] at H
    exact (div_le_iff₀ (hg v)).mp ((Real.log_le_log_iff (div_pos (hh _) (hg _)) hc).mp H)
  have hd := hs.contact (hz.scale hc) hle he
  calc
    _ ≤ rate p (φ u) (h u) (c ^ k * z u) :=
      mul_le_mul_of_nonneg_left hd (mul_pos (hφ _) (Real.rpow_pos_of_pos (hh _) _)).le
    _ = _ := by
      conv_lhs => rw [he, rate_scale hc (hg u), Real.rpow_def_of_pos hc]
      rw [mul_comm (Real.log c), Real.log_div (hh u).ne' (hg u).ne']

theorem rate_difference {a b d : ℝ} (ha : 0 < a) (hle : a ≤ Real.exp d * b) :
    a - b ≤ d * a := by
  have h := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-d)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) ha.le]

variable {H G S Z : ℝ → Profile n}

theorem ExpandsOn.log_derivative
    (flow : ExpandsOn k p φ (Icc 0 T) H S)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (u : Sphere n) :
    HasDerivWithinAt (fun r => Real.log (H r u))
      (rate p (φ u) (H t u) (S t u)) (Iio t) t := by
  obtain ⟨hp,hd⟩ := (flow t ⟨ht.1.le,ht.2⟩).2 u
  have hd' := hd.log hp.ne'
  rw [speed_eq _ _ _ hp, mul_div_cancel_right₀ _ hp.ne'] at hd'
  exact hd'.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ico_mem_nhdsLT ht.1) fun _ hx =>
      ⟨hx.1,hx.2.le.trans ht.2⟩)

def logTest (C : ℝ) (H G : ℝ → Profile n) (w : ℝ × Sphere n) :=
  Real.exp (-C * w.1) * (Real.log (H w.1 w.2) - Real.log (G w.1 w.2))


/-- Scalar comparison for (1.3). No sign restriction on k + 1 − p is needed. -/
theorem ExpandsOn.compare (hkn : k ≤ n) (hφ : ∀ u, 0 < φ u)
    (F : ExpandsOn k p φ (Icc 0 T) H S)
    (D : ExpandsOn k p φ (Icc 0 T) G Z)
    (ch : ContinuousOn H.uncurry (slab (Sphere n) T))
    (cg : ContinuousOn G.uncurry (slab (Sphere n) T))
    (cr : ContinuousOn (fun w : ℝ × Sphere n => rate p (φ w.2) (H w.1 w.2) (S w.1 w.2))
      (slab (Sphere n) T))
    (hi : ∀ u, H 0 u ≤ G 0 u) :
    ∀ t ∈ Icc 0 T, ∀ u, H t u ≤ G t u := by
  let A := fun w : ℝ × Sphere n => rate p (φ w.2) (H w.1 w.2) (S w.1 w.2)
  let q := 1 + (k:ℝ) - p
  obtain ⟨C,hC⟩ := (slab_compact (Sphere n) T).bddAbove_image
    (continuousOn_const.mul cr : ContinuousOn (fun w => q * A w) (slab (Sphere n) T))
  have hh (w) (hw : w ∈ slab (Sphere n) T) : 0 < H.uncurry w := ((F _ hw.1).2 w.2).1
  have hg (w) (hw : w ∈ slab (Sphere n) T) : 0 < G.uncurry w := ((D _ hw.1).2 w.2).1
  have htest : ContinuousOn (logTest C H G) (slab (Sphere n) T) :=
    ((continuous_const.mul continuous_fst).rexp.continuousOn).mul
      ((ch.log (fun w hw => (hh w hw).ne')).sub (cg.log (fun w hw => (hg w hw).ne')))
  intro s hs u
  have h0 : ∀ v, logTest C H G (0,v) ≤ 0 := by
    intro v
    have hu := ((F 0 ⟨le_rfl,hs.1.trans hs.2⟩).2 v).1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (Real.log_le_log hu (hi v)))
  suffices hh' : logTest C H G (s,u) ≤ 0 by
    have hh'' := nonpos_of_mul_nonpos_right hh' (Real.exp_pos _)
    exact (Real.log_le_log_iff ((F s hs).2 u).1 ((D s hs).2 u).1).mp
      (sub_nonpos.mp hh'')
  refine upper_barrier htest h0 ?_ (s,u) ⟨hs,mem_univ _⟩
  intro t ht v hm hv
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  let b := rate p (φ v) (G t v) (Z t v)
  let l := Real.log (H t v) - Real.log (G t v)
  have hl : 0 < l := pos_of_mul_pos_right hv (Real.exp_pos _).le
  have ha : 0 < A (t,v) := mul_pos
    (mul_pos (hφ _) (Real.rpow_pos_of_pos ((F t ht').2 v).1 _))
    ((F t ht').1.pos hkn v)
  have hdiff : A (t,v) - b ≤ q * l * A (t,v) :=
    rate_difference ha (rate_at_max (F t ht').1 (D t ht').1
      (fun x => ((F t ht').2 x).1) (fun x => ((D t ht').2 x).1)
      hφ (u := v) (fun x => le_of_mul_le_mul_left (hm x) (Real.exp_pos _)) p)
  have hb : q * A (t,v) ≤ C := hC ⟨(t,v),⟨ht',mem_univ _⟩,rfl⟩
  have hd : HasDerivWithinAt (fun r => Real.exp (-C * r))
      (Real.exp (-C*t) * -C) (Iio t) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-C)).exp.hasDerivWithinAt
      (s := Iio t))
  refine ⟨_, hd.mul ((F.log_derivative ht v).sub (D.log_derivative ht v)), ?_⟩
  change Real.exp (-C*t) * -C * l + Real.exp (-C*t) * (A (t,v) - b) ≤ 0
  rw [mul_assoc, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
    linarith [mul_le_mul_of_nonneg_right hb hl.le])

theorem ExpandsOn.rate_cont (F : ExpandsOn k p φ (Icc 0 T) H S)
    (cp : Continuous φ) (ch : ContinuousOn H.uncurry (slab (Sphere n) T))
    (cs : ContinuousOn S.uncurry (slab (Sphere n) T)) :
    ContinuousOn (fun w : ℝ × Sphere n => rate p (φ w.2) (H w.1 w.2) (S w.1 w.2))
      (slab (Sphere n) T) :=
  ((cp.comp continuous_snd).continuousOn.fun_mul
    (ch.rpow_const (fun w hw => Or.inl ((F _ hw.1).2 w.2).1.ne'))).fun_mul cs

/-- Two classical support function flows with the same initial value coincide. -/
theorem ExpandsOn.unique (hkn : k ≤ n) (hφ : ∀ u, 0 < φ u) (cp : Continuous φ)
    (F : ExpandsOn k p φ (Icc 0 T) H S)
    (D : ExpandsOn k p φ (Icc 0 T) G Z)
    (ch : ContinuousOn H.uncurry (slab (Sphere n) T))
    (cg : ContinuousOn G.uncurry (slab (Sphere n) T))
    (cs : ContinuousOn S.uncurry (slab (Sphere n) T))
    (cz : ContinuousOn Z.uncurry (slab (Sphere n) T))
    (hi : H 0 = G 0) : EqOn H G (Icc 0 T) ∧ EqOn S Z (Icc 0 T) := by
  have f := F.compare hkn hφ D ch cg (F.rate_cont cp ch cs) (fun u => (congrFun hi u).le)
  have g := D.compare hkn hφ F cg ch (D.rate_cont cp cg cz) (fun u => (congrFun hi u).ge)
  have he : EqOn H G (Icc 0 T) := fun t ht => funext fun u =>
    le_antisymm (f t ht u) (g t ht u)
  refine ⟨he, fun t ht => (F t ht).1.unique ?_⟩
  rw [he ht]
  exact (D t ht).1

/-- The supercritical uniqueness result needed in §3. The critical case
leaves homotheties and is treated with the normalization in footnote 5. -/
theorem Soliton.le_of_const_le {c d : ℝ} (hh : Soliton k p φ h c) (hg : Soliton k p φ g d)
    (hp : (k : ℝ) + 1 < p) (hφ : ∀ u, 0 < φ u) (ch : Continuous h) (cg : Continuous g)
    (hle : d ≤ c) : ∀ v, h v ≤ g v := by
  obtain ⟨hh,hc,s,hs,hq⟩ := hh
  obtain ⟨hg,hd,z,hz,hr⟩ := hg
  intro v
  by_contra! hgt
  let f := fun u => Real.log (h u) - Real.log (g u)
  have cf : Continuous f :=
    (ch.log (fun u => (hh u).ne')).sub (cg.log (fun u => (hg u).ne'))
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨v,mem_univ _⟩ cf.continuousOn
  have hu : 0 < f u := lt_of_lt_of_le (sub_pos.mpr (Real.log_lt_log (hg v) hgt))
    (hm (mem_univ v))
  have hs' := rate_at_max hs hz hh hg hφ (u := u) (fun x => hm (mem_univ x)) p
  rw [hq, hr] at hs'
  have he : Real.exp ((1 + k - p) * f u) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hu)
  exact (not_lt_of_ge (hle.trans hs')) (mul_lt_of_lt_one_left hd he)

end RadiiFlow
