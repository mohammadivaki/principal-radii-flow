module

public import RadiiFlow.ReflectionGeometry

/-! # The two-point comparison on the sphere

The translation coefficient A obeys A' + ηA ≥ 0. For unnormalized flow
one can take A constant. In the normalized equation we take a multiple
of the support in any fixed direction. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Reflection

open Set Metric Filter Topology Real
open RadiiFlow.Estimates
variable {n k : ℕ} {p a b t T : ℝ} {h s : Profile n} {u v : Sphere n}

def shifted (h : Profile n) (b : ℝ) (u v : Sphere n) := h v + b * dist u v

private theorem shifted_pos (hh : ∀ u, 0 < h u) (hb : 0 ≤ b) (u v : Sphere n) :
    0 < shifted h b u v := add_pos_of_pos_of_nonneg (hh _) (mul_nonneg hb dist_nonneg)

/-- Reflect across the perpendicular bisector of the pair at a positive
maximum of the log ratio. -/
theorem rate_contact (hs : HasDensity k h s) (hh : ∀ u, 0 < h u) (hb : 0 ≤ b)
    (hm : ∀ x y, log (h x) - log (shifted h b x y) ≤ log (h u) - log (shifted h b u v))
    (hl : 0 < log (h u) - log (shifted h b u v)) (p : ℝ) :
    rate p 1 (h u) (s u) ≤
      exp ((1 + k - p) * (log (h u) - log (shifted h b u v))) *
      rate p 1 (shifted h b u v) (s v) := by
  let c := h u / shifted h b u v
  have hg := shifted_pos hh hb
  have hc : 0 < c := div_pos (hh _) (hg u v)
  have he : h u = c * shifted h b u v := (div_mul_cancel₀ _ (hg u v).ne').symm
  have hn : u ≠ v := by
    rintro rfl
    simp [shifted] at hl
  have hle (x y) : h x ≤ c * shifted h b x y := by
    have H := hm x y
    rw [← log_div (hh _).ne' (hg x y).ne',← log_div (hh _).ne' (hg u v).ne'] at H
    exact (div_le_iff₀ (hg x y)).mp ((log_le_log_iff (div_pos (hh _) (hg x y)) hc).mp H)
  have hd := density_contact hs hn hc (b := b) he hle
  calc
    _ ≤ rate p 1 (h u) (c ^ k * s v) :=
      mul_le_mul_of_nonneg_left hd (mul_pos one_pos (rpow_pos_of_pos (hh u) _)).le
    _ = _ := by
      conv_lhs => rw [he,rate_scale hc (hg u v),rpow_def_of_pos hc]
      rw [mul_comm (log c),log_div (hh u).ne' (hg u v).ne']

/-- For p ≥ 2 translating away from the origin can only decrease the speed. -/
theorem shifted_rate (hp : 2 ≤ p) (hh : ∀ u, 0 < h u) (hb : 0 ≤ b) (hs : 0 ≤ s v)
    (ha : 0 ≤ a) : rate p 1 (shifted h b u v) (s v) ≤
      (speed p 1 (h v) (s v) + a * dist u v) / shifted h b u v := by
  have hg := shifted_pos hh hb u v
  rw [le_div_iff₀ hg,← speed_eq _ _ _ hg]
  have hv : h v ≤ shifted h b u v := le_add_of_nonneg_right (mul_nonneg hb dist_nonneg)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (hh v) hv (sub_nonpos.mpr hp)) zero_le_one) hs).trans
    (le_add_of_nonneg_right (mul_nonneg ha dist_nonneg))

variable {H S : ℝ → Profile n} {η A B : ℝ → ℝ}

/-- The same comparison applies to (1.3) and (1.4) for constant weight one. -/
def Evolves (k : ℕ) (p T : ℝ) (H S : ℝ → Profile n) (η : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDensity k (H t) (S t) ∧ ∀ u, 0 < H t u ∧
    HasDerivWithinAt (fun r => H r u)
      (speed p 1 (H t u) (S t u) - H t u * η t) (Icc 0 T) t

def test (H : ℝ → Profile n) (A : ℝ → ℝ) (C : ℝ) (w : ℝ × (Sphere n × Sphere n)) :=
  exp (-C * w.1) * (log (H w.1 w.2.1) - log (shifted (H w.1) (A w.1) w.2.1 w.2.2))

private theorem log_derivative (hf : Evolves k p T H S η) (ht : t ∈ Ioc 0 T)
    (ha : 0 ≤ A t) (hd : HasDerivWithinAt A (B t - A t * η t) (Icc 0 T) t)
    (u v : Sphere n) :
    HasDerivWithinAt (fun r => log (H r u) - log (shifted (H r) (A r) u v))
      (rate p 1 (H t u) (S t u) -
        (speed p 1 (H t v) (S t v) + B t * dist u v) / shifted (H t) (A t) u v) (Iio t) t := by
  have h := (hf t ⟨ht.1.le,ht.2⟩).2
  have hg := shifted_pos (fun w => (h w).1) ha u v
  have he := ((h u).2.log (h u).1.ne').fun_sub
    (((h v).2.fun_add (hd.mul_const (dist u v))).log hg.ne')
  apply (he.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ht)).congr_deriv
  rw [speed_eq _ _ _ (h u).1]
  have hu := (h u).1.ne'
  unfold shifted at hg ⊢
  field_simp
  ring

theorem comparison (hkn : k ≤ n) (hp : 2 ≤ p)
    (hf : Evolves k p T H S η)
    (ch : ContinuousOn H.uncurry (slab (Sphere n) T))
    (cs : ContinuousOn S.uncurry (slab (Sphere n) T))
    (ca : ContinuousOn A (Icc 0 T)) (ha : ∀ t ∈ Icc 0 T, 0 ≤ A t)
    (hb : ∀ t ∈ Ioc 0 T, 0 ≤ B t)
    (hd : ∀ t ∈ Ioc 0 T, HasDerivWithinAt A (B t - A t * η t) (Icc 0 T) t)
    (hi : ∀ x y, H 0 x ≤ H 0 y + A 0 * dist x y) :
    ∀ t ∈ Icc 0 T, ∀ x y, H t x ≤ H t y + A t * dist x y := by
  let R (w : ℝ × Sphere n) := rate p 1 (H w.1 w.2) (S w.1 w.2)
  let q := 1 + (k:ℝ) - p
  have hH (t) (ht : t ∈ Icc 0 T) (x) := ((hf t ht).2 x).1
  have hg (t) (ht : t ∈ Icc 0 T) := shifted_pos (hH t ht) (ha t ht)
  have cr : ContinuousOn R (slab (Sphere n) T) :=
    (continuousOn_const.fun_mul (ch.rpow_const (fun w hw =>
      Or.inl (hH _ hw.1 _).ne'))).fun_mul cs
  obtain ⟨C,hC⟩ := (slab_compact (Sphere n) T).bddAbove_image
    (continuousOn_const.mul cr : ContinuousOn (fun w => q * R w) (slab (Sphere n) T))
  have cx : ContinuousOn (fun w : ℝ × (Sphere n × Sphere n) => H w.1 w.2.1)
      (slab (Sphere n × Sphere n) T) :=
    ch.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hw => ⟨hw.1,mem_univ _⟩)
  have cy : ContinuousOn (fun w : ℝ × (Sphere n × Sphere n) => H w.1 w.2.2)
      (slab (Sphere n × Sphere n) T) :=
    ch.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
      (fun _ hw => ⟨hw.1,mem_univ _⟩)
  have ca' : ContinuousOn (fun w : ℝ × (Sphere n × Sphere n) => A w.1)
      (slab (Sphere n × Sphere n) T) :=
    ca.comp continuous_fst.continuousOn (fun _ hw => hw.1)
  have cg : ContinuousOn (fun w : ℝ × (Sphere n × Sphere n) =>
      shifted (H w.1) (A w.1) w.2.1 w.2.2) (slab (Sphere n × Sphere n) T) :=
    cy.add (ca'.mul
      (continuous_snd.fst.dist continuous_snd.snd).continuousOn)
  have ct : ContinuousOn (test H A C) (slab (Sphere n × Sphere n) T) :=
    ((continuous_const.mul continuous_fst).rexp.continuousOn).mul
      ((cx.log (fun _ hw => (hH _ hw.1 _).ne')).sub
        (cg.log (fun _ hw => (hg _ hw.1 _ _).ne')))
  intro s hs x y
  have h0 : ∀ z, test H A C (0,z) ≤ 0 := by
    intro z
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr (log_le_log (hH 0 ⟨le_rfl,hs.1.trans hs.2⟩ _) (hi _ _)))
  suffices hh : test H A C (s,x,y) ≤ 0 by
    have hl := nonpos_of_mul_nonpos_right hh (exp_pos _)
    exact (log_le_log_iff (hH _ hs _) (hg _ hs x y)).mp (sub_nonpos.mp hl)
  refine upper_barrier ct h0 ?_ (s,x,y) ⟨hs,mem_univ _⟩
  rintro t ht ⟨u,v⟩ hm hv
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  let l := log (H t u) - log (shifted (H t) (A t) u v)
  let b := (speed p 1 (H t v) (S t v) + B t * dist u v) / shifted (H t) (A t) u v
  have hl : 0 < l := pos_of_mul_pos_right hv (exp_pos _).le
  have hr := (hf _ ht').1
  have hpos : 0 < R (t,u) := mul_pos
    (mul_pos one_pos (rpow_pos_of_pos (hH t ht' u) _)) (hr.pos hkn u)
  have he : R (t,u) ≤ exp (q * l) * b := by
    refine (rate_contact hr (hH t ht') (ha t ht') (u := u) (v := v)
      (fun x y => le_of_mul_le_mul_left (hm (x,y)) (exp_pos _)) hl p).trans ?_
    exact mul_le_mul_of_nonneg_left (shifted_rate hp (hH t ht') (ha t ht')
      (hr.pos hkn v).le (hb t ht)) (exp_pos _).le
  have hc : q * R (t,u) ≤ C := hC ⟨(t,u),⟨ht',mem_univ _⟩,rfl⟩
  have hd' : HasDerivWithinAt (fun r => exp (-C * r)) (exp (-C*t) * -C) (Iio t) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-C)).exp.hasDerivWithinAt (s := Iio t))
  refine ⟨_,hd'.mul (log_derivative hf ht (ha t ht') (hd t ht) u v),?_⟩
  change exp (-C*t) * -C * l + exp (-C*t) * (R (t,u) - b) ≤ 0
  rw [mul_assoc, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by
    linarith [rate_difference hpos he,mul_le_mul_of_nonneg_right hc hl.le])

end RadiiFlow.Reflection
