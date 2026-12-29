module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

/-! # The maximum principle on a compact spatial domain and Lemma 2.4 -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace RadiiFlow.Estimates

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {T t B : ℝ} {F : ℝ × X → ℝ}

def slab (X : Type*) (T : ℝ) : Set (ℝ × X) := Icc 0 T ×ˢ univ

def MaxAt (F : ℝ × X → ℝ) (t : ℝ) (x : X) : Prop := ∀ y, F (t,y) ≤ F (t,x)

def MinAt (F : ℝ × X → ℝ) (t : ℝ) (x : X) : Prop := ∀ y, F (t,x) ≤ F (t,y)

def Dt (F : ℝ × X → ℝ) (t : ℝ) (x : X) (d : ℝ) : Prop :=
  HasDerivWithinAt (fun s => F (s,x)) d (Iio t) t

theorem slab_compact (X : Type*) [TopologicalSpace X] [CompactSpace X] (T : ℝ) :
    IsCompact (slab X T) := isCompact_Icc.prod isCompact_univ

omit [TopologicalSpace X] [CompactSpace X] in
theorem max_derivative {d : ℝ} {x : X} (ht : 0 < t)
    (hmax : ∀ s ∈ Icc 0 t, F (s,x) ≤ F (t,x)) (hd : Dt F t x d) : 0 ≤ d := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp hd
  apply ge_of_tendsto h
  filter_upwards [Ico_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1,hs.2.le⟩))
    (sub_nonpos.mpr hs.2.le)

/-- The perturbation by εt also treats vanishing reaction terms. -/
theorem upper_barrier (hc : ContinuousOn F (slab X T))
    (h₀ : ∀ x, F (0,x) ≤ B)
    (he : ∀ t ∈ Ioc 0 T, ∀ x, MaxAt F t x → B < F (t,x) →
      ∃ d, Dt F t x d ∧ d ≤ 0) : ∀ z ∈ slab X T, F z ≤ B := by
  intro z hz
  by_contra! h
  obtain ⟨ε,hε,hzε⟩ := exists_pos_mul_lt (sub_pos.mpr h) z.1
  let G : ℝ × X → ℝ := fun w => F w - w.1 * ε
  have hcG : ContinuousOn G (slab X T) :=
    hc.sub (continuous_fst.continuousOn.mul continuousOn_const)
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hm⟩ := (slab_compact X T).exists_isMaxOn ⟨z,hz⟩ hcG
  have htG : B < G (t,x) := lt_of_lt_of_le (by dsimp [G]; linarith) (hm hz)
  have ht' : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    simp [G] at htG
    exact (h₀ x).not_gt htG
  have hFt : B < F (t,x) := by
    dsimp [G] at htG
    exact lt_of_lt_of_le htG (sub_le_self _ (mul_nonneg ht'.le hε.le))
  have hs : MaxAt F t x := by
    intro y
    have := hm (show (t,y) ∈ slab X T from ⟨ht,mem_univ _⟩)
    exact (sub_le_sub_iff_right (t * ε)).mp this
  obtain ⟨d,hd,hd'⟩ := he t ⟨ht',ht.2⟩ x hs hFt
  have hGd : Dt G t x (d - ε) := by
    have hlin : HasDerivWithinAt (fun s : ℝ => s * ε) ε (Iio t) t := by
      have hl := (hasDerivAt_id' t).mul_const ε
      rw [one_mul] at hl
      exact hl.hasDerivWithinAt
    exact HasDerivWithinAt.sub hd hlin
  have := max_derivative ht' (fun s hs =>
    hm (show (s,x) ∈ slab X T from ⟨⟨hs.1,hs.2.trans ht.2⟩,mem_univ _⟩)) hGd
  linarith

theorem lower_barrier (hc : ContinuousOn F (slab X T))
    (h₀ : ∀ x, B ≤ F (0,x))
    (he : ∀ t ∈ Ioc 0 T, ∀ x, MinAt F t x → F (t,x) < B →
      ∃ d, Dt F t x d ∧ 0 ≤ d) : ∀ z ∈ slab X T, B ≤ F z := by
  have hu : ∀ z ∈ slab X T, (-F) z ≤ -B := by
    apply upper_barrier hc.neg (fun x => neg_le_neg (h₀ x))
    intro t ht x hm hx
    obtain ⟨d,hd,hd'⟩ := he t ht x (fun y => neg_le_neg_iff.mp (hm y)) (neg_lt_neg_iff.mp hx)
    exact ⟨-d,HasDerivWithinAt.neg hd,neg_nonpos.mpr hd'⟩
  exact fun z hz => neg_le_neg_iff.mp (hu z hz)

/-- Equation (2.1) at a spatial extremum. The drift vanishes there. -/
def reaction (k p η q : ℝ) := (1 + k - p) * q ^ 2 + (p - k - 1) * η * q

/-- Lemma 2.4. Here q = φ h^(1-p) σₖ. The initial bounds include the range of η. -/
theorem lemma_2_4 {a b k p : ℝ} {η : ℝ → ℝ} (hp : k + 1 ≤ p)
    (hc : ContinuousOn F (slab X T)) (hq : ∀ z ∈ slab X T, 0 < F z)
    (h₀ : ∀ x, F (0,x) ∈ Icc a b) (hη : ∀ t ∈ Ioc 0 T, η t ∈ Icc a b)
    (he : ∀ t ∈ Ioc 0 T, ∀ x, ∃ d L, Dt F t x d ∧
      d = L + reaction k p (η t) (F (t,x)) ∧
      (MaxAt F t x → L ≤ 0) ∧ (MinAt F t x → 0 ≤ L)) :
    ∀ z ∈ slab X T, F z ∈ Icc a b := by
  have hr (q e : ℝ) : reaction k p e q = (p - (k+1)) * q * (e-q) := by
    unfold reaction
    ring
  have hf (t) (ht : t ∈ Ioc 0 T) (x : X) : 0 ≤ (p - (k+1)) * F (t,x) :=
    mul_nonneg (sub_nonneg.mpr hp) (hq _ ⟨⟨ht.1.le,ht.2⟩,mem_univ _⟩).le
  have h₁ : ∀ z ∈ slab X T, a ≤ F z := by
    apply lower_barrier hc (fun x => (h₀ x).1)
    intro t ht x hm hx
    obtain ⟨d,L,hd,hd',_,hl⟩ := he t ht x
    rw [hr] at hd'
    exact ⟨d,hd,hd' ▸ add_nonneg (hl hm)
      (mul_nonneg (hf t ht x) (sub_nonneg.mpr (hx.le.trans (hη t ht).1)))⟩
  have h₂ : ∀ z ∈ slab X T, F z ≤ b := by
    apply upper_barrier hc (fun x => (h₀ x).2)
    intro t ht x hm hx
    obtain ⟨d,L,hd,hd',hl,_⟩ := he t ht x
    rw [hr] at hd'
    exact ⟨d,hd,hd' ▸ add_nonpos (hl hm)
      (mul_nonpos_of_nonneg_of_nonpos (hf t ht x)
        (sub_nonpos.mpr ((hη t ht).2.trans hx.le)))⟩
  exact fun z hz => ⟨h₁ z hz,h₂ z hz⟩

end RadiiFlow.Estimates
