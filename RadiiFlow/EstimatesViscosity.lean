module

public import RadiiFlow.EstimatesCurvature
public import RadiiFlow.EstimatesDiagonal

/-! # The second proof of Lemma 2.7 by lower supports -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace RadiiFlow.Estimates

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {p k T a q Q c E I : ℝ} {n : ℕ}

/-- An earliest contact with a constant lower barrier. -/
theorem first_contact {F : ℝ × X → ℝ} {ξ : ℝ}
    (hc : ContinuousOn F (slab X T)) (h₀ : ∀ x, ξ < F (0,x))
    {z : ℝ × X} (hz : z ∈ slab X T) (hz' : F z ≤ ξ) :
    ∃ t ∈ Ioc 0 T, ∃ x, F (t,x) = ξ ∧ ∀ w ∈ slab X t, ξ ≤ F w := by
  let A := {w ∈ slab X T | F w ≤ ξ}
  have hA : IsCompact A :=
    (slab_compact X T).of_isClosed_subset
      (((isClosed_Icc (a:=(0:ℝ)) (b:=T)).prod (isClosed_univ (X:=X))).isClosed_le
        hc continuousOn_const) (fun _ hw => hw.1)
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,hm⟩ := hA.exists_isMinOn ⟨z,hz,hz'⟩
    (continuous_fst.continuousOn : ContinuousOn (fun w : ℝ × X => w.1) A)
  have ht' : 0 < t := by
    refine lt_of_le_of_ne (show 0 ≤ t from ht.1.1) ?_
    rintro rfl
    exact (h₀ x).not_ge hx
  have hh (w : ℝ × X) (hw : w ∈ slab X t) : ξ ≤ F w := by
    by_contra! h
    have hw' : w ∈ slab X T := ⟨⟨hw.1.1,hw.1.2.trans ht.1.2⟩,hw.2⟩
    have htw : t ≤ w.1 := hm (show w ∈ A from ⟨hw',h.le⟩)
    have hseg : ContinuousOn (fun s => F (s,w.2)) (Icc 0 w.1) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hs => ⟨⟨hs.1,hs.2.trans hw'.1.2⟩,mem_univ _⟩)
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hw.1.1 hseg
      (show ξ ∈ Icc (F (w.1,w.2)) (F (0,w.2)) from ⟨h.le,(h₀ w.2).le⟩)
    have hts : t ≤ s := hm (show (s,w.2) ∈ A from
      ⟨⟨⟨hs.1,hs.2.trans hw'.1.2⟩,mem_univ _⟩,hs'.le⟩)
    have hsw : s = w.1 := hs.2.antisymm (hw.1.2.trans hts)
    exact h.ne (by simpa [hsw] using hs')
  exact ⟨t,⟨ht',ht.1.2⟩,x,hx.antisymm (hh _ ⟨⟨ht'.le,le_rfl⟩,mem_univ _⟩),hh⟩

open Finset in
/-- In a principal frame the first group M consists of the repeated least radii.
Here wᵦ = ∇ₐr₁ᵦ and l = ∇ₐξ − λ₁∇ₐh. -/
theorem remainder_row {M : Finset (Fin n)} {i : Fin n} {r w : Fin n → ℝ} {h l : ℝ}
    (hi : i ∈ M) (hr : 0 < r i) (hh : 0 < h) (hl : h*w i = l)
    (hz : ∀ j ∈ M, j ≠ i → w j = 0) (hg : ∀ j ∉ M, r i < r j) :
    0 ≤ (∑ j ∈ Mᶜ, (w j)^2/(r j-r i)) - (∑ j, (w j)^2/r j) + l^2/(r i*h^2) := by
  have he : (∑ j ∈ M, (w j)^2/r j) = l^2/(r i*h^2) := by
    rw [sum_eq_single_of_mem i hi (fun j hj hji => by simp [hz j hj hji]),← hl]
    field_simp
  have hu : (∑ j ∈ Mᶜ, (w j)^2/r j) ≤ ∑ j ∈ Mᶜ, (w j)^2/(r j-r i) := by
    apply sum_le_sum
    intro j hj
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr (hg j (mem_compl.mp hj)))
      (sub_le_self _ hr.le)
  rw [← sum_add_sum_compl M (fun j => (w j)^2/r j),he]
  linarith only [hu]

/-- The nonnegative remainder R on p. 12 after applying Codazzi. -/
def remainder (M : Finset (Fin n)) (i : Fin n) (r l W : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (h : ℝ) :=
  ∑ a, W a * ((∑ j ∈ Mᶜ, (w a j)^2/(r j-r i)) -
    (∑ j, (w a j)^2/r j) + (l a)^2/(r i*h^2))

theorem remainder_nonneg {M : Finset (Fin n)} {i : Fin n} {r l W : Fin n → ℝ}
    {w : Fin n → Fin n → ℝ} {h : ℝ} (hi : i ∈ M) (hr : 0 < r i)
    (hh : 0 < h) (hl : ∀ a, h*w a i = l a)
    (hz : ∀ a, ∀ j ∈ M, j ≠ i → w a j = 0) (hg : ∀ j ∉ M, r i < r j)
    (hw : ∀ a, 0 ≤ W a) : 0 ≤ remainder M i r l W w h :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (remainder_row hi hr hh (hl a) (hz a) hg)

/-- The gap and gradient terms from differentiating a constant lower support. -/
def lowerSupportTerms (M : Finset (Fin n)) (i : Fin n) (r l W : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (h : ℝ) :=
  ∑ a, W a * ((∑ j ∈ Mᶜ, (w a j)^2/(r j-r i)) + (l a)^2/(r i*h^2))

def weights (j : ℕ) (r : Fin n → ℝ) (a : Fin n) :=
  linearRatio j r (Pi.single a 1)

/-- Separate the inverse-form correction in (2.2) from the remainder R. -/
theorem split_remainder (j : ℕ) (M : Finset (Fin n)) (i : Fin n) (r l : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (h : ℝ) :
    2 * lowerSupportTerms M i r l (weights j r) w h + densitySecond j r w =
    2 * remainder M i r l (weights j r) w h + densityQuadratic j r w := by
  rw [densityQuadratic,← add_assoc,add_comm (2 * remainder ..),add_comm _ (densitySecond ..),
    add_assoc]
  congr 1
  unfold lowerSupportTerms remainder weights linearRatio densityFirst
  rw [ChristoffelMinkowski.GuanMa.derivative_sum,Finset.sum_div,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ChristoffelMinkowski.Spherical.Newton.diagonal,correction,
    ChristoffelMinkowski.Spherical.Newton.diag,ite_true]
  ring

/-- The viscosity inequality at a constant lower support ξ, before (2.2).
By Codazzi the matrix w is symmetric. -/
def ViscosityContact (n : ℕ) (k p c h S η ξ : ℝ) : Prop :=
  ∃ (j : ℕ) (M : Finset (Fin n)) (i : Fin n) (r l : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (f g : ℝ → ℝ) (s x y u v : ℝ),
    0 < j ∧ j ≤ n ∧ k = j ∧ i ∈ M ∧ (∀ a, 0 < r a) ∧ (∀ a b, w a b = w b a) ∧
    (∀ a, h*w a i = l a) ∧ (∀ a, ∀ b ∈ M, b ≠ i → w a b = 0) ∧ (∀ b ∉ M, r i < r b) ∧
    CircleJet f s x y ∧ CircleJet g s u v ∧ 0 < f s ∧ g s = h ∧ ξ = h^2*(1+v) ∧
    c ≤ (p+k-1) * (1 +
      deriv (deriv (fun t => f t ^ (1 / (p+k-1)))) s / f s ^ (1 / (p+k-1))) ∧
    S*h^2 * ((k+1) + deriv (deriv (weight p f g)) s / weight p f g s +
       2 * (deriv (weight p f g) s / weight p f g s) * densityFirst j r w +
       (2 * lowerSupportTerms M i r l (weights j r) w h + densitySecond j r w))
      ≤ ((k-1)*S+2*η)*ξ

theorem eq_2_4_constant {h S η ξ : ℝ} (hk : 0 < k) (hp : 2 ≤ p)
    (hh : 0 < h) (hS : 0 < S) (he : ViscosityContact n k p c h S η ξ) :
    S*h^2*c ≤ ((p+k-3)*S+2*η)*ξ := by
  obtain ⟨j,M,i,r,l,w,f,g,s,x,y,u,v,hj,hjn,rfl,hi,hr,hs,hl,hz,hgap,hf,hg,hf₀,hg₀,hξ,hφ,hub⟩ := he
  have hw (a) : 0 ≤ weights j r a := by
    cases j with
    | zero => omega
    | succ j =>
      apply linearRatio_nonneg hjn hr
      intro b
      by_cases he : b = a <;> simp [he]
  have hR := remainder_nonneg hi (hr i) hh hl hz hgap hw
  have ha := great_circle_lower hk hp hf hg hf₀ (hg₀.symm ▸ hh) (eq_2_2_sigma hj hjn hr hs) hφ
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ S*h^2 by positivity)
  rw [split_remainder,hξ] at hub
  rw [hξ]
  linarith only [hb,mul_nonneg (show 0 ≤ S*h^2 by positivity) hR,hub]

def lowerRadiusTest (k p a q Q c E I : ℝ) :=
  1/2 * min (q*a^2*c / ((p+k-3)*Q+2*E)) I

theorem lemma_2_7_second {m H S : ℝ × X → ℝ} {η : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (ha : 0 < a) (hq : 0 < q) (hQ : 0 < Q)
    (hc : 0 < c) (hE : 0 < E) (hI : 0 < I)
    (hh : ∀ z ∈ slab X T, a ≤ H z) (hs : ∀ z ∈ slab X T, S z ∈ Icc q Q)
    (hη : ∀ t ∈ Ioc 0 T, η t ≤ E)
    (hcont : ContinuousOn m (slab X T)) (h₀ : ∀ x, I ≤ m (0,x))
    (he : ∀ t ∈ Ioc 0 T, ∀ x, ∀ ξ : ℝ, m (t,x) = ξ → (∀ w ∈ slab X t, ξ ≤ m w) →
      ViscosityContact n k p c (H (t,x)) (S (t,x)) (η t) ξ) :
    ∀ z ∈ slab X T, lowerRadiusTest k p a q Q c E I < m z := by
  have hk' : 0 ≤ p+k-3 := by linarith only [hp,hk]
  let ξ := lowerRadiusTest k p a q Q c E I
  have hP : 0 < (p+k-3)*Q + 2*E := by positivity
  have hξ : 0 < ξ := by unfold ξ lowerRadiusTest; positivity
  have hξI : ξ < I := by
    unfold ξ lowerRadiusTest
    linarith only [hI,min_le_right (q*a^2*c / ((p+k-3)*Q+2*E)) I]
  intro z hz
  by_contra! hb
  obtain ⟨t,ht,x,hx,hm⟩ := first_contact hcont (fun x => hξI.trans_le (h₀ x)) hz hb
  have hz' : (t,x) ∈ slab X T := ⟨⟨ht.1.le,ht.2⟩,mem_univ _⟩
  have ha' := hh _ hz'
  obtain ⟨hs₁,hs₂⟩ := hs _ hz'
  have hu := eq_2_4_constant (zero_lt_one.trans_le hk) hp
    (ha.trans_le ha') (hq.trans_le hs₁) (he t ht x ξ hx hm)
  have hq₁ : q*a^2*c ≤ S (t,x)*H (t,x)^2*c :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hs₁ (pow_le_pow_left₀ ha.le ha' 2) (sq_nonneg _) (hq.trans_le hs₁).le) hc.le
  have hq₂ := add_le_add (mul_le_mul_of_nonneg_left hs₂ hk')
    (mul_le_mul_of_nonneg_left (hη t ht) (by norm_num : (0:ℝ) ≤ 2))
  have hratio := (div_le_iff₀' hP).mpr
    (hq₁.trans (hu.trans (mul_le_mul_of_nonneg_right hq₂ hξ.le)))
  have hmin : 2*ξ ≤ q*a^2*c / ((p+k-3)*Q+2*E) := by
    unfold ξ lowerRadiusTest
    linarith only [min_le_left (q*a^2*c / ((p+k-3)*Q+2*E)) I]
  linarith only [hratio,hmin,hξ]

end RadiiFlow.Estimates
