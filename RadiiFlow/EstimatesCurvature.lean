module

public import RadiiFlow.EstimatesInverse

/-! # The bound for the reciprocal radius divided by h in Lemma 2.7 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open ChristoffelMinkowski

namespace RadiiFlow.Estimates

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {p k T a b Q q c E I : ℝ}

/-- The local equation on p. 10 at a spatial maximum of m = r¹¹/h.
Here f and g denote the restrictions of φ and h to the chosen great circle,
S = Θσₖ/h, D = ∂₁log σₖ, and J is the contraction in (2.2) divided by σₖ. -/
def CurvatureContact (k p c h S η m d : ℝ) : Prop :=
  ∃ (f g : ℝ → ℝ) (s x y u v J D L : ℝ),
    CircleJet f s x y ∧ CircleJet g s u v ∧ 0 < f s ∧ g s = h ∧
    h^2 * m * (1+v) = 1 ∧
    c ≤ (p+k-1) * (1 +
      deriv (deriv (fun t => f t ^ (1 / (p+k-1)))) s / f s ^ (1 / (p+k-1))) ∧
    PrincipalContraction k D J ∧ L ≤ 0 ∧
    d = L + 2*η*m - S*h^2*m^2 *
      ((k+1) + deriv (deriv (weight p f g)) s / weight p f g s +
       2 * (deriv (weight p f g) s / weight p f g s) * D + J) + (k-1)*S*m

theorem curvature_reaction {h S η m d : ℝ} (hk : 0 < k) (hp : 2 ≤ p)
    (hh : 0 < h) (hS : 0 < S) (he : CurvatureContact k p c h S η m d) :
    d ≤ -(S*h^2*c)*m^2 + ((p+k-3)*S + 2*η)*m := by
  obtain ⟨f,g,s,x,y,u,v,J,D,L,hf,hg,hf₀,hg₀,hv,hφ,hinv,hL,hd⟩ := he
  have ha := great_circle_lower hk hp hf hg hf₀ (hg₀.symm ▸ hh) hinv.bound hφ
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ S*h^2*m^2 by positivity)
  have hc : S*h^2*m^2*(1+v) = S*m := by
    calc
      _ = S*m*(h^2*m*(1+v)) := by ring
      _ = _ := by rw [hv,mul_one]
  linarith only [hd,hL,hb,congrArg (fun z => (1-k)*z) hc,
    congrArg (fun z => (p+k-3)*z) hc]

def curvatureBound (k p a q Q c E I : ℝ) :=
  max I (((p+k-3)*Q + 2*E)/(q*a^2*c))

/-- The first proof of Lemma 2.7. The estimate also covers p ≥ 2 in Remark 2.8(2).
The spatial domain can be the bundle of unit tangent vectors. -/
theorem lemma_2_7_first {m H S : ℝ × X → ℝ} {η : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (ha : 0 < a) (hq : 0 < q) (hc : 0 < c)
    (hm : ∀ z ∈ slab X T, 0 < m z) (hh : ∀ z ∈ slab X T, a ≤ H z)
    (hs : ∀ z ∈ slab X T, S z ∈ Icc q Q) (hη : ∀ t ∈ Ioc 0 T, η t ≤ E)
    (hcont : ContinuousOn m (slab X T)) (h₀ : ∀ x, m (0,x) ≤ I)
    (he : ∀ t ∈ Ioc 0 T, ∀ x, MaxAt m t x →
      ∃ d, Dt m t x d ∧ CurvatureContact k p c (H (t,x)) (S (t,x)) (η t) (m (t,x)) d) :
    ∀ z ∈ slab X T, m z ≤ curvatureBound k p a q Q c E I := by
  apply upper_barrier hcont (fun x => (h₀ x).trans (le_max_left _ _))
  intro t ht x hmax hbad
  have hz : (t,x) ∈ slab X T := ⟨⟨ht.1.le,ht.2⟩,mem_univ _⟩
  have hm₀ := hm _ hz
  have ha' := hh _ hz
  obtain ⟨hs₁,hs₂⟩ := hs _ hz
  obtain ⟨d,hd,heq⟩ := he t ht x hmax
  refine ⟨d,hd,?_⟩
  have hr := curvature_reaction (zero_lt_one.trans_le hk) hp
    (ha.trans_le ha') (hq.trans_le hs₁) heq
  have hq₁ : q*a^2*c ≤ S (t,x)*H (t,x)^2*c :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hs₁ (pow_le_pow_left₀ ha.le ha' 2) (sq_nonneg _) (hq.trans_le hs₁).le) hc.le
  have hq₂ : (p+k-3)*S (t,x) + 2*η t ≤ (p+k-3)*Q + 2*E :=
    add_le_add (mul_le_mul_of_nonneg_left hs₂ (by linarith only [hp,hk]))
      (mul_le_mul_of_nonneg_left (hη t ht) (by norm_num))
  have hbad' := (div_lt_iff₀ (show 0 < q*a^2*c by positivity)).mp
    ((le_max_right I _).trans_lt hbad)
  have htotal := hq₂.trans (hbad'.le.trans (mul_le_mul_of_nonneg_left hq₁ hm₀.le))
  linarith only [hr,mul_le_mul_of_nonneg_right htotal hm₀.le]

open Finset in
/-- Count the k-fold products containing a fixed index. Normalization introduces k/n. -/
theorem normalized_radius_bound {n j : ℕ} {r : Fin n → ℝ} {l : ℝ}
    (hj : 0 < j) (hjn : j ≤ n) (hl : 0 < l) (hr : ∀ i, l ≤ r i) (i : Fin n) :
    (j : ℝ)/n * r i * l^(j-1) ≤ sigma j r := by
  let A := (univ.erase i).powersetCard (j-1)
  have hn : 0 < n := hj.trans_le hjn
  have hc : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have hcard : A.card = (n-1).choose (j-1) := by
    simp [A,card_erase_of_mem]
  have hi {s : Finset (Fin n)} (hs : s ∈ A) : i ∉ s :=
    fun h => notMem_erase i _ ((mem_powersetCard.mp hs).1 h)
  have hinj : Set.InjOn (insert i) (A : Set (Finset (Fin n))) := by
    intro s hs t ht he
    simpa [hi hs,hi ht] using congrArg (fun z : Finset (Fin n) => z.erase i) he
  have hsub : A.image (insert i) ⊆ univ.powersetCard j := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_insert_of_notMem (hi hs),(mem_powersetCard.mp hs).2,Nat.sub_add_cancel hj]⟩
  have count : (n : ℝ) * ((n-1).choose (j-1) : ℝ) = (n.choose j : ℝ) * j := by
    have := Nat.add_one_mul_choose_eq (n-1) (j-1)
    rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hj] at this
    exact_mod_cast this
  have he : (A.card : ℝ) = (n.choose j : ℝ)*j / n := by
    rw [hcard,← count,mul_div_cancel_left₀ _ (by positivity)]
  rw [sigma,le_div_iff₀ hc]
  calc
    _ = ∑ _s ∈ A, r i * l^(j-1) := by
      rw [sum_const,nsmul_eq_mul,he]
      ring
    _ ≤ ∑ s ∈ A.image (insert i), ∏ j ∈ s, r j := by
      rw [sum_image hinj]
      apply sum_le_sum
      intro s hs
      rw [prod_insert (hi hs)]
      apply mul_le_mul_of_nonneg_left _ (hl.trans_le (hr i)).le
      simpa only [prod_const,(mem_powersetCard.mp hs).2] using
        (prod_le_prod₀ (s:=s) (f:=fun _ => l) (g:=r) (fun _ _ => hl.le) (fun j _ => hr j))
    _ ≤ pk j r := sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ => prod_nonneg (fun a _ => (hl.trans_le (hr a)).le))

/-- The lower radius bound and the bound on σₖ give both curvature bounds. -/
theorem curvature_bounds {n j : ℕ} {r : Fin n → ℝ} {L d : ℝ}
    (hj : 0 < j) (hjn : j ≤ n) (hL : 0 < L) (hd : 0 < d)
    (hr : ∀ i, 0 < r i) (hm : ∀ i, (r i)⁻¹ ≤ L) (hs : sigma j r ≤ d) (i : Fin n) :
    (r i)⁻¹ ∈ Icc (((j : ℝ)/n)*(L⁻¹)^(j-1)/d) L := by
  have hl (a : Fin n) : L⁻¹ ≤ r a := (inv_le_comm₀ hL (hr a)).mpr (hm a)
  have h := (normalized_radius_bound hj hjn (inv_pos.mpr hL) hl i).trans hs
  refine ⟨(div_le_iff₀ hd).mpr ?_,hm i⟩
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (hr i)).mpr (by linarith only [h])

end RadiiFlow.Estimates
