module

public import RadiiFlow.Pasting
public import Mathlib.Order.Zorn

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open LabelFlow Continuation Spherical.Newton Parabolic
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
variable {n k : ℕ} {p T : ℝ} {φ : Ambient n → ℝ} {s : Ambient n → ℝ}
  {z : ℝ → Spherical.Space n}

/-- Start with a smooth solution. If every finite maximal time can be
passed, there is a solution on the whole half-line. Only compatibility
on overlapping intervals is used here. -/
theorem arbitrary_time {E : Type*} (P : ℝ → (ℝ → E) → Prop) (e : E)
    (congr : ∀ {w y T}, P T w → EqOn y w (Icc 0 T) → P T y)
    (start : ∃ T : ℝ, 0 < T ∧ ∃ w, w 0 = e ∧ ∀ t ∈ Ioo 0 T, P t w)
    (step : ∀ (T : ℝ), 0 < T → ∀ w, w 0 = e → (∀ t ∈ Ioo 0 T, P t w) →
      ∃ (R : ℝ), T < R ∧ ∃ y, EqOn y w (Ico 0 T) ∧ ∀ t ∈ Ioo 0 R, P t y) :
    ∃ z, z 0 = e ∧ ∀ t : ℝ, 0 < t → P t z := by
  classical
  let A := {q : ℝ × (ℝ → E) // 0 < q.1 ∧ q.2 0 = e ∧ ∀ t ∈ Ioo 0 q.1, P t q.2}
  let rel := fun a b : A => ∀ t ∈ Ico 0 a.val.1, t < b.val.1 → a.val.2 t = b.val.2 t
  obtain ⟨T,hT,w,hw,hpw⟩ := start
  let a₀ : A := ⟨(T,w),hT,hw,hpw⟩
  have hc : IsChain rel {a₀} := by
    intro a ha b hb hn
    exact (hn ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)).elim
  obtain ⟨M,⟨hc,hm⟩,hs⟩ := hc.exists_maxChain
  have ha₀ : a₀ ∈ M := hs (mem_singleton _)
  let d := fun a : A => a.val.1
  let D := d '' M
  have hD : T ∈ D := ⟨a₀,ha₀,rfl⟩
  have hex (t : ℝ) : ∃ v, ∀ a ∈ M, t ∈ Ico 0 (d a) → v = a.val.2 t := by
    by_cases h : ∃ b ∈ M, t ∈ Ico 0 (d b)
    · obtain ⟨b,hb,ht⟩ := h
      refine ⟨b.val.2 t, fun a ha hat => ?_⟩
      by_cases hba : b = a
      · rw [hba]
      rcases hc hb ha hba with h|h
      · exact h t ht hat.2
      · exact (h t hat ht.2).symm
    · exact ⟨e,fun a ha hat => (h ⟨a,ha,hat⟩).elim⟩
  choose z hz using hex
  have hz₀ : z 0 = e := (hz 0 a₀ ha₀ ⟨le_rfl,hT⟩).trans hw
  have hp (t : ℝ) (ht : 0 < t) (hd : ∃ r ∈ D, t < r) : P t z := by
    obtain ⟨_,⟨a,ha,rfl⟩,hr⟩ := hd
    exact congr (a.prop.2.2 t ⟨ht,hr⟩)
      (fun r hr' => hz r a ha ⟨hr'.1,hr'.2.trans_lt hr⟩)
  refine ⟨z,hz₀,fun t ht => hp t ht ?_⟩
  by_contra! h
  have hb : BddAbove D := ⟨t,h⟩
  have hS := hT.trans_le (le_csSup hb hD)
  obtain ⟨R,hR,y,he,hy⟩ := step (sSup D) hS z hz₀ (fun s hs =>
    hp s hs.1 (exists_lt_of_lt_csSup ⟨T,hD⟩ hs.2))
  let b : A := ⟨(R,y),hS.trans hR,(he (show 0 ∈ Ico 0 (sSup D) from ⟨le_rfl,hS⟩)).trans hz₀,hy⟩
  have hb' : IsChain rel (insert b M) := by
    apply hc.insert
    intro a ha _
    right
    intro r hr _
    exact (hz _ a ha hr).symm.trans (he (show r ∈ Ico 0 (sSup D) from
      ⟨hr.1,hr.2.trans_le (le_csSup hb (show d a ∈ D from ⟨a,ha,rfl⟩))⟩)).symm
  have hmem : b ∈ M := by rw [hm hb' (subset_insert _ _)]; exact mem_insert _ _
  exact hR.not_ge (le_csSup hb (show R ∈ D from ⟨b,hmem,rfl⟩))

end RadiiFlow
