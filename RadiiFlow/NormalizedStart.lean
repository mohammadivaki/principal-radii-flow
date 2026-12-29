module

public import RadiiFlow.Slab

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

theorem NormalizedOn.restrict {D J : Set ℝ} {f : Profile n} {H S : ℝ → Profile n}
    (F : NormalizedOn k p f D H S) (h : J ⊆ D) : NormalizedOn k p f J H S :=
  fun t ht => ⟨(F t (h ht)).1,fun u =>
    ⟨((F t (h ht)).2 u).1,((F t (h ht)).2 u).2.mono h⟩⟩

theorem reparametrize_jets {T' : ℝ} {g h : ℝ → Ambient n → ℝ} {a b : ℝ → ℝ}
    (hg : Mixed 0 T (offZero n) g) (ha : ContinuousOn a (Icc 0 T'))
    (hm : MapsTo a (Icc 0 T') (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T'))
    (he : ∀ t ∈ Icc 0 T', ∀ x, h t x = b t * g (a t) x) :
    Mixed 0 T' (offZero n) h := by
  have heq (t) (ht : t ∈ Icc 0 T') : h t = b t • g (a t) := funext (he t ht)
  refine ⟨hg.domain,fun t ht => ?_,fun m => ?_⟩
  · rw [heq t ht]
    exact contDiffOn_const.smul (hg.slices _ (hm ht))
  rw [WithTop.coe_zero,contDiffOn_zero]
  have hc : ContinuousOn (fun p : ℝ × Ambient n => a p.1) (Icc 0 T' ×ˢ offZero n) :=
    ha.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have hc' : ContinuousOn (fun p : ℝ × Ambient n => b p.1) (Icc 0 T' ×ˢ offZero n) :=
    hb.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  apply (hc'.smul ((hg.jets m).continuousOn.comp (hc.prodMk continuous_snd.continuousOn)
    (fun _ hx => ⟨hm hx.1,hx.2⟩))).congr
  intro q hq
  dsimp only [Pi.smul_apply,Function.comp_apply]
  rw [heq q.1 hq.1,iteratedFDeriv_const_smul_apply
    (((hg.slices _ (hm hq.1)).contDiffAt (hg.domain.mem_nhds hq.2)).of_le (by simp))]
  rfl

/-- Smooth local normalized flow with initial value given by (1.2). -/
theorem normalized_start (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Directions n, 0 < φ u.val)
    (hs : Smooth s) (hpos : ∀ u : Directions n, 0 < s u.val)
    (hstrict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < form s u.val v.val v.val) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : ℝ → Spherical.Space n, Slab k p φ T z ∧
      ∀ u : Sphere n, supp z 0 u =
        factor p (fun v => φ v.val) (fun v => s v.val) * s u.val := by
  obtain ⟨T,hT,H,S,h₀,hm,F,ch,cs,hj⟩ := Local.initial_jets hk hkn p hφ hφ₀ hs hpos hstrict
  obtain ⟨τ,U,V,ht,hτ,_,_,he,hy,hf,r,b,cr,mr,cb,hr⟩ :=
    normalized_path hk hkn hT F hφ.cont hφ₀ ch cs (hm.path hT)
  obtain ⟨z,cz,ez,hz⟩ := hf.lift hk hkn hy
  have hs' : Icc 0 (τ T/2) ⊆ Ico 0 (τ T) :=
    fun t ht => ⟨ht.1,lt_of_le_of_lt ht.2 (half_lt_self hτ)⟩
  refine ⟨τ T/2, half_pos hτ,z,⟨cz.mono hs',?_,hz.restrict hs'⟩,?_⟩
  · exact reparametrize_jets hj (cr.mono hs')
      (fun _ hx => Ico_subset_Icc_self (mr (hs' hx))) (cb.mono hs') (fun t h x =>
        (congrFun (ez (hs' h)) (directionOf x)).trans (hr t (hs' h) _))
  · have hh := (he 0 ⟨le_rfl,hT.le⟩).1
    rw [ht] at hh
    intro u
    rw [ez (show (0:ℝ) ∈ Ico 0 (τ T) from ⟨le_rfl,hτ⟩),hh,rescaled,h₀]

end RadiiFlow
