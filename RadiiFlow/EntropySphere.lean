module

public import RadiiFlow.EntropyDissipation
public import RadiiFlow.Basic
public import ChristoffelMinkowski.SupportModel

/-! # The divergence theorem and the entropy along the spherical flow

The Newton tensor acts on the space of smooth supports with its C² norm.
The factor dividing the elementary symmetric polynomial divides its first
variation as well. -/

@[expose] public section
noncomputable section

open Set Real Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Entropy

variable {n k : ℕ} {D : Set ℝ} {φ : Profile n} {p t : ℝ} {h σ : ℝ → Profile n}
    {c : ℝ → ℝ}

/-- Differentiability in time in the norm controlling the first two spatial derivatives. -/
def SmoothPath (D : Set ℝ) (h : ℝ → Profile n) : Prop :=
  ∃ y : ℝ → Spherical.Space n, ContinuousOn y D ∧ DifferentiableOn ℝ y (interior D) ∧
    ∀ t ∈ D, ⇑(Spherical.Space.S n (y t)) = h t

theorem prescribed_density {f s : Profile n} (hs : HasDensity k f s) (hkn : k ≤ n) :
    Prescribed k f (fun u => (n.choose k : ℝ) * s u) := by
  intro u
  obtain ⟨r, hr, he⟩ := hs u
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  exact ⟨r,hr, by dsimp only; rw [← he, sigma, mul_div_cancel₀ _ hc.ne']⟩

theorem SmoothPath.joint (hy : SmoothPath D h) (hk : 0 < k) (hkn : k ≤ n)
    (hs : ∀ t ∈ D, HasDensity k (h t) (σ t)) :
    ContinuousOn (Function.uncurry h) (D ×ˢ univ) ∧
      ContinuousOn (Function.uncurry σ) (D ×ˢ univ) := by
  obtain ⟨y,hc,_,he⟩ := hy
  let A := Spherical.Space.model n k hk
  have hx : ContinuousOn (fun z : ℝ × Sphere n => y z.1) (D ×ˢ univ) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have he' (t : ℝ) (ht : t ∈ D) : ⇑(A.S (y t)) = h t := he t ht
  have hb : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  constructor
  · apply ((A.S.continuous.comp_continuousOn hx).eval continuous_snd.continuousOn).congr
    intro z hz
    exact (congrFun (he' _ hz.1) _).symm
  · apply (((A.continuous.comp_continuousOn hx).eval continuous_snd.continuousOn).div_const
      (n.choose k : ℝ)).congr
    rintro ⟨s,u⟩ hs'
    have hm := prescribed_density (hs s hs'.1) hkn
    rw [← he' s hs'.1] at hm
    change σ s u = A.P (y s) u / (n.choose k : ℝ)
    rw [congrFun (A.prescribed _ _ hm) u, mul_div_cancel_left₀ _ hb.ne']

/-- The factor k from the divergence-free Newton tensor combines with the
variation of the first factor in the integral of h σₖ. -/
theorem sphere_variation (hk : 0 < k) (hkn : k ≤ n)
    (hy : SmoothPath D h) (H : FlowOn D φ p h σ c)
    (hs : ∀ t ∈ D, HasDensity k (h t) (σ t)) :
    FirstVariation (dω n) k D φ p h σ c := by
  obtain ⟨y,_,hd,he⟩ := hy
  let A := Spherical.Space.model n k hk
  let B : ℝ := n.choose k
  have hb : 0 < B := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have he' (s : ℝ) (hs : s ∈ D) : ⇑(A.S (y s)) = h s := he s hs
  have hp (s : ℝ) (hs' : s ∈ D) : Prescribed k (A.S (y s)) (fun u => B * σ s u) := by
    rw [he' s hs']
    exact prescribed_density (hs s hs') hkn
  have heP (s : ℝ) (hs : s ∈ D) : ⇑(A.P (y s)) = fun u => B * σ s u :=
    A.prescribed _ _ (hp s hs)
  intro t ht
  have hu := interior_subset ht
  have hdt := (hd.differentiableAt (isOpen_interior.mem_nhds ht)).hasDerivAt
  have heq : D ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hv : ⇑(A.S (deriv y t)) = rate φ p h σ c t := by
    funext u
    have hw : HasDerivAt (fun s => A.S (y s) u) (A.S (deriv y t) u) t :=
      (ContinuousMap.evalCLM (M := ℝ) ℝ u).hasFDerivAt.comp_hasDerivAt t
        (A.S.hasFDerivAt.comp_hasDerivAt t hdt)
    refine HasDerivAt.unique (hw.congr_of_eventuallyEq (f₁ := fun s => h s u) ?_)
      (H.equation t ht u)
    filter_upwards [heq] with s hst
    exact (congrFun (he' _ hst) _).symm
  obtain ⟨L,hL,⟨N⟩⟩ := A.newton (y t) ⟨_,hp t hu⟩
    ⟨0,fun u => by rw [inner_zero_left, sub_zero,congrFun (he' _ hu) u]; exact H.posh _ hu u⟩
  have hm := mixed_first_variation (area n) hdt hL (A.homogeneous _) N.symmetricVariation
  apply HasDerivAt.congr_of_eventuallyEq
    ((hm.div_const B).congr_deriv ?_)
  · filter_upwards [heq] with s hs'
    rw [he' s hs', heP s hs', pairing_scale, mul_div_cancel_left₀ _ hb.ne']
    rfl
  · rw [hv, heP t hu, pairing_scale, mul_left_comm, mul_div_cancel_left₀ _ hb.ne']
    rfl

theorem flow_of_normalized (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hy : SmoothPath D h) (H : NormalizedOn k p φ D h σ) :
    FlowOn D φ p h σ (fun s => eta (dω n) φ (h s) (σ s)) := by
  obtain ⟨hc,hs⟩ := hy.joint hk hkn (fun _ ht => (H _ ht).1)
  refine ⟨hφ,hφ₀,hc,fun s ht u => ((H s ht).2 u).1,hs,?_,?_⟩
  · exact (cont_int (F := fun s x => h s x * σ s x)
      (hc.fun_mul hs)).div_const (mass (dω n) φ)
  · intro s ht u
    exact ((H _ (interior_subset ht)).2 u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

theorem flow_of_expanding (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hy : SmoothPath D h) (H : ExpandsOn k p φ D h σ) :
    FlowOn D φ p h σ (fun _ => 0) := by
  obtain ⟨hc,hs⟩ := hy.joint hk hkn (fun _ ht => (H _ ht).1)
  refine ⟨hφ,hφ₀,hc,fun s ht u => ((H s ht).2 u).1,hs,continuousOn_const,?_⟩
  intro s ht u
  rw [mul_zero, sub_zero]
  exact ((H _ (interior_subset ht)).2 u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

/-- Lemma 2.1 for solutions of (1.4), with normalized elementary symmetric functions. -/
theorem lemma_2_1 (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hD : Convex ℝ D) (hy : SmoothPath D h) (H : NormalizedOn k p φ D h σ) :
    MonotoneOn (fun s => functional (dω n) φ k p (h s) (σ s)) D := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have HE := flow_of_normalized hk hkn hφ hφ₀ hy H
  exact HE.lemma_2_1 hD (sphere_variation hk hkn hy HE (fun _ ht => (H _ ht).1))

theorem soliton_of_entropy_stationary (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hy : SmoothPath D h) (H : NormalizedOn k p φ D h σ) (ht : t ∈ interior D)
    (he : deriv (fun s => functional (dω n) φ k p (h s) (σ s)) t = 0) :
    ∃ b, Soliton k p φ (h t) b := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have HE := flow_of_normalized hk hkn hφ hφ₀ hy H
  have hv := sphere_variation hk hkn hy HE (fun _ hs => (H _ hs).1)
  obtain ⟨b,hb⟩ := (HE.deriv_eq_zero_iff hv ht).mp he
  have hu := interior_subset ht
  have hs := (H _ hu).1
  refine ⟨b,HE.posh _ hu,?_,σ t,hs,hb⟩
  obtain ⟨u⟩ := directions_nonempty n
  exact (mul_pos (mul_pos (hφ₀ u) (Real.rpow_pos_of_pos (HE.posh _ hu u) _))
    (hs.pos hkn u)).trans_eq (hb u)

end RadiiFlow.Entropy
