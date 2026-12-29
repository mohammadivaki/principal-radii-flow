module

public import RadiiFlow.Variation
public import RadiiFlow.EstimatesRate
public import RadiiFlow.EntropyEta

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace Parabolic
open Spherical Newton
variable {n l : ℕ} {φ : Profile n} {p t : ℝ} {D : Set ℝ}
  {z : ℝ → Spherical.Space n}


open Estimates
/-- Lemma 2.4 on the whole interval of a classical solution. The constants
come from the initial data and Lemma 2.2, independently of the final time. -/
theorem uniform_rate (hkn : l+1 ≤ n) (hp : ((l : ℝ) + 1)+1 ≤ p)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ t ∈ D, 0 < t → t ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (hm : Entropy.moment (dω n) φ p (supp z 0) = Entropy.mass (dω n) φ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ D, 0 ≤ t → ∀ u,
      rate p (φ u) (supp z t u) (dens (l+1) z t u) ∈ Icc a b := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hs : Entropy.SmoothPath D (supp z) := ⟨z,hc,hd,fun _ _ => rfl⟩
  have hp₂ : 2 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨a,b,ha,hη⟩ := Entropy.lemma_2_2 (Nat.succ_pos l) hkn hp₂ hφ hφ₀ hD h₀ hs hf hm
  let q := rateOn p φ (supp z) (dens (l+1) z)
  have he := Entropy.flow_of_normalized (Nat.succ_pos l) hkn hφ hφ₀ hs hf
  have hq : ContinuousOn q (D ×ˢ univ) :=
    ((hφ.comp continuous_snd).continuousOn.mul (he.conth.rpow_const
      (fun x hx => Or.inl (he.posh _ hx.1 x.2).ne'))).mul he.contσ
  have hq₀ : Continuous (fun u => q (0,u)) :=
    hq.comp_continuous (continuous_const.prodMk continuous_id) (fun u => ⟨h₀,mem_univ _⟩)
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hq₀.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hq₀.continuousOn
  have hpos : 0 < q (0,u) :=
    mul_pos (mul_pos (hφ₀ u) (Real.rpow_pos_of_pos (he.posh _ h₀ u) _)) ((hf _ h₀).1.pos hkn u)
  refine ⟨min a (q (0,u)),max b (q (0,v)),lt_min ha hpos,?_⟩
  intro T hT hT₀ x
  have hsub := hD.ordConnected.out h₀ hT
  have H : NormalizedOn (l+1) p φ (Icc 0 T) (supp z) (dens (l+1) z) :=
    fun s hst => ⟨(hf s (hsub hst)).1, fun w =>
      ⟨((hf s (hsub hst)).2 w).1, ((hf s (hsub hst)).2 w).2.mono hsub⟩⟩
  have hin (s) (hst : s ∈ Ioc 0 T) := hi s (hsub ⟨hst.1.le,hst.2⟩) hst.1
  apply lemma_2_4_of_variation hkn hp hφ₀ H (hq.mono (prod_mono_left hsub)) _ _ _ (T,x)
    ⟨⟨hT₀,le_rfl⟩,mem_univ _⟩
  · intro w
    exact ⟨min_le_of_right_le (hu (mem_univ w)),le_max_of_le_right (hv (mem_univ w))⟩
  · intro s hst
    obtain ⟨hle,hge⟩ := hη s (interior_subset (hin s hst)) hst.1.le
    exact ⟨min_le_of_left_le hle,le_max_of_le_left hge⟩
  · intro s hst
    exact variation hf (hin s hst) (hd.differentiableAt (isOpen_interior.mem_nhds (hin s hst)))

end Parabolic
end RadiiFlow
