module

public import RadiiFlow.LossFlow
public import ChristoffelMinkowski.NewtonRecursion

/-! # Ellipticity at the degenerate initial profile

For k < n the k−1 factors in one term of each Newton coefficient can all
be chosen among the parallel radii. This gives a common lower bound for
the coefficients at the initial profile and its strictly convex perturbations. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss
open Real Set Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical.Newton

theorem parallel_continuous : ContinuousOn (parallelRadius profile) (Icc (-(π/2)) (π/2)) := by
  intro θ hθ
  have hh : |θ| ≤ π/2 := abs_le.mpr hθ
  rcases hh.eq_or_lt with h | h
  · obtain ⟨c,hc⟩ := profile_affine_at_pole h
    have he : parallelRadius profile =ᶠ[𝓝 θ] fun _ => 1 := by
      have hcf : profile =ᶠ[𝓝 θ] (fun b => 1 + c * sin b) := hc
      filter_upwards [hc,hcf.deriv,hcf.deriv.deriv] with b hb hd hd'
      have hf : deriv (fun z => 1 + c * sin z) = fun z => c * cos z := by
        funext z; exact (((hasDerivAt_sin z).const_mul c).const_add 1).deriv
      rw [hf] at hd hd'
      rw [parallelRadius]
      split
      · rw [meridian,hb,hd',((hasDerivAt_cos b).const_mul c).deriv]
        ring
      next h' =>
        rw [transverse,hd,hb,tan_eq_sin_div_cos]
        field_simp
        ring
    exact (continuousAt_const.congr he.symm).continuousWithinAt
  · exact (parallel_first profile_smooth (cos_pos_of_mem_Ioo (abs_lt.mp h)).ne').continuousAt.continuousWithinAt

theorem parallel_floor : ∃ c : ℝ, 0 < c ∧
    ∀ θ : ℝ, |θ| ≤ π/2 → c ≤ parallelRadius profile θ := by
  have h : (Icc (-(π/2)) (π/2)).Nonempty := ⟨0,by constructor <;> linarith [pi_pos]⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn h parallel_continuous
  exact ⟨_,parallelRadius_pos (abs_le.mpr hx),fun _ hθ => hm (abs_le.mp hθ)⟩

theorem coeff_floor_of_parallel {n j : ℕ} (hj : j+1 < n) (m : Fin n) {u v c : ℝ}
    (hu : 0 ≤ u) (hc : 0 < c) (hv : c ≤ v) (i : Fin n) :
    c ^ j ≤ coeff j (spectrum m u v) i := by
  have hsize : j ≤ (((Finset.univ : Finset (Fin n)).erase i).erase m).card := by
    refine le_trans ?_ Finset.pred_card_le_card_erase
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨s,hs,hsj⟩ := Finset.le_card_iff_exists_subset_card.mp hsize
  have hmem : s ∈ ((Finset.univ : Finset (Fin n)).erase i).powersetCard j :=
    Finset.mem_powersetCard.mpr ⟨fun _ h => (Finset.mem_erase.mp (hs h)).2,hsj⟩
  unfold coeff NewtonInequality.P
  calc
    _ = ∏ _i ∈ s, c := by rw [Finset.prod_const,hsj]
    _ ≤ ∏ l ∈ s, spectrum m u v l := by
      apply Finset.prod_le_prod₀ (fun _ _ => hc.le)
      intro l hl
      rw [spectrum,ite_eq_right (Finset.mem_erase.mp (hs hl)).1]
      exact hv
    _ ≤ _ := by
      apply Finset.single_le_sum _ hmem
      intro t _
      apply Finset.prod_nonneg
      intro l _
      unfold spectrum
      split
      · exact hu
      · exact hc.le.trans hv

theorem example_4_1_ellipticity {n j : ℕ} (hj : j+1 < n) (m : Fin n) :
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ θ : ℝ, |θ| ≤ π/2 → ∀ i : Fin n,
      b ≤ coeff j (spectrum m (meridian (perturbed ε) θ) (parallelRadius (perturbed ε) θ)) i := by
  obtain ⟨c,hc,h⟩ := parallel_floor
  refine ⟨c ^ j,pow_pos hc j,fun ε he θ hθ i => ?_⟩
  rw [perturbed_meridian,perturbed_parallel]
  exact coeff_floor_of_parallel hj m (add_nonneg (radius_nonneg _) he) hc
    ((h θ hθ).trans (le_add_of_nonneg_right he)) i

end RadiiFlow.Loss
