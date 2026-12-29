module

public import RadiiFlow.LossSphere

/-! # Principal frames for the strictly convex perturbations -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Homotopy ChristoffelMinkowski.Spherical

variable {n : ℕ}

private theorem tangent_basis (u : Sphere n) :
    Nonempty (OrthonormalBasis (Fin n) ℝ (Tangent u)) := by
  obtain ⟨_,e,_⟩ := principal_constant u zero_lt_one
  exact ⟨e⟩

private theorem basis_with_direction (u : Sphere n) (w : Tangent u) (hw : ‖w‖ = 1)
    (j : Fin n) : ∃ e : OrthonormalBasis (Fin n) ℝ (Tangent u), e j = w := by
  obtain ⟨f⟩ := tangent_basis u
  let V : Fin n → Tangent u := fun _ => w
  have h : Orthonormal ℝ (({j} : Set (Fin n)).domRestrict V) := by
    refine ⟨fun _ => hw, ?_⟩
    intro i l hil
    exact (hil (Subsingleton.elim _ _)).elim
  obtain ⟨e,he⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (Module.finrank_eq_card_basis f.toBasis)
  exact ⟨e,he j (mem_singleton j)⟩

theorem meridian_frame {a u : Sphere n} (h : |latitude a u| < π / 2) (j : Fin n) :
    ∃ e : OrthonormalBasis (Fin n) ℝ (Tangent u),
      ∀ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
        ⟪e j,tangentVector u v ho⟫ = ⟪a.val,v.val⟫ / cos (latitude a u) := by
  let θ := latitude a u
  have hc : 0 < cos θ := latitude_cos_pos h
  have hi : ⟪a.val,u.val⟫ = sin θ := (sin_latitude a u).symm
  let w : Space n := (cos θ)⁻¹ • (a.val - sin θ • u.val)
  have ht : w ∈ Tangent u := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,real_inner_comm,hi]
    ring
  have hw : ‖w‖ = 1 := by
    have H : ‖a.val - sin θ • u.val‖ = cos θ := by
      apply (sq_eq_sq₀ (norm_nonneg _) hc.le).mp
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere, real_inner_smul_right, hi, norm_smul,
        norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
      linarith [sin_sq_add_cos_sq θ]
    rw [norm_smul,H,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  obtain ⟨e,he⟩ := basis_with_direction u ⟨w,ht⟩ hw j
  refine ⟨e, fun v ho => ?_⟩
  rw [he]
  change ⟪w,v.val⟫ = ⟪a.val,v.val⟫ / cos θ
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,ho,mul_zero,
    sub_zero,div_eq_mul_inv,mul_comm]

def spectrum (j : Fin n) (u v : ℝ) (i : Fin n) : ℝ := if i = j then u else v

theorem spectrum_sigma (j : Fin n) (u v : ℝ) (k : ℕ) :
    RadiiFlow.sigma k (spectrum j u v) = sigma n k u v := by
  have h : (Finset.univ : Finset (Fin n)).val.map (spectrum j u v) =
      u ::ₘ Multiset.replicate (n - 1) v := by
    have hm : j ∈ (Finset.univ : Finset (Fin n)).val := by simp
    rw [← Multiset.cons_erase hm,Multiset.map_cons,← Finset.erase_val]
    have hj : spectrum j u v j = u := by simp [spectrum]
    rw [hj]
    congr 1
    apply Multiset.eq_replicate.mpr
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
    exact ite_eq_right (Finset.mem_erase.mp (Finset.mem_val.mp hi)).1
  unfold RadiiFlow.sigma pk sigma
  rw [← Finset.esymm_map_val,h]

theorem spectrum_form (j : Fin n) (r s : ℝ) {u : Sphere n}
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (x : Tangent u) (hx : ‖x‖ = 1) :
    (∑ i, spectrum j r s i * ⟪e i,x⟫ ^ 2) =
      s + (r - s) * ⟪e j,x⟫ ^ 2 := by
  calc
    _ = ∑ i, (s * ⟪e i,x⟫ ^ 2 + if i = j then (r-s) * ⟪e i,x⟫ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold spectrum
      split <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,e.sum_sq_inner_right,hx,one_pow,mul_one]
      simp

/-- At ε = 0 this gives the full nonnegative radius form, including its
zero direction. For ε > 0 it gives a strictly positive principal frame. -/
theorem perturbed_frame (j : Fin n) (a u : Sphere n) (ε : ℝ) :
    ∃ e : OrthonormalBasis (Fin n) ℝ (Tangent u),
      ∀ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
        HasRadius u v ho (rotational a (perturbed ε))
          (∑ i, spectrum j (meridian (perturbed ε) (latitude a u))
            (parallelRadius (perturbed ε) (latitude a u)) i * ⟪e i,tangentVector u v ho⟫ ^ 2) := by
  rcases (latitude_bound a u).eq_or_lt with h | h
  · obtain ⟨e⟩ := tangent_basis u
    refine ⟨e,fun v ho => ?_⟩
    have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
    have hc : cos (latitude a u) = 0 := by rw [← cos_abs,h,cos_pi_div_two]
    have hr : radius (latitude a u) = 1 := by
      rw [radius,cos_two_mul,hc]
      apply smoothTransition.one_of_one_le
      norm_num
    rw [spectrum_form _ _ _ _ _ hn,parallelRadius,ite_eq_left hc,sub_self,zero_mul,add_zero,
      perturbed_meridian,hr]
    exact radius_at_poles h v ho ε
  · obtain ⟨e,he⟩ := meridian_frame h j
    refine ⟨e,fun v ho => ?_⟩
    have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
    rw [spectrum_form _ _ _ _ _ hn,parallelRadius,ite_eq_right (latitude_cos_pos h).ne',he v ho]
    exact radius_away_poles h v ho (profile_smooth.add contDiff_const)

theorem perturbed_density (j : Fin n) (a : Sphere n) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    HasDensity k (rotational a (perturbed ε))
      (rotational a (symmetricRadius n k (perturbed ε))) := by
  intro u
  have hp := (strict_perturbation he).2.2 _ (latitude_bound a u)
  refine ⟨_, ⟨?_,perturbed_frame j a u ε⟩,spectrum_sigma j _ _ k⟩
  intro i
  unfold spectrum
  split
  · exact hp.2.1
  · exact hp.2.2

end RadiiFlow.Loss
