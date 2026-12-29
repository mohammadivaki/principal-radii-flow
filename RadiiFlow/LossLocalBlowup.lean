module

public import RadiiFlow.LossLocalContinuation

/-! # Unbounded principal curvature at the first contact time -/

@[expose] public section
noncomputable section
namespace RadiiFlow.LossLocal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy
open Set Filter Topology
open scoped RealInnerProductSpace NNReal

variable {n j : ℕ} {α : ℝ≥0} {p c T δ r : ℝ} {φ s : Ambient n → ℝ}
    {D : Setup α j p φ s T c}

private theorem curvature_above {h : Profile n} {u v : Directions n}
    {ho : ⟪u.val,v.val⟫ = 0} {a M : ℝ}
    (hr : HasRadius u v ho h a) (hm : 0 < M) (ha : a < M⁻¹)
    {ρ : Fin n → ℝ} (hρ : PrincipalRadii h u ρ) : ∃ i, M < (ρ i)⁻¹ := by
  by_contra! h
  obtain ⟨hp,e,he⟩ := hρ
  apply ha.not_ge
  rw [radius_unique hr (he v ho)]
  have hn := e.sum_sq_inner_right (tangentVector u v ho)
  rw [show ‖tangentVector u v ho‖ = 1 from norm_eq_of_mem_sphere v,one_pow] at hn
  calc
    _ = ∑ i, M⁻¹ * ⟪e i,tangentVector u v ho⟫ ^ 2 := by rw [← Finset.mul_sum,hn,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ((inv_le_comm₀ (hp i) hm).mp (h i)) (sq_nonneg _)

/-- At the contact normal, the largest principal curvature tends to infinity
as time increases to the first zero of the radius form. -/
theorem Path.curvature_blowup (P : Path D δ) (hr : r ∈ Ioo 0 T)
    (hpos : ∀ t ∈ Ico 0 r, P.Strict t)
    {u v : Directions n} (ho : ⟪u.val,v.val⟫ = 0) (hz : P.radius r u v = 0)
    (M : ℝ) (hm : 0 < M) :
    ∀ᶠ t in 𝓝[<] r, (∃ ρ, PrincipalRadii (P.h t) u ρ) ∧
      ∀ ρ, PrincipalRadii (P.h t) u ρ → ∃ i, M < (ρ i)⁻¹ := by
  have hc : Tendsto (fun t => P.radius t u v) (𝓝[<] r) (𝓝 (P.radius r u v)) :=
    (P.radius_continuous ho r ⟨hr.1.le,hr.2.le⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT_of_mem ⟨hr.1,hr.2.le⟩)))
  have hl := hc.eventually (gt_mem_nhds (show P.radius r u v < M⁻¹ by
    rw [hz]; exact inv_pos.mpr hm))
  filter_upwards [Ico_mem_nhdsLT hr.1,hl] with t ht he
  obtain ⟨ρ,hρ,_⟩ := ((P.expands_before hr.2.le hpos) t ht).1 u
  exact ⟨⟨ρ,hρ⟩,fun _ h => curvature_above (P.has_radius t u v ho) hm he h⟩

end RadiiFlow.LossLocal
