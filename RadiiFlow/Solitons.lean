module

public import RadiiFlow.EntropyMixed
public import ChristoffelMinkowski.Moment

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
variable {n k : ℕ} {p c t : ℝ} {a : ℝ → ℝ} {D : Set ℝ}
  {φ h : Profile n} {S : ℝ → Profile n}

/-- A homothetic solution, normalized to scale one at time t, satisfies (1.5). -/
theorem soliton_of_homothetic (hkn : k ≤ n) (hφ : ∀ u, 0 < φ u)
    (ht : t ∈ D) (hu : UniqueDiffWithinAt ℝ D t) (ha : a t = 1)
    (hd : HasDerivWithinAt a c D t)
    (hf : ExpandsOn k p φ D (fun s u => a s * h u) S) :
    Soliton k p φ h c := by
  obtain ⟨hs,hv⟩ := hf t ht
  simp only [ha,one_mul] at hs hv
  have he (u) : rate p (φ u) (h u) (S t u) = c := by
    have hh := (hv u).1
    have he := ((hv u).2.derivWithin hu).symm.trans ((hd.mul_const (h u)).derivWithin hu)
    rw [speed_eq _ _ _ hh] at he
    exact mul_right_cancel₀ hh.ne' he
  obtain ⟨u⟩ := directions_nonempty n
  exact ⟨fun v => (hv v).1, (mul_pos (mul_pos (hφ u) (Real.rpow_pos_of_pos (hv u).1 _))
    (hs.pos hkn u)).trans_eq (he u),S t,hs,he⟩

theorem Soliton.homothetic (hf : Soliton k p φ h c) (ha : ∀ t ∈ D, 0 < a t)
    (hd : ∀ t ∈ D, HasDerivWithinAt a (a t ^ (1+(k:ℝ)-p)*c*a t) D t) :
    ∃ S, ExpandsOn k p φ D (fun t u => a t * h u) S := by
  obtain ⟨hh,_,s,hs,he⟩ := hf
  refine ⟨fun t u => a t ^ k * s u,fun t ht => ⟨hs.scale (ha t ht),fun u => ?_⟩⟩
  have hp := mul_pos (ha t ht) (hh u)
  refine ⟨hp,?_⟩
  rw [speed_eq _ _ _ hp,rate_scale (ha t ht) (hh u),he,← mul_assoc]
  exact (hd t ht).mul_const (h u)

/-- The closure equation (1.6) follows from the vanishing first moment of
the area measure of order k. -/
theorem equation_1_6 (hk : 0 < k) (hkn : k ≤ n) (hφ : ∀ u, 0 < φ u)
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = h)
    (hf : Soliton k 1 φ h c) :
    (∫ u : Sphere n, (1 / φ u) • u.val ∂dω n) = 0 := by
  obtain ⟨hh,hc,s,hs,he⟩ := hf
  obtain ⟨B,hB,_,hσ⟩ := Entropy.support_of_profile hy hh hs
  let Q : C(Sphere n,ℝ) := ⟨fun u => pk k (B.radii u),(continuous_pk k).comp B.continuous_radii⟩
  have hQ : B.Solves k (extend Q) := fun u => (extend_dir Q u).symm
  have hm := Spherical.first_moment hk hB hQ
  have hn : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have heq (u : Sphere n) : extend Q u.val • u.val =
      ((n.choose k : ℝ) * c) • ((1 / φ u) • u.val) := by
    rw [← hQ u,smul_smul]
    have hr := he u
    rw [rate,sub_self,Real.rpow_zero,mul_one,← hσ,Entropy.bodyS,sigma] at hr
    rw [← hr]
    congr 1
    have h := hφ u
    field_simp
  simp_rw [heq] at hm
  rw [integral_smul] at hm
  exact (smul_eq_zero.mp hm).resolve_left (mul_pos hn hc).ne'

end RadiiFlow
