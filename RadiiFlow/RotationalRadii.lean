module

public import RadiiFlow.RotationalSymmetry

/-! # The two principal radii in the rotational case

The meridional eigenvalue has multiplicity one. The other eigenvalue
has multiplicity n − 1. We divide the elementary symmetric polynomial
by n choose k, as in (1.3). -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy

namespace RadiiFlow.Rotational
open Loss

variable {n k : ℕ} {θ : ℝ} {a b : Sphere n} {h s : Profile n} {f σ : ℝ → ℝ}

theorem normalized (hk : 0 < k) (hkn : k ≤ n) (r w : ℝ) :
    (n:ℝ) * Loss.sigma n k r w =
      ((n:ℝ)-k) * w^k + (k:ℝ) * (r * w^(k-1)) := by
  have hn := hk.trans_le hkn
  have h₁ : ((n-1).choose k : ℝ) * n = (n.choose k : ℝ) * ((n:ℝ)-k) := by
    have hc := Nat.choose_mul_succ_eq (n-1) k
    rw [Nat.sub_add_cancel hn] at hc
    exact_mod_cast hc
  have h₂ : (n:ℝ) * (n-1).choose (k-1) = (n.choose k : ℝ) * k := by
    have hc := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hk] at hc
    exact_mod_cast hc
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  rw [sigma_formula n k hk,← mul_div_assoc,div_eq_iff hc.ne']
  linear_combination w^k * h₁ + r * w^(k-1) * h₂

private theorem radius_pos (hd : HasDensity k h s)
    {u v : Sphere n} {ho : ⟪u.val,v.val⟫ = 0} {r : ℝ} (hr : HasRadius u v ho h r) :
    0 < r := by
  obtain ⟨b,⟨hb,e,he⟩,_⟩ := hd u
  rw [radius_unique hr (he v ho)]
  have hn := e.sum_sq_inner_right (tangentVector u v ho)
  rw [show ‖tangentVector u v ho‖ = 1 from norm_eq_of_mem_sphere v,one_pow] at hn
  obtain ⟨i,hi,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn ▸ one_ne_zero :
    ∑ i, ⟪e i,tangentVector u v ho⟫ ^ 2 ≠ 0)
  exact Finset.sum_pos' (fun l _ => mul_nonneg (hb l).le (sq_nonneg _))
    ⟨i,hi,mul_pos (hb i) (lt_of_le_of_ne (sq_nonneg _) hne.symm)⟩

private theorem principal (hd : HasDensity k (rotational a f) s) (hf : ContDiff ℝ ∞ f)
    {u : Sphere n} (hu : |latitude a u| < π / 2) (j : Fin n) :
    PrincipalRadii (rotational a f) u
      (spectrum j (meridian f (latitude a u)) (parallelRadius f (latitude a u))) := by
  obtain ⟨e,he⟩ := meridian_frame hu j
  have hh (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) : HasRadius u v ho (rotational a f)
      (∑ i, spectrum j (meridian f (latitude a u)) (parallelRadius f (latitude a u)) i *
        ⟪e i,tangentVector u v ho⟫ ^ 2) := by
    have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
    rw [Loss.spectrum_form _ _ _ _ _ hn,parallelRadius,ite_eq_right (latitude_cos_pos hu).ne',he v ho]
    exact radius_away_poles hu v ho hf
  refine ⟨fun i => ?_,e,hh⟩
  let v : Sphere n := ⟨e i, by rw [Metric.mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val,v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have heq : tangentVector u v ho = e i := rfl
  have hr := radius_pos hd (hh v ho)
  rw [heq,Finset.sum_eq_single i,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,
    one_pow,mul_one] at hr
  · exact hr
  · intro l _ hl
    rw [e.orthonormal.inner_eq_zero hl,zero_pow (by decide : 2 ≠ 0),mul_zero]
  · simp

structure Slice (n k : ℕ) (f σ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  poles : ∀ θ, cos θ = 0 → deriv f θ = 0
  continuous : Continuous σ
  positive : ∀ θ, 0 < σ θ
  strict : ∀ θ, |θ| < π / 2 → 0 < meridian f θ * parallelRadius f θ ^ (k-1)
  formula : ∀ θ, |θ| < π / 2 → (n:ℝ) * σ θ =
    ((n:ℝ)-k) * parallelRadius f θ ^ k + (k:ℝ) * (meridian f θ * parallelRadius f θ ^ (k-1))

theorem slice (hk : 0 < k) (hkn : k ≤ n) (ho : ⟪b.val,a.val⟫ = 0)
    (hd : HasDensity k h s) (hs : Continuous s) (hh : Symmetric a h)
    (hf : ContDiff ℝ ∞ (along ho h)) :
    Slice n k (along ho h) (along ho s) := by
  let j : Fin n := ⟨0,hk.trans_le hkn⟩
  let f := along ho h
  have hd' : HasDensity k (rotational a f) s := by rwa [← hh.eq ho]
  have hr (θ) (hθ : |θ| < π / 2) : PrincipalRadii h (circle b a ho θ)
      (spectrum j (meridian f θ) (parallelRadius f θ)) := by
    have he := along_latitude ho hθ.le
    have hu : |latitude a (circle b a ho θ)| < π / 2 := by rwa [he]
    have h' := principal hd' hf hu j
    rw [he,← hh.eq ho] at h'
    exact h'
  refine ⟨hf,fun _ => hh.poles ho hf,hs.comp (by unfold circle; fun_prop),
    fun θ => hd.pos hkn _,?_,?_⟩
  · intro θ hθ
    have hm : 0 < meridian f θ := by simpa [Loss.spectrum] using (hr θ hθ).1 j
    refine mul_pos hm ?_
    by_cases h₁ : k = 1
    · simp [h₁]
    let i : Fin n := ⟨1,by omega⟩
    have hi : i ≠ j := by simp [i,j]
    exact pow_pos (by simpa [Loss.spectrum,hi] using (hr θ hθ).1 i) _
  · intro θ hθ
    let u := circle b a ho θ
    have he : along ho s θ = Loss.sigma n k (meridian f θ) (parallelRadius f θ) := by
      obtain ⟨r,hp,he⟩ := hd u
      have hv := hr θ hθ
      obtain ⟨τ,hτ⟩ := hp.permutation hv
      change s u = _
      rw [← he,← spectrum_sigma j,RadiiFlow.sigma,RadiiFlow.sigma,funext hτ,pk_perm]
    rw [he]
    exact normalized hk hkn _ _

end RadiiFlow.Rotational
