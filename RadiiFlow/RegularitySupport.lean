module

public import RadiiFlow.RegularityEstimate
public import RadiiFlow.EntropyMixed

/-! # The homogeneous extension of a support function

The radial direction contributes one zero eigenvalue. The other eigenvalues
are the principal radii divided by the distance to the origin. Hence the
Euclidean Hessians remain in a compact subset of the strict k-cone.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation
open ChristoffelMinkowski.Spherical.Newton

namespace RadiiFlow.Regularity

abbrev Body (n : ℕ) := WeakLimit.Support (Ambient n) n

variable {n k : ℕ} {B : Body n} {x : Ambient n} {r b : ℝ}

theorem frame_mem (B : Body n) (u : Directions n) :
    direction B u ∈ ProductSupport.frames (n+1) n := by
  apply Matrix.ext
  intro i j
  rw [ProductSupport.gram_apply,Matrix.one_apply]
  change ⟪basis B u j,basis B u i⟫ = _
  rw [OrthonormalBasis.inner_eq_ite]
  simp [eq_comm]

theorem matrix_eq (hs : B.Strict) (hx : x ≠ 0) (u : Directions n)
    (hu : unit x = u.val) :
    hessianMatrix (Cone.support B) x =
      ProductSupport.spectral (direction B u) (fun i => ‖x‖⁻¹ * B.radii u i) := by
  ext i j
  rw [hessianMatrix_apply,Cone.second B hs hx _ _ u hu,ProductSupport.spectral_apply]
  simp [EuclideanSpace.inner_single_left]

theorem symmetric_density (hkn : k ≤ n) (hs : B.Strict) (hx : x ≠ 0)
    (u : Directions n) (hu : unit x = u.val) :
    elemSymmMatrix k (hessianMatrix (Cone.support B) x) =
      ‖x‖⁻¹ ^ k * pk k (B.radii u) := by
  rw [matrix_eq hs hx u hu,ProductSupport.density_spectral (frame_mem B u) _ hkn, pk_scale]

def matrixSet (n k : ℕ) (r b : ℝ) :=
  ProductSupport.matrices (n+1) n k (pk k (fun _ : Fin n => r)) b

theorem matrixSet_compact (n k : ℕ) (r b : ℝ) : IsCompact (matrixSet n k r b) :=
  ProductSupport.matrices_compact _ _ _ _ _

theorem matrixSet_strict (hkn : k ≤ n) (hr : 0 < r) :
    ∀ A ∈ matrixSet n k r b, IsStrictKAdmKW k A :=
  ProductSupport.matrices_strict (pk_pos hkn (fun _ => hr)) hkn

structure Pinched (B : Body n) (r b : ℝ) : Prop where
  support : ∀ u, Entropy.bodyH B u ∈ Icc r b
  radii : ∀ u i, B.radii u i ∈ Icc r b

theorem Pinched.strict (H : Pinched B r b) (hr : 0 < r) : B.Strict :=
  fun u i => hr.trans_le (H.radii u i).1

theorem Pinched.member (H : Pinched B r b) (hr : 0 < r) (k : ℕ) (hx : x ∈ tube n) :
    hessianMatrix (Cone.support B) x ∈ matrixSet n k r b := by
  have hn := tube_ne hx
  let u : Directions n := ⟨_,unit_mem hn⟩
  exact ⟨(direction B u,B.radii u,‖x‖),⟨frame_mem B u,
    ⟨fun i _ => ⟨(H.strict hr u i).le,(H.radii u i).2⟩,
      pk_mono k (fun _ => hr.le) (fun i => (H.radii u i).1)⟩,
      Ioo_subset_Icc_self hx⟩,(matrix_eq (H.strict hr) hn u rfl).symm⟩

theorem Pinched.cone_bounds (H : Pinched B r b) (hr : 0 < r) (hx : x ∈ tube n) :
    Cone.support B x ∈ Icc (r/2) (2*b) := by
  have hu := H.support ⟨_,unit_mem (tube_ne hx)⟩
  have h : ‖x‖ ∈ Ioo (1/2 : ℝ) 2 := hx
  rw [show r/2 = 1/2*r by ring]
  exact ⟨mul_le_mul h.1.le hu.1 hr.le (norm_nonneg _),
    mul_le_mul h.2.le hu.2 (hr.le.trans hu.1) (by norm_num)⟩

theorem Pinched.gauss_bound (H : Pinched B r b) (hr : 0 < r) (u : Directions n) :
    ‖B.gauss u.val‖ ≤ b := by
  let z := B.gauss u.val
  by_cases hz : z = 0
  · change ‖z‖ ≤ b
    rw [hz,norm_zero]
    exact hr.le.trans ((H.support u).1.trans (H.support u).2)
  let v : Directions n := ⟨unit z,unit_mem hz⟩
  have hs := B.body_support (H.strict hr)
  have he : ⟪z,v.val⟫ = ‖z‖ := by
    change ⟪z,‖z‖⁻¹ • z⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      ← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]
  change ‖z‖ ≤ b
  rw [← he]
  exact (hs.inner_le (B.gauss_mem hs u) v).trans (H.support v).2

theorem Pinched.gradient (H : Pinched B r b) (hr : 0 < r) (hx : x ∈ tube n) :
    ‖fderiv ℝ (Cone.support B) x‖ ≤ b := by
  let u : Directions n := ⟨_,unit_mem (tube_ne hx)⟩
  have hb := (norm_nonneg _).trans (H.gauss_bound hr u)
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  rw [Cone.first B (H.strict hr) (tube_ne hx)]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (H.gauss_bound hr u) (norm_nonneg v))

theorem Pinched.sigma_bound (H : Pinched B r b) (hr : 0 < r) (hkn : k ≤ n)
    (u : Directions n) : Entropy.bodyS k B u ≤ b ^ k := by
  rw [← sigma_const hkn b]
  exact div_le_div_of_nonneg_right (pk_mono k (fun i => (H.strict hr u i).le)
    (fun i => (H.radii u i).2)) (by positivity)

theorem Pinched.eta_bound (H : Pinched B r b) (hr : 0 < r) (hkn : k ≤ n)
    (φ : Profile n) :
    |RadiiFlow.eta φ (Entropy.bodyH B) (Entropy.bodyS k B)| ≤
      b * b ^ k * (dω n).real univ / |Entropy.mass (dω n) φ| := by
  rw [RadiiFlow.eta,abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with u
  have hh := hr.trans_le (H.support u).1
  have hs := Entropy.positive_bodyS hkn (H.strict hr) u
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos hh hs)]
  exact mul_le_mul (H.support u).2 (H.sigma_bound hr hkn u) hs.le (hh.le.trans (H.support u).2)

end RadiiFlow.Regularity
