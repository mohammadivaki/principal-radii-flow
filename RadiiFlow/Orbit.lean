module

public import RadiiFlow.EntropySphere
public import RadiiFlow.Comparison
public import ChristoffelMinkowski.OrbitLimit
public import ChristoffelMinkowski.Convergence

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
namespace Orbit
open Entropy
variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Profile n} {p : ℝ} {Y : Set E} {A : SupportSpace E n k} {y : E}


def density (A : SupportSpace E n k) (y : E) (u : Sphere n) : ℝ :=
  A.P y u / (n.choose k : ℝ)

def volume (A : SupportSpace E n k) (y : E) : ℝ :=
  mixed (dω n) (A.S y) (density A y)

/-- On the normalization in (1.2) the entropy is proportional to the mixed volume. -/
def dissipation (A : SupportSpace E n k) (φ : Profile n) (p : ℝ) (y : E) : ℝ :=
  -(((k : ℝ) + 1) * gap (dω n) φ p (A.S y) (density A y) / mass (dω n) φ)

theorem data (H : A.Bounds Y) (hy : y ∈ closure Y) :
    (∀ u, 0 < A.S y u) ∧ HasDensity k (A.S y) (density A y) := by
  obtain ⟨B,hv,hs⟩ := H.limit_support y hy
  have he : ⇑(A.S y) = fun u : Sphere n => B.s u.val := by ext u; rw [hv, extend_dir]
  constructor
  · intro u
    rw [he]
    exact B.positive u
  · intro u
    refine ⟨B.radii u, ?_, ?_⟩
    · rw [he]
      exact ⟨hs u, B.principal u⟩
    · rw [density, sigma, (A.of_strict hv hs).2.2]

theorem density_cont (A : SupportSpace E n k) (y : E) : Continuous (density A y) :=
  (A.P y).continuous.div_const _

theorem joint (A : SupportSpace E n k) :
    Continuous (fun z : E × Sphere n => A.S z.1 z.2) ∧
    Continuous (fun z : E × Sphere n => density A z.1 z.2) :=
  ⟨(A.S.continuous.comp continuous_fst).eval continuous_snd,
   ((A.continuous.comp continuous_fst).eval continuous_snd).div_const _⟩

omit [NormedSpace ℝ E] in
private theorem integral_cont {F : E → Sphere n → ℝ}
    (hf : ContinuousOn (Function.uncurry F) (Y ×ˢ univ)) :
    ContinuousOn (fun y => ∫ u, F y u ∂dω n) Y :=
  continuousOn_integral_of_compact_support isCompact_univ hf
    (fun _ x _ hx => (hx (mem_univ x)).elim)

theorem volume_cont (A : SupportSpace E n k) (Y : Set E) : ContinuousOn (volume A) Y :=
  integral_cont (F := fun y u => A.S y u * density A y u)
    ((joint A).1.mul (joint A).2).continuousOn

theorem moment_cont (H : A.Bounds Y) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (p : ℝ) :
    ContinuousOn (fun y => moment (dω n) φ p (A.S y)) (closure Y) := by
  apply integral_cont (F := fun y u => A.S y u ^ p / φ u)
  exact (((joint A).1.continuousOn).rpow_const
    (fun z (hz : z ∈ closure Y ×ˢ (univ : Set (Sphere n))) => Or.inl ((data H hz.1).1 z.2).ne')).div
    (hφ.comp continuous_snd).continuousOn (fun z _ => (hφ₀ z.2).ne')

theorem dissipation_cont (H : A.Bounds Y) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (p : ℝ) :
    ContinuousOn (dissipation A φ p) (closure Y) := by
  have hc : ContinuousOn (fun y => energy (dω n) φ p (A.S y) (density A y)) (closure Y) := by
    apply integral_cont (F := fun y u => φ u * A.S y u ^ (2-p) * density A y u ^ 2)
    exact ((hφ.comp continuous_snd).continuousOn.mul
      ((joint A).1.continuousOn.rpow_const
        (fun z (hz : z ∈ closure Y ×ˢ (univ : Set (Sphere n))) => Or.inl ((data H hz.1).1 z.2).ne'))).mul
          ((joint A).2.pow 2).continuousOn
  exact ((continuousOn_const.mul ((hc.mul (moment_cont H hφ hφ₀ p)).sub
    ((volume_cont A (closure Y)).pow 2))).div_const _).neg

theorem nonpos (H : A.Bounds Y) (hy : y ∈ closure Y) (hφ : Continuous φ)
    (hφ₀ : ∀ u, 0 < φ u) (p : ℝ) : dissipation A φ p y ≤ 0 := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) hφ hφ₀
  have hg := gap_nonneg (μ := dω n) hφ hφ₀ (A.S y).continuous
    (data H hy).1 (density_cont A y) p
  unfold dissipation
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by positivity) hg) hm.le)



theorem stationary (H : A.Bounds Y) (hy : y ∈ closure Y)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hkn : k ≤ n)
    (hn : moment (dω n) φ p (A.S y) = mass (dω n) φ) (hd : dissipation A φ p y = 0) :
    Soliton k p φ (A.S y) (volume A y / mass (dω n) φ) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hm := mass_pos (dω n) hφ hφ₀
  obtain ⟨hh,hs⟩ := data H hy
  have hc := (A.S y).continuous
  have he := density_cont A y
  have hv := mixed_pos (dω n) hc hh he (hs.pos hkn)
  have hg : gap (dω n) φ p (A.S y) (density A y) = 0 := by
    unfold dissipation at hd
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp hd)).resolve_right
      hm.ne')).resolve_left (by positivity)
  obtain ⟨c,hc'⟩ := (gap_eq_zero_iff hφ hφ₀ hc hh he p).mp hg
  have hB : volume A y = c * mass (dω n) φ := by
    rw [← hn, moment, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [← hc' u]
    have h := hh u
    have q := (hφ₀ u).ne'
    have hr : A.S y u ^ (1-p) * A.S y u ^ p = A.S y u := by
      rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_one]
    field_simp
    linear_combination -density A y u * hr
  exact ⟨hh,div_pos hv hm, density A y, hs, fun u => by
    rw [hB,mul_div_cancel_right₀ _ hm.ne']
    exact hc' u⟩

theorem uniform_support_on {D : Set ℝ} (hD : Convex ℝ D) (H : A.Bounds Y) (hφ : Continuous φ)
    {z : ℝ → E} (hz : ∀ t ∈ D, z t ∈ closure Y)
    (hf : NormalizedOn k p φ D (fun t => ⇑(A.S (z t))) (fun t => density A (z t))) :
    UniformContinuousOn (fun t => A.S (z t)) D := by
  let K := closure Y ×ˢ (univ : Set (Sphere n))
  have hK : IsCompact K :=
    (A.compact_of_bounds H.openSet H.contains H.smooth H.bound).prod isCompact_univ
  let V := fun x : E × Sphere n => velocity (dω n) φ p (A.S x.1) (density A x.1) x.2
  have hb : ContinuousOn (fun x : E × Sphere n => volume A x.1) K :=
    (volume_cont A (closure Y)).comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have hc : ContinuousOn V K :=
    (((hφ.comp continuous_snd).continuousOn.mul
      ((joint A).1.continuousOn.rpow_const (fun x (hx : x ∈ K) =>
        Or.inl ((data H hx.1).1 x.2).ne'))).mul (joint A).2.continuousOn).sub
      ((joint A).1.continuousOn.mul (hb.div_const (mass (dω n) φ)))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  have hl (u : Sphere n) : LipschitzOnWith M.toNNReal
      (fun t => A.S (z t) u) D := by
    apply hD.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => V (z t,u)) (fun t ht => ((hf t ht).2 u).2)
    intro t ht
    exact_mod_cast (hM (z t,u) ⟨hz t ht,mem_univ _⟩).trans (Real.le_coe_toNNReal _)
  apply LipschitzOnWith.uniformContinuousOn (K := M.toNNReal)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  exact (ContinuousMap.dist_le (by positivity)).mpr fun u => (hl u).dist_le_mul t ht s hs

theorem uniform_support (H : A.Bounds Y) (hφ : Continuous φ)
    {z : ℝ → E} (hz : ∀ t ∈ Ici 0, z t ∈ closure Y)
    (hf : NormalizedOn k p φ (Ici 0) (fun t => ⇑(A.S (z t))) (fun t => density A (z t))) :
    UniformContinuousOn (fun t => A.S (z t)) (Ici 0) :=
  uniform_support_on (convex_Ici _) H hφ hz hf

end Orbit
end RadiiFlow
