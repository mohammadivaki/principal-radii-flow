module

public import RadiiFlow.Evolution

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Parabolic
open Spherical Newton
variable {n l : ℕ} {φ : Profile n} {p t : ℝ} {D : Set ℝ}
  {z : ℝ → Spherical.Space n}

abbrev supp (z : ℝ → Spherical.Space n) (t : ℝ) : Profile n := Spherical.Space.S n (z t)
abbrev dens (k : ℕ) (z : ℝ → Spherical.Space n) (t : ℝ) : Profile n :=
  fun u => Spherical.Space.P n k (z t) u / (n.choose k : ℝ)

abbrev Body (n : ℕ) := WeakLimit.Support (Ambient n) n
variable (B : Body n)

def trace (l : ℕ) (u : Sphere n) : ℝ :=
  (∑ i, coeff l (B.radii u) i) / (n.choose (l+1) : ℝ)

/-- The operator Θ σₖⁱʲ ∇ᵢ∇ⱼ in a principal frame with k = l + 1. -/
def diffusion (l : ℕ) (Θ : ℝ) (g : Space n → ℝ) (u : Sphere n) : ℝ :=
  Θ * ((∑ i, coeff l (B.radii u) i * hess g u (basis B u i) (basis B u i))
    / (n.choose (l+1) : ℝ))

theorem split_operator (l : ℕ) (Θ : ℝ) (g : Space n → ℝ) (u : Sphere n) :
    Θ * (operator B l g u / (n.choose (l+1) : ℝ)) =
    diffusion B l Θ g u + Θ * g u.val * trace B l u := by
  simp only [operator,component,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    diffusion,trace,add_div]
  ring

theorem derivative_support {y : Spherical.Space n}
    (he : B.s = extend (Spherical.Space.S n y)) (l : ℕ) (w : Spherical.Space n) (u : Sphere n) :
    fderiv ℝ (Spherical.Space.P n (l+1)) y w u =
    operator B l (extend (Spherical.Space.S n w)) u := by
  apply Spherical.Space.derivative (c := 0)
  rw [map_zero,add_zero,he]

theorem euler {y : Spherical.Space n} (he : B.s = extend (Spherical.Space.S n y))
    (l : ℕ) (u : Sphere n) :
    operator B l B.s u = ((l:ℝ)+1) * Spherical.Space.P n (l+1) y u := by
  have hd := Spherical.Space.deriv_eval (Spherical.Space.differentiable_P n (l+1) y) y u
  rw [derivative_support B he, ← he] at hd
  apply hd.unique
  have ht := (((hasDerivAt_id' (0:ℝ)).const_add 1).pow (l+1)).mul_const
    (Spherical.Space.P n (l+1) y u)
  apply HasDerivAt.congr_of_eventuallyEq (ht.congr_deriv (by simp))
  filter_upwards with a
  rw [show y + a • y = ((1:ℝ)+a) • y by rw [add_smul, one_smul],
    Spherical.Space.homogeneous]
  rfl

theorem support_evolution (he : B.s = extend (Spherical.Space.S n (z t)))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ht : t ∈ D) (u : Sphere n) :
    let Θ := φ u * supp z t u ^ (2-p)
    let σ := dens (l+1) z t u
    let h := supp z t u
    let η := eta φ (supp z t) (dens (l+1) z t)
    HasDerivWithinAt (fun s => supp z s u)
      (diffusion B l Θ B.s u + (1 - ((l:ℝ)+1))*Θ*σ + Θ*h*trace B l u - η*h) D t := by
  intro Θ σ h η
  have hv := split_operator B l Θ B.s u
  rw [euler B he, mul_div_assoc, show B.s u.val = h by rw [he,extend_dir]] at hv
  change Θ * (((l:ℝ)+1)*σ) = _ at hv
  apply ((hf t ht).2 u).2.congr_deriv
  change Θ * σ - h*η = _
  linear_combination hv

theorem density_evolution {w : Spherical.Space n}
    (he : B.s = extend (Spherical.Space.S n (z t))) (hz : HasDerivAt z w t)
    (l : ℕ) (η : ℝ) (u : Sphere n) :
    let V := extend (Spherical.Space.S n (w + η • z t))
    HasDerivAt (fun s => dens (l+1) z s u)
      (operator B l V u / (n.choose (l+1) : ℝ) - η*((l:ℝ)+1)*dens (l+1) z t u) t := by
  intro V
  have hd : HasDerivAt (fun s => Spherical.Space.P n (l+1) (z s))
      (fderiv ℝ (Spherical.Space.P n (l+1)) (z t) w) t :=
    (Spherical.Space.differentiable_P n (l+1) (z t)).hasFDerivAt.comp_hasDerivAt
      (f := z) (f' := w) (l := Spherical.Space.P n (l+1)) t hz
  have hd' := (ContinuousMap.evalCLM (M := ℝ) ℝ u).hasFDerivAt.comp_hasDerivAt t hd
  apply (hd'.div_const (n.choose (l+1) : ℝ)).congr_deriv
  change fderiv ℝ (Spherical.Space.P n (l+1)) (z t) w u / _ = _
  unfold V dens
  rw [← derivative_support B he, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, derivative_support B he (w := z t),
    ← he, euler B he]
  ring



private theorem slice_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {v : E} (S : E →L[ℝ] C(Sphere n, ℝ)) (hy : HasDerivAt y v t) (u : Sphere n) :
    HasDerivAt (fun s => S (y s) u) (S v u) t :=
  (ContinuousMap.evalCLM (M := ℝ) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (S.hasFDerivAt.comp_hasDerivAt t hy)

theorem normal_velocity {w : Spherical.Space n}
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ht : t ∈ interior D) (hz : HasDerivAt z w t) (u : Sphere n) :
    let η := eta φ (supp z t) (dens (l+1) z t)
    extend (Spherical.Space.S n (w + η • z t)) u.val =
      speed p (φ u) (supp z t u) (dens (l+1) z t u) := by
  intro η
  have hw : HasDerivAt (fun s => supp z s u) (Spherical.Space.S n w u) t :=
    slice_deriv (E := Spherical.Space n) (Spherical.Space.S n) hz u
  have he := hw.unique (((hf t (interior_subset ht)).2 u).2.hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht))
  rw [extend_dir,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,he]
  change _ - supp z t u * η + η * supp z t u = _
  ring

theorem speed_evolution {w : Spherical.Space n}
    (he : B.s = extend (Spherical.Space.S n (z t)))
    (hf : NormalizedOn (l+1) p φ D (supp z) (dens (l+1) z))
    (ht : t ∈ interior D) (hz : HasDerivAt z w t) (u : Sphere n) :
    let σ := dens (l+1) z t u
    let h := supp z t u
    let Θ := φ u * h ^ (2-p)
    let η := eta φ (supp z t) (dens (l+1) z t)
    let V := extend (Spherical.Space.S n (w + η • z t))
    HasDerivAt (fun s => speed p (φ u) (supp z s u) (dens (l+1) z s u))
      (diffusion B l Θ V u + (2-p)*(Θ*σ)^2 / h +
        Θ^2 * σ * trace B l u - (2-p+((l:ℝ)+1))*η*Θ*σ) t := by
  intro σ h Θ η V
  obtain ⟨hh,hd⟩ := (hf t (interior_subset ht)).2 u
  have hv := normal_velocity hf ht hz u
  change V u.val = Θ*σ at hv
  have hs := split_operator B l Θ V u
  rw [hv] at hs
  have hd' := hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  apply (((hd'.rpow_const (p := 2-p) (Or.inl hh.ne')).const_mul (φ u)).mul
    (density_evolution B he hz l η u)).congr_deriv
  rw [Real.rpow_sub_one hh.ne']
  change φ u * ((Θ*σ-h*η) * (2-p) * (h^(2-p)/h)) * σ +
    Θ * (operator B l V u / _ - η*((l:ℝ)+1)*σ) = _
  have nh : 0 < h := hh
  have aux : φ u * ((Θ*σ-h*η) * (2-p) * (h^(2-p)/h)) * σ =
      (2-p)*(Θ*σ)^2 / h - (2-p)*η*Θ*σ := by
    unfold Θ
    field_simp
  rw [aux]
  linear_combination hs

end Parabolic
end RadiiFlow
