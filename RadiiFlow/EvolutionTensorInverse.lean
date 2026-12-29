module

public import RadiiFlow.EvolutionTensorInvert

/-! # Spatial derivatives of the inverse form and its evolution -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.EvolutionTensor

open Spherical.Newton Homotopy Continuation Parabolic Estimates
variable {n : ℕ} {B : WeakLimit.Support (Ambient n) n} {u : Directions n}


variable (B u) (k : ℕ) (p : ℝ) (f : Spherical.Space n) (i j : Fin n)

def invR := inverse (diag (B.radii u)) i j

def contraction := ∑ b, invR B u i b * invR B u j b

theorem invR_eq (hs : B.Strict) : invR B u i j = R B u i j / (B.radii u i * B.radii u j) := by
  rw [invR,inverse_initial (hs u),R]
  by_cases h : i = j
  · simp [diag,h]
  · simp [diag,h]

theorem contraction_eq (hs : B.Strict) :
    contraction B u i j = δ i j / (B.radii u i * B.radii u j) := by
  simp only [contraction,invR,inverse_initial (hs u),diag,Pi.inv_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · simp [h,δ]
    · simp [h,Ne.symm h,δ]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

def pair (a : Fin n) :=
  ∑ b, d (shape B u) u.val (direction B u i) a b *
    d (shape B u) u.val (direction B u j) a b / B.radii u b

def extra := linear B u k (pair B u i j)

theorem inverse_laplacian (h : Hom B.s) (hs : B.Strict) :
    L B u k p f i j (inverse ∘ shape B u) =
      Θ B p f u.val * (2 * extra B u k i j - lap B u k i j (shape B u)) /
        (B.radii u i * B.radii u j) := by
  let v : Fin n → ℝ := fun a => dd (shape B u) u.val (direction B u a) (direction B u a) i j
  have he : (fun a => dd (inverse ∘ shape B u) u.val (direction B u a) (direction B u a) i j) =
      (B.radii u i * B.radii u j)⁻¹ • ((2:ℝ) • pair B u i j - v) := by
    funext a
    rw [dd_inverse _ i j (shape_c B u) (hs u) (shape_initial B u h)
      (fun b c => symmetric B u a b c h)]
    simp only [codazzi B u a i _ h,codazzi B u a j _ h,pair,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,v]
    ring
  unfold L lap
  rw [he,extra]
  unfold linear
  simp only [map_smul,map_sub,smul_eq_mul,v]
  ring

def inverseReaction (E : ℝ) :=
  -((k:ℝ)+1) * Θ B p f u.val * σ B u k u.val * contraction B u i j +
    Θ B p f u.val * linear B u k 1 * invR B u i j -
    Θ B p f u.val * (2 * extra B u k i j + quadratic B u k i j) /
      (B.radii u i * B.radii u j) -
    Θ B p f u.val * skew B u k i j / (B.radii u i * B.radii u j) -
    terms B u k p f i j / (B.radii u i * B.radii u j) + E * invR B u i j

theorem inverse_identity (h : Hom B.s) (hs : B.Strict) (E : ℝ) :
    -(L B u k p f i j (shape B u) + reaction B u k p f i j E) /
      (B.radii u i * B.radii u j) =
      L B u k p f i j (inverse ∘ shape B u) + inverseReaction B u k p f i j E := by
  rw [inverse_laplacian B u k p f i j h hs,inverseReaction,contraction_eq B u i j hs,
    invR_eq B u i j hs,reaction,L]
  ring

variable {p} {z : ℝ → Spherical.Space n} {t : ℝ} {D : Set ℝ} {w : Spherical.Space n}

theorem curvatures (hz : HasDerivAt z w t)
    (hf : NormalizedOn (k+1) p (Spherical.Space.S n f) D (supp z) (dens (k+1) z))
    (ht : t ∈ interior D)
    (hb : B.s = Spatial.extSupport (z t)) (hs : B.Strict)
    (hσ : ∀ a, sigma (k+1) (B.radii a) = dens (k+1) z t a) :
    HasDerivAt (fun s => inverse (timeMatrix B u z s) i j)
      (L B u (k+1) p f i j (inverse ∘ shape B u) +
        inverseReaction B u (k+1) p f i j (rateAt (k+1) f z t)) t := by
  have h : Hom B.s := hb.symm ▸ homogeneous (z t)
  let V : Newton.Mat n := fun a b => L B u (k+1) p f a b (shape B u) +
    reaction B u (k+1) p f a b (rateAt (k+1) f z t)
  have he : HasDerivAt (timeMatrix B u z) V t :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => radii B u k f a b hz hf ht hb hσ
  exact (inverse_time he (hs u) (time_initial B u hb) i j).congr_deriv
    (inverse_identity B u (k+1) p f i j h hs _)

end RadiiFlow.EvolutionTensor
