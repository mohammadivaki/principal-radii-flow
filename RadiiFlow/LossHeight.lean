module

public import RadiiFlow.LossExample

/-! # The evolving rotational profile in height coordinates

Writing a smooth rotational solution as G(sin θ,t) also gives the values
of the two radii at the poles, where the latitude formula involves tan θ. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Homotopy ChristoffelMinkowski.Spherical

variable {n : ℕ} {G : Plane → ℝ}

def inLatitude (G : Plane → ℝ) (z : Plane) := G (sin z.1,z.2)

theorem inLatitude_smooth (hs : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (inLatitude G) :=
  hs.comp (contDiff_fst.sin.prodMk contDiff_snd)

def parallelHeight (G : Plane → ℝ) (z : Plane) := G z - z.1 * dx G z

def meridianHeight (G : Plane → ℝ) (z : Plane) :=
  parallelHeight G z + (1 - z.1 ^ 2) * dx (dx G) z

theorem parallelHeight_cont (hs : ContDiff ℝ ∞ G) : Continuous (parallelHeight G) :=
  hs.continuous.sub (continuous_fst.mul (dx_smooth hs).continuous)

theorem meridianHeight_cont (hs : ContDiff ℝ ∞ G) : Continuous (meridianHeight G) :=
  (parallelHeight_cont hs).add
    ((continuous_const.sub (continuous_fst.pow 2)).mul (dx_smooth (dx_smooth hs)).continuous)

private theorem dx_inLatitude (hs : ContDiff ℝ ∞ G) (t : ℝ) :
    deriv (slice (inLatitude G) t) = fun θ => dx G (sin θ,t) * cos θ := by
  funext θ
  exact (((slice_smooth hs t).differentiable (by simp) (sin θ)).hasDerivAt.comp θ
    (hasDerivAt_sin θ)).deriv

theorem meridian_inLatitude (hs : ContDiff ℝ ∞ G) (t θ : ℝ) :
    meridian (slice (inLatitude G) t) θ = meridianHeight G (sin θ,t) := by
  have hd : HasDerivAt (fun x => dx G (sin x,t))
      (dx (dx G) (sin θ,t) * cos θ) θ :=
    ((slice_smooth (dx_smooth hs) t).differentiable (by simp) (sin θ)).hasDerivAt.comp θ
      (hasDerivAt_sin θ)
  rw [meridian, dx_inLatitude hs, (hd.fun_mul (hasDerivAt_cos θ)).deriv]
  simp only [meridianHeight,parallelHeight,slice,inLatitude,show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith [sin_sq_add_cos_sq θ]]
  ring

theorem parallel_inLatitude (hs : ContDiff ℝ ∞ G) (t θ : ℝ) :
    parallelRadius (slice (inLatitude G) t) θ = parallelHeight G (sin θ,t) := by
  unfold parallelRadius
  split
  next h =>
    rw [meridian_inLatitude hs,meridianHeight]
    simp only [show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith [sin_sq_add_cos_sq θ],h]
    ring
  next h =>
    rw [transverse,dx_inLatitude hs,tan_eq_sin_div_cos]
    simp only [parallelHeight,slice,inLatitude]
    field_simp

private theorem pole_axis {a u : Sphere n} (hp : |latitude a u| = π / 2) :
    a.val = sin (latitude a u) • u.val := by
  have hc : cos (latitude a u) = 0 := by rw [← cos_abs,hp,cos_pi_div_two]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,norm_eq_of_mem_sphere,real_inner_smul_right,
    ← sin_latitude,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,sq_abs]
  nlinarith [sin_sq_add_cos_sq (latitude a u)]

theorem height_at_pole (hs : ContDiff ℝ ∞ G) (t : ℝ)
    {a u : Sphere n} (hp : |latitude a u| = π / 2) (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) :
    HasRadius u v ho (rotational a (slice (inLatitude G) t))
      (parallelHeight G (sin (latitude a u),t)) := by
  let A := sin (latitude a u)
  have he (x : ℝ) : rotational a (slice (inLatitude G) t) (circle u v ho x) =
      G (cos x * A,t) := by
    have hz : ⟪a.val,v.val⟫ = 0 := by rw [pole_axis hp,real_inner_smul_left,ho,mul_zero]
    simp only [rotational,slice,inLatitude,latitude_circle,hz,mul_zero,add_zero,A]
  refine ⟨fun x => dx G (cos x * A,t) * (-sin x * A), ?_, ?_⟩
  · simp_rw [he]
    refine Eventually.of_forall fun x => ?_
    have hd := ((slice_smooth hs t).differentiable (by simp) (cos x * A)).hasDerivAt
    exact hd.comp x ((hasDerivAt_cos x).mul_const A)
  · have hd : HasDerivAt (fun x => dx G (cos x * A,t))
        (dx (dx G) (cos 0 * A,t) * (-sin 0 * A)) 0 :=
      ((slice_smooth (dx_smooth hs) t).differentiable (by simp) _).hasDerivAt.comp 0
        ((hasDerivAt_cos 0).mul_const A)
    convert hd.fun_mul ((hasDerivAt_sin 0).fun_neg.mul_const A) using 1
    simp only [parallelHeight,rotational,slice,inLatitude,sin_zero,cos_zero,A,one_mul]
    ring

theorem height_frame (hs : ContDiff ℝ ∞ G) (t : ℝ) (j : Fin n) (a u : Sphere n) :
    ∃ e : OrthonormalBasis (Fin n) ℝ (Tangent u),
      ∀ (v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0),
        HasRadius u v ho (rotational a (slice (inLatitude G) t))
          (∑ i, spectrum j (meridian (slice (inLatitude G) t) (latitude a u))
            (parallelRadius (slice (inLatitude G) t) (latitude a u)) i *
            ⟪e i,tangentVector u v ho⟫ ^ 2) := by
  rcases (latitude_bound a u).eq_or_lt with h | h
  · obtain ⟨_,e,_⟩ := principal_constant u zero_lt_one
    refine ⟨e,fun v ho => ?_⟩
    have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
    have hc : cos (latitude a u) = 0 := by rw [← cos_abs,h,cos_pi_div_two]
    have he : meridian (slice (inLatitude G) t) (latitude a u) =
        parallelRadius (slice (inLatitude G) t) (latitude a u) := by rw [parallelRadius,ite_eq_left hc]
    rw [spectrum_form _ _ _ _ _ hn,he,sub_self,zero_mul,add_zero,parallel_inLatitude hs]
    exact height_at_pole hs t h v ho
  · obtain ⟨e,he⟩ := meridian_frame h j
    refine ⟨e,fun v ho => ?_⟩
    have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
    rw [spectrum_form _ _ _ _ _ hn,parallelRadius,ite_eq_right (latitude_cos_pos h).ne',he v ho]
    exact radius_away_poles h v ho (slice_smooth (inLatitude_smooth hs) t)

end RadiiFlow.Loss
