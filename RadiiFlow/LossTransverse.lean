module

public import RadiiFlow.LossSphere

/-! # The sign of the spherical Hessian in Example 4.1

For the weight in Example 4.1 the tensor in (2.3) has a negative
meridian direction along the equator. It has a positive transverse
direction at every point, including the poles. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.Loss

open Real Set Filter Topology
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Homotopy ChristoffelMinkowski.Spherical

variable {n k : ℕ} {p q : ℝ}

/-- The root of the weight as a function of the axial coordinate. -/
theorem root_height (hq : 0 < q) (a u : Sphere n) :
    rotational a (weight q) u ^ (1/q) = 3/2 - sin (latitude a u)^2 := by
  rw [rotational,weight,← rpow_mul (base_pos _).le,mul_one_div_cancel hq.ne',rpow_one,base]
  linarith [sin_sq_add_cos_sq (latitude a u)]

/-- Restrict the root to the great circle with initial point u and
velocity v. This expression also applies at the two poles. -/
theorem root_hasRadius (hq : 0 < q) (a u v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) :
    HasRadius u v ho (fun x => rotational a (weight q) x ^ (1/q))
      (3/2 + sin (latitude a u)^2 - 2*⟪a.val,v.val⟫^2) := by
  let A := sin (latitude a u)
  let B := ⟪a.val,v.val⟫
  let g (t : ℝ) := cos t * A + sin t * B
  let d (t : ℝ) := -sin t * A + cos t * B
  have hg (t) : HasDerivAt g (d t) t :=
    ((hasDerivAt_cos t).mul_const A).fun_add ((hasDerivAt_sin t).mul_const B)
  have hd : HasDerivAt d (-A) 0 := by
    simpa only [d,cos_zero,sin_zero,neg_mul,one_mul,zero_mul,neg_zero,add_zero] using
      ((hasDerivAt_sin 0).fun_neg.mul_const A).fun_add ((hasDerivAt_cos 0).mul_const B)
  refine ⟨fun t => -(d t * g t + g t * d t), Eventually.of_forall fun t => ?_,?_⟩
  · have he : (fun s => rotational a (weight q) (circle u v ho s) ^ (1/q)) =
        fun s => 3/2 - g s * g s := by
      funext s
      rw [root_height hq,latitude_circle,pow_two]
    rw [he]
    exact ((hg t).fun_mul (hg t)).const_sub _
  · refine ((hd.fun_mul (hg 0)).fun_add ((hg 0).fun_mul hd)).fun_neg.congr_deriv ?_
    simp only [g,d,A,B,sin_zero,cos_zero,root_height hq]
    ring

/-- The diagonal entry of the tensor in (2.3) in any unit direction. -/
theorem root_radius (hq : 0 < q) (a u v : Sphere n) (ho : ⟪u.val,v.val⟫ = 0) :
    let φ := rotational a (weight q)
    deriv (deriv (fun s => φ (circle u v ho s) ^ (1/q))) 0 + φ u ^ (1/q) =
      3/2 + sin (latitude a u)^2 - 2*⟪a.val,v.val⟫^2 := by
  intro φ
  obtain ⟨d,hd,hd'⟩ := root_hasRadius hq a u v ho
  have he : deriv (fun s => φ (circle u v ho s) ^ (1/q)) =ᶠ[𝓝 (0:ℝ)] d :=
    hd.mono fun _ h => h.deriv
  rw [(hd'.congr_of_eventuallyEq he).deriv,sub_add_cancel]

theorem root_transverse (hq : 0 < q) (a u v : Sphere n)
    (ho : ⟪u.val,v.val⟫ = 0) (ha : ⟪a.val,v.val⟫ = 0) :
    let φ := rotational a (weight q)
    deriv (deriv (fun s => φ (circle u v ho s) ^ (1/q))) 0 + φ u ^ (1/q) =
      3/2 + sin (latitude a u)^2 := by
  simpa only [ha,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using root_radius hq a u v ho

/-- At each point there is a unit tangent perpendicular to the axis. -/
theorem transverse_direction (hn : 2 ≤ n) (a u : Sphere n) :
    ∃ v : Sphere n, ⟪u.val,v.val⟫ = 0 ∧ ⟪a.val,v.val⟫ = 0 := by
  let S := ({u.val,a.val} : Set (Ambient n))
  let W := Submodule.span ℝ S
  have hs : S.ncard ≤ 2 := by
    by_cases h : u.val = a.val
    · simp [S,h]
    exact (Set.ncard_pair h).le
  have hW : Module.finrank ℝ W ≤ 2 :=
    (finrank_span_le_ncard S (by unfold S; simp)).trans hs
  have hne : Wᗮ ≠ ⊥ := by
    intro he
    rw [Submodule.orthogonal_eq_bot_iff.mp he,finrank_top] at hW
    simp [Ambient] at hW
    omega
  obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v : Sphere n := ⟨‖w‖⁻¹ • w,by simp [norm_smul,hw']⟩
  have hv : v.val ∈ Wᗮ := Wᗮ.smul_mem _ hw
  have h (x) (hx : x ∈ S) : ⟪x,v.val⟫ = 0 :=
    (Submodule.mem_orthogonal W _).mp hv x (Submodule.subset_span hx)
  exact ⟨v,h _ (by simp [S]),h _ (by simp [S])⟩

/-- For the parameters of Example 4.1 a positive direction exists
everywhere. At any equatorial point the meridian entry equals −1/2. -/
theorem example_root_signs (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Directions n) :
    let q := p+k-1
    let φ := rotational a (weight q)
    (∀ u : Sphere n, ∃ v : Sphere n, ∃ ho : ⟪u.val,v.val⟫ = 0,
      ⟪a.val,v.val⟫ = 0 ∧
      0 < deriv (deriv (fun s => φ (circle u v ho s) ^ (1/q))) 0 + φ u ^ (1/q)) ∧
    (∀ u : Sphere n, ∀ ho : ⟪u.val,a.val⟫ = 0,
      deriv (deriv (fun s => φ (circle u a ho s) ^ (1/q))) 0 + φ u ^ (1/q) = -(1/2)) := by
  intro q φ
  constructor
  · intro u
    obtain ⟨v,ho,ha⟩ := transverse_direction (by omega) a u
    refine ⟨v,ho,ha,?_⟩
    rw [root_transverse hp a u v ho ha]
    positivity
  · intro u ho
    rw [root_radius hp a u a ho,sin_latitude,real_inner_comm u.val a.val,ho,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    norm_num

/-- The tensor is indefinite at an equatorial point. -/
theorem example_indefinite (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1) (a : Directions n) :
    let q := p+k-1
    let φ := rotational a (weight q)
    ∃ u v : Sphere n, ∃ ho : ⟪u.val,a.val⟫ = 0, ∃ hv : ⟪u.val,v.val⟫ = 0,
      ⟪a.val,v.val⟫ = 0 ∧
      deriv (deriv (fun s => φ (circle u a ho s) ^ (1/q))) 0 + φ u ^ (1/q) = -(1/2) ∧
      deriv (deriv (fun s => φ (circle u v hv s) ^ (1/q))) 0 + φ u ^ (1/q) = 3/2 := by
  intro q φ
  obtain ⟨u,hu,_⟩ := transverse_direction (by omega) a a
  have ho : ⟪u.val,a.val⟫ = 0 := (real_inner_comm a.val u.val).trans hu
  obtain ⟨v,hv,ha,_⟩ := (example_root_signs hk hkn hp a).1 u
  refine ⟨u,v,ho,hv,ha,(example_root_signs hk hkn hp a).2 u ho,?_⟩
  rw [root_transverse hp a u v hv ha,sin_latitude,hu]
  norm_num

/-- In Example 4.1 the tensor in (2.3) is nowhere negative definite. -/
theorem example_not_negative_definite (hk : 0 < k) (hkn : k < n) (hp : 0 < p+k-1)
    (a : Directions n) :
    let q := p+k-1
    let φ := rotational a (weight q)
    ¬ ∃ u : Sphere n, ∀ v : Sphere n, ∀ ho : ⟪u.val,v.val⟫ = 0,
      deriv (deriv (fun s => φ (circle u v ho s) ^ (1/q))) 0 + φ u ^ (1/q) < 0 := by
  rintro q φ ⟨u,hu⟩
  obtain ⟨v,ho,_,hv⟩ := (example_root_signs hk hkn hp a).1 u
  exact hv.not_ge (hu v ho).le

end RadiiFlow.Loss
