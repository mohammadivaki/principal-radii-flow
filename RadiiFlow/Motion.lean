module

public import RadiiFlow.MotionLift
public import ChristoffelMinkowski.LabelFlowInitialBounds

/-! # The normal motion (1.1) with the prescribed initial embedding

The parametrization is defined on the whole time interval of (1.3).
It is unique for any positive continuous weight. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.LabelFlow ChristoffelMinkowski.Continuation

namespace RadiiFlow.Motion

variable {n k : ℕ} {p : ℝ} {D : Set ℝ} {s : ℝ → Ambient n → ℝ}
  {φ : Profile n} {H S : ℝ → Profile n} {Z : Surface n} {w : Sphere n → Sphere n}

/-- We use the diffeomorphism given by the Gauss map of the initial
embedding, as in ChristoffelMinkowski.LabelFlowParameters. -/
theorem initial_labels (hD : Window D) (hg : Geometry D s)
    (hi : Function.Injective Z) (hm : Immersed Z) (ho : Embedding.Outward Z w)
    (hh : ∀ u : Sphere n, s 0 u.val = Embedding.support Z u) :
    Labels (fun x => (w (directionOf x)).val) w := by
  obtain ⟨B,h₀,hB⟩ := hg.model hD.start
  let W : Slice n := ⟨Z,0,w,0,0⟩
  have he (y) : W.X y - (0 : Ambient n) = B.embedding (W.ν y) := by
    change Z y - (0 : Ambient n) = B.embedding (w y)
    rw [sub_zero,hg.gauss hD.start ho hh,gauss_eq h₀]
    rfl
  let f := fun x => (w (directionOf x)).val
  have hf (y : Sphere n) : f y.val = (w y).val := by simp [f,direction_unit]
  have hc : ∀ y : Sphere n, ContDiffAt ℝ ∞ f y.val :=
    initial_smooth (Z:=W) hB hm he
  refine ⟨hf,initial_bijective (Z:=W) ho hi he,hc,?_⟩
  intro y
  have hb : ContDiffAt ℝ ∞ B.gauss (f y.val) := by rw [hf]; exact B.gauss_smooth _
  have heq (u : Directions n) : (B.gauss ∘ f) u.val = Z u := by
    rw [Function.comp_apply,hf,hg.gauss hD.start ho hh,gauss_eq h₀]
  have hinj := tangent_immersion hm heq y (hb.comp y.val (hc y))
  rw [fderiv_comp _ (hb.differentiableAt (by simp)) ((hc y).differentiableAt (by simp))] at hinj
  intro v hv u hu he'
  exact hinj hv hu (congrArg (fderiv ℝ B.gauss (f y.val)) he')

/-- Starting with the inverse Gauss map at time zero. -/
theorem gauss_motion (hD : Window D) (hkn : k ≤ n) (hf : ExpandsOn k p φ D H S)
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H) :
    ∃ X ν, ν 0 = id ∧ Solves k p φ D X ν ∧ EqOn (support X) H D := by
  obtain ⟨s,hg,he⟩ := of_expander hD hf hs
  have hi : Labels (id : Ambient n → Ambient n) id := by
    refine ⟨fun _ => rfl,Function.bijective_id,fun _ => contDiffAt_id,fun y => ?_⟩
    rw [fderiv_id]
    exact Function.injective_id.injOn
  obtain ⟨X,ν,hν,hX,hH,_⟩ := lift_with_labels hD hkn hf hg he hi
  exact ⟨X,ν,hν,hX,hH⟩

/-- Starting with any smooth strictly convex embedding of the given
initial hypersurface. -/
theorem reparametrize (hD : Window D) (hkn : k ≤ n) (hf : ExpandsOn k p φ D H S)
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H)
    (hZ : InitialHypersurface Z) (hi : H 0 = Embedding.support Z) :
    ∃ X ν, X 0 = Z ∧ Solves k p φ D X ν ∧ EqOn (support X) H D := by
  obtain ⟨s,hg,he⟩ := of_expander hD hf hs
  choose w hw using hZ.supporting
  have ho : Embedding.Outward Z w :=
    ⟨hw,hZ.strictInitial.width,fun y => immersed_tangent hZ.immersion (hw y)⟩
  have hh (u : Sphere n) : s 0 u.val = Embedding.support Z u :=
    (he _ hD.start u).trans (congrFun hi _)
  have hl := initial_labels hD hg hZ.injective hZ.immersion ho hh
  obtain ⟨X,ν,hν,hX,hH,hx⟩ := lift_with_labels hD hkn hf hg he hl
  refine ⟨X,ν,ContinuousMap.ext fun y => ?_,hX,hH⟩
  rw [hx _ hD.start,hν,hg.gauss hD.start ho hh]

/-- Existence and uniqueness of the solution of (1.1) on the interval
of the smooth solution of (1.3). -/
theorem lift (hD : Window D) (hkn : k ≤ n)
    (hφ : ∀ u, 0 < φ u) (cp : Continuous φ) (hf : ExpandsOn k p φ D H S)
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H)
    (hZ : InitialHypersurface Z) (hi : H 0 = Embedding.support Z) :
    ∃ X ν, X 0 = Z ∧ Solves k p φ D X ν ∧ EqOn (support X) H D ∧
      ∀ Y μ, Y 0 = Z → Solves k p φ D Y μ → EqOn X Y D ∧ EqOn ν μ D := by
  obtain ⟨X,ν,h₀,hX,hH⟩ := reparametrize hD hkn hf hs hZ hi
  exact ⟨X,ν,h₀,hX,hH,fun _ _ h₁ hY => hX.unique hY hD hkn hφ cp (h₀.trans h₁.symm)⟩

/-- Initial data for the scalar problem obtained from the given embedding.
The representative is the positively homogeneous support of degree one. -/
theorem initial_support (hZ : InitialHypersurface Z) (hp : ∀ u, 0 < Embedding.support Z u) :
    ∃ b : Ambient n → ℝ, Newton.Smooth b ∧ (∀ u : Sphere n, 0 < b u.val) ∧
      (∀ u v : Sphere n, ⟪u.val,v.val⟫ = 0 → 0 < Newton.form b u.val v.val v.val) ∧
      (fun u : Sphere n => b u.val) = Embedding.support Z := by
  let b := extend (Embedding.support Z)
  have he : (fun u : Sphere n => b u.val) = Embedding.support Z := funext (extend_dir _)
  choose r hr using hZ.radii
  have hd : Prescribed 1 (Embedding.support Z) (fun u => pk 1 (r u)) :=
    fun u => ⟨_,hr u,rfl⟩
  have hs : Newton.Smooth b := smooth_support hd hZ.injective hZ.immersion
  refine ⟨b,hs,fun u => (hp u).trans_eq (congrFun he _).symm,?_,he⟩
  intro u v ho
  have hu : PrincipalRadii (fun w => b w.val) u (r u) := by rw [he]; exact hr u
  obtain ⟨c,hc,hc'⟩ := isCompact_univ.exists_forall_le'
    (continuous_of_discreteTopology (f:=r u)).continuousOn (fun i _ => hu.1 i)
  exact hc.trans_le (form_lower hs hu (fun i => hc' i trivial) v ho)

/-- Short-time existence and uniqueness for (1.1) starting with the
original embedding, without assuming existence of a scalar solution. -/
theorem short_time (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    {ψ : Ambient n → ℝ} (hψ : Newton.Smooth ψ) (hψ₀ : ∀ u : Sphere n, 0 < ψ u.val)
    (hZ : InitialHypersurface Z) (hp : ∀ u, 0 < Embedding.support Z u) :
    ∃ T : ℝ, 0 < T ∧ ∃ X ν, X 0 = Z ∧ Solves k p (fun u => ψ u.val) (Ico 0 T) X ν ∧
      ∀ Y μ, Y 0 = Z → Solves k p (fun u => ψ u.val) (Ico 0 T) Y μ →
        EqOn X Y (Ico 0 T) ∧ EqOn ν μ (Ico 0 T) := by
  obtain ⟨b,hs,hb,hr,he⟩ := initial_support hZ hp
  obtain ⟨T,hT,H,S,h₀,hsm,hf,_⟩ := Local.short_time hk hkn p hψ hψ₀ hs hb hr
  have hf' : ExpandsOn k p (fun u => ψ u.val) (Ico 0 T) H S := by
    intro t ht
    obtain ⟨hd,h⟩ := hf t (Ico_subset_Icc_self ht)
    exact ⟨hd,fun u => ⟨(h u).1,(h u).2.mono Ico_subset_Icc_self⟩⟩
  have hs' (t) (ht : t ∈ Ico 0 T) (_ : 0 < t) : Local.SmoothOn t H := by
    obtain ⟨g,hg,hg',hg''⟩ := hsm
    have hc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
    exact ⟨g,hg,hg',fun r h u => (hg'' r (hc h) u).mono (prod_mono_left hc)⟩
  obtain ⟨X,ν,hX,hν,_,hu⟩ := lift (Window.finite hT) hkn hψ₀ hψ.cont hf' hs' hZ (h₀.trans he)
  exact ⟨T,hT,X,ν,hX,hν,hu⟩

end RadiiFlow.Motion
