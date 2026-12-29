module

public import RadiiFlow.RotationalVariation
public import RadiiFlow.MotionUnique

/-! # Preservation of (ii) and (iii) on pp. 4–5

At an interior latitude both differences increase strictly when p > 1.
The integral over the full latitude interval is constant. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy

namespace RadiiFlow.Rotational
open Loss

variable {n k : ℕ} {p t θ : ℝ} {D : Set ℝ} {a b : Sphere n} {φ : Profile n}
  {H S : ℝ → Profile n} {f σ ψ : ℝ → ℝ} {h s : ℝ → ℝ → ℝ}

/-- The coefficient in Firey's formula on p. 4 when using the ordinary
elementary symmetric polynomial. For the normalized function of (1.3)
the coefficient is k/n, as proved in Slice.gap_eq. -/
theorem Slice.ordinary_gap_eq (hs : Slice n k f σ) (hk : 0 < k) (hkn : k ≤ n)
    (hθ : |θ| < π/2) :
    gap n k (fun x => (n.choose k:ℝ) * σ x) θ =
      ((n-1).choose (k-1):ℝ) * (meridian f θ * parallelRadius f θ ^ (k-1)) := by
  have hn := hk.trans_le hkn
  have ha : (n:ℝ) * (n-1).choose (k-1) = (n.choose k : ℝ) * k := by
    have hc := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hk] at hc
    exact_mod_cast hc
  have he : gap n k (fun x => (n.choose k:ℝ) * σ x) θ =
      (n.choose k:ℝ) * gap n k σ θ := by
    simp only [gap,integral,show ∀ x, weight n x * ((n.choose k:ℝ) * σ x) =
      (n.choose k:ℝ) * (weight n x * σ x) from fun _ => mul_left_comm _ _ _,
      intervalIntegral.integral_const_mul]
    ring
  rw [he,hs.gap_eq hk hkn hθ,← mul_assoc,← mul_div_assoc,← ha]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Firey's inequalities for the positive function h^(p−1)/φ, with
the closure condition at the lower endpoint. -/
structure Conditions (n k : ℕ) (g : ℝ → ℝ) : Prop where
  positive : ∀ θ, |θ| < π/2 → 0 < integral n g θ
  closure : integral n g (-(π/2)) = 0
  strict : ∀ θ, |θ| < π/2 → 0 < gap n k g θ

theorem upper_endpoint (n : ℕ) (g : ℝ → ℝ) : integral n g (π/2) = 0 := by
  rw [integral,intervalIntegral.integral_same]

theorem Path.lower_endpoint (H : Path n k p D ψ h s) (hk : 0 < k) (hkn : k ≤ n)
    (hc : Convex ℝ D) (h₀ : 0 ∈ D) (ht : t ∈ D) (ht₀ : 0 ≤ t) :
    integral n (datum p ψ (h t)) (-(π/2)) = integral n (datum p ψ (h 0)) (-(π/2)) := by
  let F (t) := integral n (datum p ψ (h t)) (-(π/2))
  obtain ⟨hf,hd⟩ := H.variation (show -(π/2) ≤ π/2 by linarith [pi_pos])
  have he (r) (hr : r ∈ interior D) : HasDerivAt F 0 r := by
    simpa only [(H.radii r (interior_subset hr)).left_zero hk hkn,mul_zero] using hd _ hr
  have hh : DifferentiableOn ℝ F (interior D) :=
    fun r hr => (he r hr).differentiableAt.differentiableWithinAt
  exact le_antisymm
    (antitoneOn_of_deriv_nonpos hc hf hh (fun r hr => (he r hr).deriv.le) h₀ ht ht₀)
    (monotoneOn_of_deriv_nonneg hc hf hh (fun r hr => (he r hr).deriv.ge) h₀ ht ht₀)

theorem Path.increasing (H : Path n k p D ψ h s) (hk : 0 < k) (hkn : k ≤ n)
    (hp : 1 < p) (hc : Convex ℝ D) (hθ : |θ| < π/2) :
    StrictMonoOn (fun t => integral n (datum p ψ (h t)) θ) D ∧
    StrictMonoOn (fun t => gap n k (datum p ψ (h t)) θ) D := by
  obtain ⟨hi,hd⟩ := H.variation (abs_lt.mp hθ).2.le
  obtain ⟨hg,hg'⟩ := H.gap_variation hθ
  constructor
  · apply strictMonoOn_of_deriv_pos hc hi
    intro r hr
    rw [(hd r hr).deriv]
    exact mul_pos (sub_pos.mpr hp) ((H.radii _ (interior_subset hr)).integral_pos hk hkn hθ)
  · apply strictMonoOn_of_deriv_pos hc hg
    intro r hr
    rw [(hg' r hr).deriv]
    exact mul_pos (sub_pos.mpr hp) ((H.radii _ (interior_subset hr)).gap_pos hk hkn hθ)

theorem Path.preservation (H : Path n k p D ψ h s) (hk : 0 < k) (hkn : k ≤ n)
    (hp : 1 < p) (hc : Convex ℝ D) (h₀ : 0 ∈ D)
    (hi : Conditions n k (datum p ψ (h 0))) (ht : t ∈ D) (ht₀ : 0 ≤ t) :
    Conditions n k (datum p ψ (h t)) :=
  ⟨fun θ hθ => (hi.positive θ hθ).trans_le
     ((H.increasing hk hkn hp hc hθ).1.monotoneOn h₀ ht ht₀),
   (H.lower_endpoint hk hkn hc h₀ ht ht₀).trans hi.closure,
   fun θ hθ => (hi.strict θ hθ).trans_le
     ((H.increasing hk hkn hp hc hθ).2.monotoneOn h₀ ht ht₀)⟩

theorem meridian_path (hk : 0 < k) (hkn : k ≤ n) (ho : ⟪b.val,a.val⟫ = 0)
    (hD : Motion.Window D) (hφ : Symmetric a φ) (hi : Symmetric a (H 0))
    (cp : Continuous φ) (hpos : ∀ u, 0 < φ u) (hf : ExpandsOn k p φ D H S)
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H)
    (ch : ContinuousOn H.uncurry (D ×ˢ univ)) (cs : ContinuousOn S.uncurry (D ×ˢ univ)) :
    Path n k p D (along ho φ) (fun r => along ho (H r)) (fun r => along ho (S r)) := by
  obtain ⟨g,hg,he⟩ := Motion.of_expander hD hf hs
  have cc : Continuous (circle b a ho) := by unfold circle; fun_prop
  have c : Continuous (fun q : ℝ × ℝ => (q.1,circle b a ho q.2)) :=
    continuous_fst.prodMk (cc.comp continuous_snd)
  have hc : MapsTo (fun q : ℝ × ℝ => (q.1,circle b a ho q.2)) (D ×ˢ univ) (D ×ˢ univ) :=
    fun _ h => ⟨h.1,mem_univ _⟩
  refine ⟨cp.comp cc,fun _ => hpos _,ch.comp c.continuousOn hc,
    fun _ ht _ => ((hf _ ht).2 _).1,cs.comp c.continuousOn hc,?_,?_⟩
  · intro t ht
    have ha := preserved hkn hpos cp hf ch cs hφ hi (hD.nonneg _ ht) (hD.slab ht)
    exact slice hk hkn ho (hf _ ht).1 (Entropy.slice_cont cs ht) ha.1
      (smooth_meridian ho (hg.spatial ht) (he t ht))
  · intro t ht θ
    exact (((hf _ (interior_subset ht)).2 (circle b a ho θ)).2.hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht))

theorem joint (k : ℕ) {g : ℝ → Ambient n → ℝ} (hg : Motion.Geometry D g)
    (he : ∀ t ∈ D, ∀ u : Sphere n, g t u.val = H t u) (hf : ExpandsOn k p φ D H S) :
    ContinuousOn H.uncurry (D ×ˢ univ) ∧ ContinuousOn S.uncurry (D ×ˢ univ) := by
  obtain ⟨ch,cs⟩ := hg.continuous k
  refine ⟨ch.congr (fun q hq => (he _ hq.1 _).symm),cs.congr ?_⟩
  intro q hq
  have hd := hg.hasDensity hq.1 k
  simp_rw [he _ hq.1] at hd
  exact congrFun (((hf _ hq.1).1).unique hd) q.2

/-- The assertion following (ii) and (iii) on p. 5. Symmetry is required
only of the prescribed weight and initial hypersurface. -/
theorem preservation (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p) (ho : ⟪b.val,a.val⟫ = 0)
    (hD : Motion.Window D) (hφ : Symmetric a φ) (hi : Symmetric a (H 0))
    (cp : Continuous φ) (hpos : ∀ u, 0 < φ u) (hf : ExpandsOn k p φ D H S)
    (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H)
    (hi' : Conditions n k (datum p (along ho φ) (along ho (H 0)))) :
    ∀ t ∈ D, Symmetric a (H t) ∧ Symmetric a (S t) ∧
      Conditions n k (datum p (along ho φ) (along ho (H t))) := by
  obtain ⟨g,hg,he⟩ := Motion.of_expander hD hf hs
  obtain ⟨ch,cs⟩ := joint k hg he hf
  have hc : Convex ℝ D := convex_iff_ordConnected.mpr ⟨fun _ h _ h' _ hx =>
    hD.slab h' ⟨(hD.nonneg _ h).trans hx.1,hx.2⟩⟩
  have ha := meridian_path hk hkn ho hD hφ hi cp hpos hf hs ch cs
  intro t ht
  obtain ⟨hh,hσ⟩ := preserved hkn hpos cp hf ch cs hφ hi (hD.nonneg _ ht) (hD.slab ht)
  exact ⟨hh,hσ,ha.preservation hk hkn hp hc hD.start hi' ht (hD.nonneg _ ht)⟩

end RadiiFlow.Rotational
