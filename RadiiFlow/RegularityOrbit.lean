module

public import RadiiFlow.RegularityInitial
public import RadiiFlow.Evolution

/-! # The estimates of §3 on the normalized orbit -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open Function (uncurry)
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation

namespace RadiiFlow

namespace Regularity

variable {n k : ℕ} {p t s r b : ℝ} {φ : Ambient n → ℝ} {x : Ambient n}
    {B : ℝ → Body n} {z : ℝ → Spherical.Space n}

def extension (z : ℝ → Spherical.Space n) (w : Ambient n × ℝ) :=
  extend (Spherical.Space.S n (z w.2)) w.1

/-- Smoothness up to the initial time, in the ordinary one-sided sense. -/
def SmoothEvolution (z : ℝ → Spherical.Space n) : Prop :=
  ContDiffOn ℝ ∞ (extension z) (tube n ×ˢ Ici 0)

theorem realize {f : Spherical.Space n} {s : Profile n}
    (h₀ : 0 < r) (hs : HasDensity k (Spherical.Space.S n f) s)
    (hh : ∀ u, Spherical.Space.S n f u ∈ Icc r b)
    (hr : ∀ u R, PrincipalRadii (Spherical.Space.S n f) u R → ∀ i, R i ∈ Icc r b) :
    ∃ B : Body n, Pinched B r b ∧ B.s = extend (Spherical.Space.S n f) ∧
      Entropy.bodyS k B = s := by
  choose R hR he using hs
  let B : Body n :=
    { s := extend (Spherical.Space.S n f)
      smooth := Spherical.Space.smooth f
      positive := fun u => by rw [extend_dir]; exact h₀.trans_le (hh u).1
      radii := fun u => R u ∘ Tuple.sort (R u)
      ordered := fun u => Tuple.monotone_sort _
      principal := fun u => by
        simp only [extend_dir]
        exact ((hR u).reorder (Tuple.sort _)).2 }
  refine ⟨B,⟨?_,fun u i => hr u _ (hR u) (Tuple.sort (R u) i)⟩,rfl,?_⟩
  · intro u
    change extend (Spherical.Space.S n f) u.val ∈ Icc r b
    rw [extend_dir]
    exact hh u
  · funext u
    change sigma k (fun i => R u ((Tuple.sort (R u)) i)) = s u
    rw [← he u, sigma, sigma, pk_perm k (R u) (Tuple.sort (R u))]

theorem cone_eq {P : Body n} {f : C(Sphere n, ℝ)} (he : P.s = extend f) :
    Cone.support P = extend f := by
  funext x
  by_cases hx : x = 0
  · subst x
    simp [Cone.support,extend]
  let u : Directions n := ⟨_,unit_mem hx⟩
  have hu : P.s (unit x) = f u := by rw [he]; exact extend_dir f u
  rw [Cone.support,hu,extend,dite_eq_right hx]
  rfl

theorem normalized {s : ℝ → Profile n}
    (H : NormalizedOn k p (profile φ) (Ici 0) (fun t => ⇑(Spherical.Space.S n (z t))) s)
    (hB : ∀ t ∈ Ici (0:ℝ), (B t).s = extend (Spherical.Space.S n (z t)))
    (hs : ∀ t ∈ Ici (0:ℝ), Entropy.bodyS k (B t) = s t) :
    Motion (Ici 0) k p φ B := by
  have he (t) (ht : t ∈ Ici (0:ℝ)) : Entropy.bodyH (B t) = ⇑(Spherical.Space.S n (z t)) := by
    ext u
    rw [Entropy.bodyH,hB t ht,extend_dir]
  intro t ht
  change HasDensity k (Entropy.bodyH (B t)) (Entropy.bodyS k (B t)) ∧ ∀ u, _
  simp only [he t ht,hs t ht]
  refine ⟨(H t ht).1,fun u => ⟨((H t ht).2 u).1,?_⟩⟩
  exact ((H t ht).2 u).2.congr (fun w hw => congrFun (he w hw) u) (congrFun (he t ht) u)

/-- A smooth extension of the profile at unit vectors suffices. -/
theorem smooth_datum {f : C(Sphere n, ℝ)} (g : Ambient n → ℝ)
    (hg : ∀ u : Sphere n, g u.val = f u)
    (hs : ∀ u : Sphere n, ContDiffAt ℝ ∞ g u.val) (v : Sphere n) :
    ContDiffAt ℝ ∞ (extend f) v.val := by
  have hn := tube_ne (tube_sphere n v.prop)
  let u : Directions n := ⟨_,unit_mem hn⟩
  have hc := (contDiffAt_norm ℝ hn).mul ((hs u).comp (f := Continuation.unit) v.val
    (unit_smooth hn))
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hn] with y hy
  rw [extend,dite_eq_right hy]
  exact congrArg (fun z : ℝ => ‖y‖ * z) (hg ⟨_,unit_mem hy⟩).symm

/-- Smoothness of an extension of the solution near unit vectors implies
smoothness of the homogeneous extension on the fixed annulus. -/
theorem smooth_of_sphere (g : ℝ → Ambient n → ℝ)
    (hg : ∀ t ∈ Ici (0:ℝ), ∀ u : Sphere n, g t u.val = Spherical.Space.S n (z t) u)
    (hs : ∀ t ∈ Ici (0:ℝ), ∀ u : Sphere n, ContDiffWithinAt ℝ ∞ (uncurry g)
      (Ici 0 ×ˢ univ) (t,u.val)) : SmoothEvolution z := by
  let W : Ambient n × ℝ → ℝ × Ambient n := fun w => (w.2,Continuation.unit w.1)
  have he (w : Ambient n × ℝ) (hw : w ∈ tube n ×ˢ Ici 0) :
      extension z w = ‖w.1‖ * uncurry g (W w) := by
    have hn := tube_ne hw.1
    rw [extension,extend,dite_eq_right hn]
    exact congrArg (fun a : ℝ => ‖w.1‖ * a) (hg _ hw.2 ⟨_,unit_mem hn⟩).symm
  apply ContDiffOn.congr _ he
  intro w hw
  have hn := tube_ne hw.1
  have hu : ContDiffAt ℝ ∞ W w := contDiffAt_snd.prodMk
    ((unit_smooth hn).comp (f := Prod.fst) w contDiffAt_fst)
  exact ((contDiffAt_norm ℝ hn).comp (f := Prod.fst) w contDiffAt_fst).contDiffWithinAt.mul
    ((hs _ hw.2 ⟨_,unit_mem hn⟩).comp (g := uncurry g) (s := tube n ×ˢ Ici 0) (t := Ici 0 ×ˢ univ) w hu.contDiffWithinAt
      (fun _ hx => ⟨hx.2,mem_univ _⟩))

end Regularity

namespace Orbit.Evolution

open RadiiFlow.Regularity

variable {n k : ℕ} {p r b : ℝ} {φ : Profile n} {hk : 0 < k} {z : ℝ → Spherical.Space n}

/-- For a smooth solution, only the two-sided bounds on h and on the principal
radii remain to be supplied by §2. -/
theorem bounds_of_radii (F : Evolution hk p φ z)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ (extend ⟨φ,F.contφ⟩) u.val)
    (hs : SmoothEvolution z) (hr : 0 < r) (hb : r ≤ b)
    (hh : ∀ t ∈ Ici (0:ℝ), ∀ u, (Model n hk).S (z t) u ∈ Icc r b)
    (hrad : ∀ t ∈ Ici (0:ℝ), ∀ u R, PrincipalRadii ((Model n hk).S (z t)) u R →
      ∀ i, R i ∈ Icc r b) :
    Nonempty ((Model n hk).Bounds (z '' Ici 0)) := by
  let ψ := extend (n := n) (⟨φ,F.contφ⟩ : C(Sphere n, ℝ))
  have he : profile ψ = φ := by funext u; exact extend_dir _ u
  have hp (u : Sphere n) : 0 < ψ u.val := by
    change 0 < profile ψ u
    rw [he]
    exact F.posφ u
  let : Nonempty (Body n) := ⟨Entropy.unitSupport n⟩
  choose! B hpin hB hd using fun t ht =>
    realize (f := z t) hr (F.motion t ht).1 (hh t ht) (hrad t ht)
  have he' (t) (ht : t ∈ Ici (0:ℝ)) : Cone.support (B t) = extend ((Model n hk).S (z t)) :=
    cone_eq (hB t ht)
  have hc : ContDiffOn ℝ ∞ (uncurry (cone B)) (tube n ×ˢ Ici 0) :=
    ContDiffOn.congr hs (fun w hw => congrFun (he' w.2 hw.2) w.1)
  have hn : Motion (Ici 0) k p ψ B :=
    normalized (z := z) (s := fun t => density (Model n hk) (z t))
      (by rw [he]; exact F.motion) hB hd
  choose M hM using orbit_bound hk F.dim hφ hp hr hb hc hpin hn
  refine ⟨⟨innerBand n,M,innerBand_open n,sphere_innerBand n,?_,?_,r,r,hr,hr,?_,?_⟩⟩
  · rintro _ ⟨t,ht,rfl⟩ x hx
    rw [← he' t ht]
    exact (Cone.smooth (B t) (tube_ne (band_tube n (inner_band_sub n hx)))).contDiffWithinAt
  · rintro j _ ⟨t,ht,rfl⟩ x hx
    rw [← he' t ht]
    exact hM j t ht x hx
  · rintro _ ⟨t,ht,rfl⟩ u
    exact (hh t ht u).1
  · rintro _ ⟨t,ht,rfl⟩ u
    obtain ⟨R,hR,_⟩ := (F.motion t ht).1 u
    exact ⟨R,hR,fun i => (hrad t ht u R hR i).1⟩

/-- Equivalent formulation in terms of the two bounds for the principal
curvatures in §2. -/
theorem bounds_of_curvatures (F : Evolution hk p φ z)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ (extend ⟨φ,F.contφ⟩) u.val)
    (hs : SmoothEvolution z) {a c C : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hh : ∀ t ∈ Ici (0:ℝ), ∀ u, (Model n hk).S (z t) u ∈ Icc a b)
    (hκ : ∀ t ∈ Ici (0:ℝ), ∀ u R, PrincipalRadii ((Model n hk).S (z t)) u R →
      ∀ i, (R i)⁻¹ ∈ Icc c C) :
    Nonempty ((Model n hk).Bounds (z '' Ici 0)) := by
  obtain ⟨u⟩ := directions_nonempty n
  have h₀ := hh 0 (mem_Ici.mpr le_rfl) u
  have hab := h₀.1.trans h₀.2
  refine F.bounds_of_radii hφ hs (lt_min ha (inv_pos.mpr hC))
    ((min_le_left _ _).trans (hab.trans (le_max_left b c⁻¹))) ?_ ?_
  · exact fun t ht v => Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hh t ht v)
  · intro t ht v R hR i
    have h := hκ t ht v R hR i
    have hl := one_div_le_one_div_of_le (inv_pos.mpr (hR.1 i)) h.2
    have hu := one_div_le_one_div_of_le hc h.1
    simp only [one_div,inv_inv] at hl hu
    exact ⟨(min_le_right _ _).trans hl,hu.trans (le_max_right _ _)⟩

end Orbit.Evolution
end RadiiFlow
