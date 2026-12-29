module

public import RadiiFlow.UniformBounds
public import RadiiFlow.RegularitySlab
public import RadiiFlow.Convergence

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open LabelFlow Continuation Spherical.Newton Parabolic
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000
variable {n k : ℕ} {p T : ℝ} {φ : Ambient n → ℝ} {s : Ambient n → ℝ}
  {z : ℝ → Spherical.Space n}

open Orbit

structure NormalizedSolution (hk : 0 < k) (p : ℝ) (φ s : Ambient n → ℝ)
    (z : ℝ → Spherical.Space n) : Prop where
  initial : supp z 0 = scaledInitial p φ s
  flow : ∀ b, 0 < b → Slab k p φ b z
  evolution : Orbit.Evolution hk p (fun v => φ v.val) z
  estimates : Nonempty ((Model n hk).Bounds (z '' Ici 0))

theorem global_of_estimates (hk : 0 < k) (hkn : k ≤ n) (hp : 1 < p)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hs : Smooth s) (hpos : ∀ u : Directions n, 0 < s u.val)
    (hstrict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < form s u.val v.val v.val)
    (h : EstimatesFor k p φ) : ∃ z, NormalizedSolution hk p φ s z := by
  have hb (t) (ht : 0 < t) (w : ℝ → Spherical.Space n) (hm : massCondition p φ (w 0))
      (F : ∀ b ∈ Ioo 0 t, Slab k p φ b w) :
      Nonempty ((Model n hk).Bounds (w '' Ico 0 t)) := by
    obtain ⟨r,b,hr,hh,hR⟩ := h (Ico 0 t) w (convex_Ico _ _) ⟨le_rfl,ht⟩
      (fun a ha h => by rw [interior_Ico]; exact ⟨h,ha.2⟩) hm (Trajectory.finite F)
    exact Regularity.bounds_ico hk hkn hφ hφ₀ ht F hr hh hR
  obtain ⟨z,he,hf,H⟩ := normalized_global hk hkn (by linarith) hφ hφ₀ hs hpos hstrict hb
  obtain ⟨r,b,hr,hh,hR⟩ := h (Ici 0) z (convex_Ici _) le_rfl
    (fun a _ h => by rwa [interior_Ici]) H.init (Trajectory.global hf)
  obtain ⟨u⟩ := directions_nonempty n
  have hu := hh 0 le_rfl u
  exact ⟨z,he,hf,H,H.bounds_of_radii (Regularity.smooth_datum φ (fun _ => rfl) hφ)
    (Regularity.smooth_of_slabs hφ hf) hr (hu.1.trans hu.2) hh hR⟩

def SmoothLimit (k : ℕ) (p : ℝ) (φ : Ambient n → ℝ) (z : ℝ → Spherical.Space n) :=
  ∃ (h : C(Sphere n,ℝ)) (c : ℝ), Smooth (extend h) ∧
    Soliton k p (fun u => φ u.val) h c ∧
    Entropy.moment (dω n) (fun u => φ u.val) p h = Entropy.mass (dω n) (fun u => φ u.val) ∧
    SmoothConvergence (fun t => extend (Spherical.Space.S n (z t))) (extend h) ∧
    SmoothConvergence (fun t => inverseGauss (Spherical.Space.S n (z t))) (inverseGauss h)

theorem NormalizedSolution.limit {hk : 0 < k} (H : NormalizedSolution hk p φ s z)
    (hp : 1 < p) : SmoothLimit k p φ z := by
  obtain ⟨x,_,_,hm,he,ht⟩ := H.evolution.smooth_convergence H.estimates.some hp
  exact ⟨_,_,Spherical.Space.smooth x,he,hm,ht⟩

theorem normalized_1_1 (hk : 0 < k) (hkn : k < n) (hp : (k : ℝ)+1 ≤ p)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hroot : Estimates.PositiveRoot (p + k - 1) (fun u : Sphere n => φ u.val))
    (hs : Smooth s) (hpos : ∀ u : Directions n, 0 < s u.val)
    (hstrict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < form s u.val v.val v.val) :
    ∃ z, NormalizedSolution hk p φ s z ∧ SmoothLimit k p φ z := by
  have h : 1 < p := by linarith [Nat.cast_pos (α := ℝ) |>.mpr hk]
  obtain ⟨z,hz⟩ := global_of_estimates hk hkn.le h hφ hφ₀ hs hpos hstrict
    (estimates_1_1 hk hkn.le hp hφ hφ₀ hroot)
  exact ⟨z,hz,hz.limit h⟩

end RadiiFlow
