module

public import RadiiFlow.ClosedSlab
public import RadiiFlow.Maximal
public import ChristoffelMinkowski.LabelFlowInitialBounds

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

def massCondition (p : ℝ) (φ : Ambient n → ℝ) (y : Spherical.Space n) :=
  Entropy.moment (dω n) (fun u => φ u.val) p (Spherical.Space.S n y) =
    Entropy.mass (dω n) (fun u => φ u.val)

def scaledInitial (p : ℝ) (φ s : Ambient n → ℝ) (u : Directions n) :=
  factor p (fun v => φ v.val) (fun v => s v.val) * s u.val

theorem normalized_initial {y : Spherical.Space n} (hp : p ≠ 0)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hs : Smooth s) (hpos : ∀ u : Directions n, 0 < s u.val)
    (he : ⇑(Spherical.Space.S n y) = scaledInitial p φ s) : massCondition p φ y := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  rw [massCondition,he]
  exact Entropy.normalized_moment hφ.cont hφ₀ hs.cont hpos hp

theorem Slab.restart (F : Slab k p φ T z) (hk : 0 < k) (hkn : k ≤ n)
    (hp : p ≠ 0) (hφ : Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hT : 0 < T) (hm : massCondition p φ (z 0)) :
    ∃ R : ℝ, T < R ∧ ∃ w, Slab k p φ R w ∧ EqOn w z (Icc 0 T) := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  let f := Spherical.Space.S n (z T)
  have he := F.eqn T ⟨hT.le,le_rfl⟩
  have hs : Smooth (extend f) := Spherical.Space.smooth (z T)
  have hpos (u : Sphere n) : 0 < extend f u.val := by rw [extend_dir]; exact (he.2 u).1
  have hstrict (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
      0 < form (extend f) u.val v.val v.val := by
    obtain ⟨r,hr,_⟩ := he.1 u
    obtain ⟨a,ha,ha'⟩ := isCompact_univ.exists_forall_le' (continuous_of_discreteTopology
      (f := r)).continuousOn (fun i _ => hr.1 i)
    apply ha.trans_le
    exact form_lower (u := u) hs (r := r) (by simp only [extend_dir]; exact hr)
      (fun i => ha' i (mem_univ _)) v ho
  have path : Entropy.SmoothPath (Icc 0 T) (supp z) := by
    refine ⟨z,F.cont,?_,fun _ _ => rfl⟩
    rw [interior_Icc]
    exact fun t ht => (F.diff hφ t ht).differentiableWithinAt
  have eq := Entropy.flow_of_normalized hk hkn hφ.cont hφ₀ path F.eqn
  have hm' : massCondition p φ (z T) := Entropy.moment_conserved eq hT.le Subset.rfl hm
  obtain ⟨R,hR,w,G,hw⟩ := normalized_start hk hkn p hφ hφ₀ hs hpos hstrict
  have h₀ : w 0 = z T := by
    apply Spherical.Space.injective n
    ext u
    have hu := hw u
    simp only [extend_dir] at hu
    change supp w 0 u = _
    have hm₀ := Entropy.mass_pos (dω n) hφ.cont hφ₀
    change Entropy.moment (dω n) (fun u => φ u.val) p f = _ at hm'
    rw [hu,factor,Entropy.scale,ite_eq_right hp,hm',div_self hm₀.ne',Real.one_rpow,one_mul]
  obtain ⟨y,hy,hy'⟩ := paste hT hR F G h₀
  exact ⟨_,lt_add_of_pos_right _ hR,y,hy,hy'⟩

/-- Continuation at every finite normalized time. The only a priori
estimates used here are the bounds on the support, the principal radii,
and the spatial derivatives on a fixed neighborhood of the sphere. -/
theorem normalized_global (hk : 0 < k) (hkn : k ≤ n) (hp : p ≠ 0)
    (hφ : Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hs : Smooth s) (hpos : ∀ u : Directions n, 0 < s u.val)
    (hstrict : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → 0 < form s u.val v.val v.val)
    (bounds : ∀ (T : ℝ), 0 < T → ∀ w, massCondition p φ (w 0) →
      (∀ b ∈ Ioo 0 T, Slab k p φ b w) →
      Nonempty ((Orbit.Model n hk).Bounds (w '' Ico 0 T))) :
    ∃ z, supp z 0 = scaledInitial p φ s ∧ (∀ b, 0 < b → Slab k p φ b z) ∧
      Orbit.Evolution hk p (fun u => φ u.val) z := by
  obtain ⟨T,hT,w,F,he⟩ := normalized_start hk hkn p hφ hφ₀ hs hpos hstrict
  have hinit : supp w 0 = scaledInitial p φ s := funext he
  have hm := normalized_initial (y := w 0) hp hφ hφ₀ hs hpos hinit
  have hstep (t) (ht : 0 < t) (v : ℝ → Spherical.Space n) (hv : v 0 = w 0)
      (h : ∀ b ∈ Ioo 0 t, Slab k p φ b v) :
      ∃ (R : ℝ), t < R ∧ ∃ y, EqOn y v (Ico 0 t) ∧ ∀ b ∈ Ioo 0 R, Slab k p φ b y := by
    obtain ⟨H⟩ := bounds t ht v (hv.symm ▸ hm) h
    obtain ⟨x,hx,hx'⟩ := Orbit.close_slab ht hφ h H
    have h₀ : x 0 = w 0 := (hx' (show (0:ℝ) ∈ Ico 0 t from ⟨le_rfl,ht⟩)).trans hv
    obtain ⟨R,hR,y,hy,e⟩ := hx.restart hk hkn hp hφ hφ₀ ht (h₀.symm ▸ hm)
    exact ⟨R,hR,y,(e.mono Ico_subset_Icc_self).trans hx',fun _ hb =>
      hy.restrict hb.2.le (fun _ _ => rfl)⟩
  obtain ⟨v,hv,h⟩ := arbitrary_time (Slab k p φ) (w 0)
    (fun f e => f.restrict le_rfl e)
    ⟨T,hT,w,rfl,fun _ hb => F.restrict hb.2.le (fun _ _ => rfl)⟩ hstep
  exact ⟨v,by rw [supp,hv]; exact hinit,h,global_evolution hk hkn hφ hφ₀ h (show massCondition p φ (v 0) from hv.symm ▸ hm)⟩

end RadiiFlow
