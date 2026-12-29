module

public import RadiiFlow.RegularitySetting

/-! # Parabolic Hölder control of the data for the spatial Schauder estimate -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Continuation
open ChristoffelMinkowski.SpatialSchauder

namespace RadiiFlow.Regularity

variable {n k : ℕ} {p t s r b τ d α A D L : ℝ} {φ : Ambient n → ℝ} {x y : Ambient n}
    {I J : Set ℝ} {B : ℝ → Body n}

def partBound (n : ℕ) (b A D L : ℝ) :=
  max 1 (max (L * partsConstant n b A D) (partsConstant n b A D))

theorem local_jet (hr : 0 < r) (hb : r ≤ b) (hα : α ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ A) (hD : 0 ≤ D)
    (ht : Pinched (B t) r b) (hs : Pinched (B s) r b)
    (ht' : secondHolder B t α D) (hs' : secondHolder B s α D)
    (he : ∀ z ∈ collar n, ‖Cone.support (B t) z - Cone.support (B s) z‖ ≤ A * |t-s|)
    (hη : ∀ {E : ℝ}, (∀ u : Sphere n, Parts B t s u.val u.val E) →
        |multiplier k φ B t - multiplier k φ B s| ≤ L * E)
    (hx : x ∈ neighborhood n) (hy : y ∈ neighborhood n)
    (hd : parabolicDist (x,t) (y,s) ∈ Ioc (0:ℝ) (1/32)) :
    ‖variableJet (multiplier k φ B) (cone B) (x,t) - variableJet (multiplier k φ B) (cone B) (y,s)‖ ≤
      partBound n b A D L * parabolicDist (x,t) (y,s) ^ (α/2) := by
  let d := parabolicDist (x,t) (y,s)
  let C := partsConstant n b A D
  let N := partBound n b A D L
  have hd' : d ∈ Ioc (0:ℝ) (1/32) := hd
  have hxy : dist x y ≤ d := by
    rw [dist_eq_norm]
    unfold d
    rw [parabolicDist_def]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have ht₀ : √|t-s| ≤ d := by
    unfold d
    rw [parabolicDist_def]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hts : |t-s| ≤ d^2 := by
    simpa only [Real.sq_sqrt (abs_nonneg _)] using pow_le_pow_left₀ (Real.sqrt_nonneg _) ht₀ 2
  have hv := parts hr hb hα ha hD ht hs ht' hs' he hx hy hd hxy hts
  have hμ : |multiplier k φ B t - multiplier k φ B s| ≤ L * (C * d ^ (α/2)) :=
    hη (fun u => parts hr hb hα ha hD ht hs ht' hs' he
      (sphere_sub n u.prop) (sphere_sub n u.prop) hd
      (by rw [dist_self]; exact hd.1.le) hts)
  have h₀ : 0 ≤ d ^ (α/2) := Real.rpow_nonneg hd.1.le _
  have hx' : ‖x - y‖ ≤ N * d ^ (α/2) := by
    rw [← dist_eq_norm]
    exact hxy.trans ((Real.self_le_rpow_of_le_one hd'.1.le (hd'.2.trans (by norm_num))
      (show α/2 ≤ 1 by linarith [hα.2])).trans (le_mul_of_one_le_left h₀ (le_max_left _ _)))
  have hμ' : ‖multiplier k φ B t - multiplier k φ B s‖ ≤ N * d ^ (α/2) := by
    rw [Real.norm_eq_abs]
    rw [← mul_assoc] at hμ
    exact hμ.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h₀)
  have hC : C * d ^ (α/2) ≤ N * d ^ (α/2) :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h₀
  rw [variable_eq,variable_eq,Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  exact max_le hx' (max_le hμ' (max_le (hv.value.trans hC)
    (max_le (hv.gradient.trans hC) (hv.hessian.trans hC))))

/-- The Hölder estimate on the complete spatial jet, including η, is uniform
for all intervals with a fixed amount of preceding time. -/
theorem jet_control (hk : 0 < k) (hkn : k ≤ n) (p : ℝ)
    (hφ : ∀ u : Sphere n, ContDiffAt ℝ ∞ φ u.val) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hr : 0 < r) (hb : r ≤ b) (hτ : 0 < τ) (K : Set (Jets (n+1))) (hc : IsCompact K) :
    ∃ γ ∈ Ioo (0:ℝ) 1, ∃ D ≥ 0, ∀ {I J B}, Family I k p φ r b B →
      Convex ℝ J → (∀ t ∈ J, Icc (t-τ) t ⊆ I) →
      (∀ z ∈ neighborhood n ×ˢ J, variableJet (multiplier k φ B) (cone B) z ∈ K) →
      JetControl K γ D (neighborhood n ×ˢ J) (cone B) (multiplier k φ B) := by
  obtain ⟨_,_,α,hα,_,_,_,D,hD,h⟩ := spatial_holder hk hkn p hφ hφ₀ hr hb hτ
  obtain ⟨A,hA,hv⟩ := time_lip hk hkn p hφ hφ₀ hr hb
  obtain ⟨L,_,hη⟩ := multiplier_lip hkn hr b φ
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (continuousOn_id' K)
  let N := partBound n b A D L
  let γ := α/2
  have hγ : γ ∈ Ioo (0:ℝ) 1 := ⟨half_pos hα.1,by unfold γ; linarith [hα.2]⟩
  let U := (|R| + |R|) / ((1/32:ℝ)^γ)
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨γ,hγ,max N U,hu.trans (le_max_right _ _),?_⟩
  intro I J B H hJ hi hh
  have hj : J ⊆ I := fun t ht => hi t ht (right_mem_Icc.mpr (sub_le_self _ hτ.le))
  have hs (t) (ht : t ∈ J) : secondHolder B t α D := by
    intro x hx y hy
    have hg := (h H hi).2 t ht y hy x hx
    rw [Cabre.iterated_dist] at hg
    exact hg
  refine ⟨hh,?_⟩
  rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs'⟩
  let d := parabolicDist (x,t) (y,s)
  have h₀ : 0 ≤ d := parabolicDist_nonneg _ _
  have hpow : 0 ≤ d ^ γ := Real.rpow_nonneg h₀ _
  rcases h₀.eq_or_lt with hz | hz
  · have eq := Parabolic.dist_zero (z := (x,t)) (y := (y,s)) hz.symm
    rw [eq,sub_self,norm_zero]
    exact mul_nonneg (hu.trans (le_max_right _ _)) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  rcases le_total d (1/32 : ℝ) with hsmall|hlarge
  · have hu' := (hJ.ordConnected.uIcc_subset ht hs').trans hj
    have hp := H.bounds _ (hj ht)
    have hq := H.bounds _ (hj hs')
    exact (local_jet hr hb hα hA hD hp hq (hs t ht) (hs s hs') (hv H hu')
      (hη hp hq) hx hy ⟨hz,hsmall⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  have he (z) (hz : z ∈ neighborhood n ×ˢ J) :
      ‖variableJet (multiplier k φ B) (cone B) z‖ ≤ |R| := (hR _ (hh z hz)).trans (le_abs_self _)
  calc
    _ ≤ |R| + |R| := (norm_sub_le _ _).trans (add_le_add (he _ ⟨hx,ht⟩) (he _ ⟨hy,hs'⟩))
    _ = U * (1/32:ℝ)^γ := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (by norm_num) hlarge hγ.1.le)
      (by positivity) (hu.trans (le_max_right _ _))

end RadiiFlow.Regularity
