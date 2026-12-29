module

public import RadiiFlow.GeneralSpeed

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace RadiiFlow.Estimates.General

open Spherical.Newton Homotopy Pinching Evolution Parabolic Spatial
variable {n : ℕ} {F : Mat n → ℝ} {q p t c : ℝ} {D : Set ℝ}
  {φ : Profile n} {z : ℝ → Spherical.Space n} {w : Spherical.Space n}
  {B : ℝ → Body n}


variable (u : Directions n) (e : Basis u) {L : Functional n}

theorem diagonal_entries (y : Spherical.Space n) (H : Body n) :
    Newton.diagonal (entries y u (basis H u)) = Newton.component H (extSupport y) u := by
  funext i
  have he : ⟪dir u (basis H u) i,dir u (basis H u) i⟫ = 1 :=
    (real_inner_self_eq_norm_sq _).trans (by
      change ‖basis H u i‖ ^ 2 = 1
      rw [OrthonormalBasis.norm_eq_one,one_pow])
  rw [Newton.diagonal,entries,form,Newton.component,hess_apply,he]
  simp only [real_inner_self_eq_norm_sq,OrthonormalBasis.norm_eq_one,one_pow,mul_one,dir]
  ring

theorem variation (hn : 0 < n) (hF : Admissible F c) (hL : Linearization F q c ((B t).radii u) L)
    (hb : ∀ s ∈ D, (B s).s = extSupport (z s)) (hs : ∀ s ∈ D, (B s).Strict)
    (ht : t ∈ interior D) (hz : HasDerivAt z w t) :
    HasDerivAt (fun s => density F q B s u)
      (density F q B t u * L (Newton.component (B t) (extSupport w) u)) t := by
  let e₀ := basis (B t) u
  have he : entries (z t) u e₀ = diag ((B t).radii u) := by
    funext a b
    rw [entries,← hb _ (interior_subset ht)]
    exact principal_basis u _ a b
  rw [← diagonal_entries]
  apply (hL.diff he (entries_time u e₀ hz)).congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s h
  have hm := matrix_principal u e₀ ⟨0,hn⟩ (B s) 0
  have hM : matrixPath (B s) u e₀ ⟨0,hn⟩ 0 = entries (z s) u e₀ := by
    funext a b
    simp only [matrixPath,point_zero,vector_zero,hb s h,entries]
  rw [hM,point_zero] at hm
  exact congrArg (fun x : ℝ => x ^ q) (hF.spectral _ _ hm (hs s h u)).symm

theorem spatial_speed (i : Fin n) {m A : ℝ} (hF : Admissible F c) (hφ : ∀ x, 0 < φ x)
    (hb : (B t).s = extSupport (z t)) (hs : (B t).Strict) (hp : Principal u e (B t))
    (hL : Linearization F q c ((B t).radii u) L)
    (ha : component (B t).s u e i = supp z t u*m)
    (hA : HasDerivAt (fun s => Real.log (φ (point u e i s))) A 0) :
    HasDerivAt (fun s => speed p (φ (point u e i s)) (supp z t (point u e i s))
        (density F q B t (point u e i s)))
      (speed p (φ u) (supp z t u) (density F q B t u) *
        (A+(2-p)*m+L (Newton.diagonal (tensorPath (B t) u e i)))) 0 := by
  have he (v : Directions n) : (B t).s v.val = supp z t v := by rw [hb]; exact extend_dir _ _
  have hh : HasDerivAt (fun s => supp z t (point u e i s))
      (supp z t (point u e i 0)*m) 0 := by
    rw [point_zero,← ha]
    simp_rw [← he]
    rw [← slope_zero u e i i (B t)]
    exact support_first u e i 0 (B t)
  have hd : HasDerivAt (fun s => density F q B t (point u e i s))
      (density F q B t u * L (Newton.diagonal (tensorPath (B t) u e i))) 0 := by
    apply (hL.diff (matrix_initial u e i (B t) hp)
      (hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => entry_deriv u e i a (B t) b)).congr_of_eventuallyEq
    filter_upwards with s
    rw [density,hF.spectral _ _ (matrix_principal u e i (B t) s) (hs _)]
  have h₀ : 0 < supp z t (point u e i 0) := ((B t).positive _).trans_eq (he _)
  have h₁ : 0 < density F q B t (point u e i 0) :=
    Real.rpow_pos_of_pos (hF.pos _ (hs _)) _
  apply (directional_rate (a:=fun s => φ (point u e i s)) (h:=fun s => supp z t (point u e i s))
    (s:=fun s => density F q B t (point u e i s)) h₀ h₁ hA (fun _ => hφ _) hh hd p).congr_deriv
  rw [point_zero,mul_div_cancel_left₀ _ (show 0 < density F q B t u from
    Real.rpow_pos_of_pos (hF.pos _ (hs _)) _).ne']

end RadiiFlow.Estimates.General

