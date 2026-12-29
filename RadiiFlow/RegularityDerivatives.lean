module

public import RadiiFlow.RegularitySymbols
public import PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-! # Differentiating the Hessian along the flow -/

@[expose] public section
noncomputable section

open Set Metric Matrix Function TauCeti.PDE Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.PDE.EvansKrylov

namespace RadiiFlow.Regularity

variable {d k : ℕ} {u : V d → ℝ → ℝ} {x : V d} {t : ℝ} {z : V d × ℝ}

def hess (u : V d → ℝ → ℝ) (x : V d) (t : ℝ) : M d :=
  hessianMatrix (fun y => u y t) x

theorem decompose (A : M d) :
    A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℝ) := by
  simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  exact Matrix.matrix_eq_sum_single A

theorem smooth_hess (hu : ContDiffAt ℝ ∞ (uncurry u) z) :
    ContDiffAt ℝ ∞ (uncurry (hess u)) z := by
  let f (z : V d × ℝ) := ∑ i : Fin d, ∑ j : Fin d,
    parDeriv [Sum.inl i,Sum.inl j] (uncurry u) z • Matrix.single i j (1 : ℝ)
  have hc : ContDiffAt ℝ ∞ f z := ContDiffAt.sum fun _ _ =>
    ContDiffAt.sum fun _ _ => (parDeriv_contDiffAt hu).smul contDiffAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [(hu.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)] with w hw
  change hessianMatrix (fun y => u y w.2) w.1 = _
  simpa only [f,parDeriv_inl_inl_uncurry_of_c2 hw] using
    decompose (hessianMatrix (fun y => u y w.2) w.1)

theorem smooth_slice (hu : ContDiffAt ℝ ∞ (uncurry u) (x,t)) :
    ContDiffAt ℝ ∞ (fun y => u y t) x :=
  hu.comp (f := fun y => (y,t)) x (contDiffAt_id.prodMk contDiffAt_const)

theorem smooth_line (hu : ContDiffAt ℝ ∞ (uncurry u) (x,t)) :
    ContDiffAt ℝ ∞ (u x) t :=
  hu.comp (f := fun s => (x,s)) t (contDiffAt_const.prodMk contDiffAt_id)

/-- The time derivative of each Hessian entry is the corresponding entry
of the Hessian of the time derivative. -/
theorem diff_hess_entry (hu : ∀ᶠ z in 𝓝 (x,t), ContDiffAt ℝ ∞ (uncurry u) z) (i j : Fin d) :
    HasDerivAt (fun s => hess u x s i j) (hessianMatrix (fun y => deriv (u y) t) x i j) t := by
  have hc := hu.self_of_nhds
  let W := parDeriv [Sum.inl i, Sum.inl j] (uncurry u)
  have hw : ContDiffAt ℝ ∞ W (x,t) := parDeriv_contDiffAt hc
  have ht : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have hd : HasDerivAt (fun s => W (x,s))
      (parDeriv [Sum.inr (),Sum.inl i,Sum.inl j] (uncurry u) (x,t)) t := by
    rw [parDeriv_inr_cons]
    exact (hw.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ht
  have hp : [Sum.inr (), Sum.inl i, Sum.inl j].Perm [Sum.inl i,Sum.inl j,Sum.inr ()] :=
    (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  rw [parDeriv_perm hp hc] at hd
  let q := curry (parDeriv [Sum.inr ()] (uncurry u))
  have hq : ContDiffAt ℝ ∞ (uncurry q) (x,t) := parDeriv_contDiffAt hc
  have hq' : (fun y => q y t) =ᶠ[𝓝 x] fun y => deriv (u y) t := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hu] with y hy
    exact parDeriv_inr_uncurry hy
  have he : hessianMatrix (fun y => q y t) x = hessianMatrix (fun y => deriv (u y) t) x := by
    ext a b
    rw [hessianMatrix_apply,hessianMatrix_apply,hq'.fderiv.fderiv_eq]
  rw [← he, ← parDeriv_inl_inl_uncurry_of_c2 (hq.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))]
  have hnil : parDeriv [] (uncurry q) = parDeriv [Sum.inr ()] (uncurry u) := by
    funext w
    rw [parDeriv_def]
    rfl
  have hj : parDeriv [Sum.inl j] (uncurry q) = parDeriv [Sum.inl j,Sum.inr ()] (uncurry u) := by
    funext w
    rw [parDeriv_inl_cons,parDeriv_inl_cons,hnil]
  rw [parDeriv_inl_cons,hj,← parDeriv_inl_cons]
  apply hd.congr_of_eventuallyEq
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hu] with s hs
  exact (parDeriv_inl_inl_uncurry_of_c2 (hs.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) i j).symm

theorem diff_hess (hu : ∀ᶠ z in 𝓝 (x,t), ContDiffAt ℝ ∞ (uncurry u) z) :
    HasDerivAt (hess u x) (hessianMatrix (fun y => deriv (u y) t) x) t := by
  rw [decompose (hessianMatrix (fun y => deriv (u y) t) x)]
  have hs : HasDerivAt (fun s => ∑ i, ∑ j, hess u x s i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, hessianMatrix (fun y => deriv (u y) t) x i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (diff_hess_entry hu i j).smul_const (Matrix.single i j 1)
  exact hs.congr_of_eventuallyEq (Eventually.of_forall fun s => decompose (hess u x s))

theorem diff_hess_of_eq {F : V d → ℝ → ℝ} {η : ℝ → ℝ}
    (hu : ∀ᶠ z in 𝓝 (x,t), ContDiffAt ℝ ∞ (uncurry u) z)
    (hF : ContDiffAt ℝ ∞ (uncurry F) (x,t))
    (he : ∀ᶠ y in 𝓝 x, deriv (u y) t = F y t - η t * u y t) :
    HasDerivAt (hess u x) (hess F x t - η t • hess u x t) t := by
  have hc := hu.self_of_nhds
  have he' : (fun y => deriv (u y) t) =ᶠ[𝓝 x] (fun y => F y t) + (-η t) • (fun y => u y t) := by
    filter_upwards [he] with y hy
    simp [hy,sub_eq_add_neg]
  have h := diff_hess hu
  have hh : hessianMatrix (fun y => deriv (u y) t) x =
      hessianMatrix ((fun y => F y t) + (-η t) • (fun y => u y t)) x := by
    ext a b
    rw [hessianMatrix_apply,hessianMatrix_apply,he'.fderiv.fderiv_eq]
  have hm : ContDiffAt ℝ 2 ((-η t) • (fun y => u y t)) x :=
    (contDiffAt_const.smul (smooth_slice hc)).of_le (by simp)
  rwa [hh,hessianMatrix_add ((smooth_slice hF).of_le (by simp)) hm,
    hessianMatrix_smul,neg_smul,← sub_eq_add_neg] at h

end RadiiFlow.Regularity
