module

public import RadiiFlow.LossLocalData
public import ChristoffelMinkowski.InitialHypersurface
public import ChristoffelMinkowski.SmoothLabels

/-! # The initial hypersurfaces in Example 4.1

The inverse Gauss map of the support h + δ gives a smooth embedding with
positive definite second fundamental form. Its image is the boundary of
the strictly convex body determined by h + δ. -/

@[expose] public section
noncomputable section
namespace RadiiFlow.LossLocal
open Set Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy
open RadiiFlow.Loss

variable {n : ℕ} {δ : ℝ}

theorem initial_surface (m : Fin n) (a : Directions n) (hδ : 0 < δ) :
    ∃ (X : C(Directions n, Ambient n)) (K : Set (Ambient n)),
      InitialHypersurface X ∧ Embedding.support X = rotational a (perturbed δ) ∧
      IsCompact K ∧ StrictConvex ℝ K ∧ 0 ∈ interior K ∧ Set.range X = frontier K ∧
      Support.IsSupport K (rotational a (perturbed δ)) := by
  let s := fun z => support a z + δ
  have hs : Newton.Smooth s := fun x => (support_smooth a x).add contDiffAt_const
  have he : (fun x : Directions n => s x.val) = rotational a (perturbed δ) := by
    funext x
    simp only [s,support_value,rotational,perturbed]
  have hp (x : Directions n) : 0 < s x.val := by
    rw [show s x.val = _ from congrFun he x]
    exact ((strict_perturbation hδ).2.2 _ (latitude_bound a x)).1
  have hd := perturbed_density m a 1 hδ
  rw [← he] at hd
  choose r hr _ using hd
  let B : WeakLimit.Support (Ambient n) n :=
    { s := s, smooth := hs, positive := hp
      radii := fun u => r u ∘ Tuple.sort (r u)
      ordered := fun u => Tuple.monotone_sort _
      principal := fun u => ((hr u).reorder (Tuple.sort _)).2 }
  have hb : B.Strict := fun u _ => (hr u).1 _
  have hx : StrictInitial B.embedding := by
    refine ⟨B.embedding_injective hb,gauss_immersed hb,fun u => ⟨u,B.embedding_contact hb u⟩,?_⟩
    rw [funext (B.embedding_support hb)]
    exact fun u => ⟨_,hr u⟩
  have hc := Newton.Smooth.cont hs
  rw [← he]
  refine ⟨B.embedding,Approximation.body (fun u => s u.val),hx.initialHypersurface,
    funext (B.embedding_support hb),Approximation.compact_body hc,B.body_strictConvex hb,
    ?_,B.embedding_frontier hb,B.body_support hb⟩
  apply (Approximation.mem_interior_iff hc).mpr
  intro u
  simpa only [Homotopy.gap,inner_zero_left,sub_zero] using hp u

end RadiiFlow.LossLocal
