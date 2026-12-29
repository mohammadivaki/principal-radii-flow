module

public import RadiiFlow.MaximalMotion

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RadiiFlow
open Motion Orbit
variable {n k : ℕ} {p T : ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
  {D J : Set ℝ} {X Y : ℝ → Surface n} {ν μ : ℝ → Sphere n → Sphere n}
  {g : Profile n} {hk : 0 < k} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

open LabelFlow Continuation

/-- Dilation of the embeddings by (1.2). -/
def normalizedSurface (p : ℝ) (g : Profile n) (Z : Surface n) : Surface n :=
  factor p g (Embedding.support Z) • Z

theorem normalized_support (hg : Continuous g) (hp : ∀ u, 0 < g u)
    (hz : ∀ u, 0 < Embedding.support Z u) (p : ℝ) (u : Sphere n) :
    Embedding.support (normalizedSurface p g Z) u =
      factor p g (Embedding.support Z) * Embedding.support Z u := by
  let _ : Nonempty (Sphere n) := ⟨u⟩
  let a := factor p g (Embedding.support Z)
  have ha : 0 < a := Entropy.scale_pos _ hg hp (Embedding.support Z).continuous hz p
  apply (Embedding.support_max (normalizedSurface p g Z) u).unique
  obtain ⟨⟨y,hy⟩,hm⟩ := Embedding.support_max Z u
  refine ⟨⟨y,?_⟩,?_⟩
  · change ⟪a • Z y,u.val⟫ = a * _
    rw [real_inner_smul_left]
    exact congrArg (a * ·) hy
  · rintro _ ⟨x,rfl⟩
    change ⟪a • Z x,u.val⟫ ≤ a * _
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hm (mem_range_self _)) ha.le

theorem realized {h : C(Sphere n,ℝ)} {c : ℝ} (hs : Newton.Smooth (extend h))
    (hf : Soliton k p g h c) :
    ∃ Z : Surface n, InitialHypersurface Z ∧ Embedding.Outward Z id ∧
      Embedding.support Z = h ∧ ∀ u : Sphere n, Z u = inverseGauss h u.val := by
  obtain ⟨hh,_,S,hσ,_⟩ := hf
  choose r hr _ using hσ
  let B : WeakLimit.Support (Ambient n) n :=
    { s := extend h
      smooth := hs
      positive := fun u => by rw [extend_dir]; exact hh u
      radii := fun u => r u ∘ Tuple.sort (r u)
      ordered := fun u => Tuple.monotone_sort _
      principal := fun u => by
        simp only [extend_dir]
        exact ((hr u).reorder (Tuple.sort _)).2 }
  have hB : B.Strict := fun u _ => (hr u).1 _
  have he : Embedding.support B.embedding = h := by
    ext u
    rw [B.embedding_support hB]
    exact extend_dir h u
  have hi : Labels (id : Ambient n → Ambient n) id := by
    refine ⟨fun _ => rfl,Function.bijective_id,fun _ => contDiffAt_id,fun y => ?_⟩
    rw [fderiv_id]
    exact Function.injective_id.injOn
  have hm : Immersed B.embedding := hi.immersion (z := 0) hB (fun _ => (zero_add _).symm)
  have ho := B.embedding_outward hB
  refine ⟨B.embedding,StrictInitial.initialHypersurface
    ⟨B.embedding_injective hB,hm,fun y => ⟨_,ho.supporting y⟩,?_⟩,ho,he,fun _ => rfl⟩
  intro u
  rw [he]
  exact ⟨r u,hr u⟩

/-- The order on the original lifetime covers finite and infinite maximal time. -/
def SmoothAtEnd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Set ℝ) (f : ℝ → Ambient n → V) (b : Ambient n → V) : Prop :=
  ∀ m : ℕ, TendstoUniformlyOn (fun t : D => iteratedFDeriv ℝ m (f t.val))
    (iteratedFDeriv ℝ m b) atTop (Metric.sphere (0 : Ambient n) 1)

theorem to_end {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f b : ℝ → Ambient n → V} {h : Ambient n → V} {r : ℝ → ℝ}
    (hm : StrictMonoOn r D) (hr : r '' D = Ici 0)
    (he : ∀ t ∈ D, f t = b (r t)) (hf : SmoothConvergence b h) :
    SmoothAtEnd D f h := by
  have ht : Tendsto (fun t : D => r t.val) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    have hh : max 0 x ∈ r '' D := by rw [hr]; exact le_max_left _ _
    obtain ⟨t,ht,he'⟩ := hh
    filter_upwards [eventually_ge_atTop (⟨t,ht⟩ : D)] with s hs
    exact (le_max_right _ x).trans (he' ▸ hm.monotoneOn ht s.prop hs : max 0 x ≤ r s.val)
  intro m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually ((Metric.tendstoUniformlyOn_iff.mp (hf m)) ε hε)] with t h'
  rw [he t t.prop]
  exact h'

def RescaledLimit (p : ℝ) (g : Profile n) (D : Set ℝ) (X : ℝ → Surface n)
    (h : C(Sphere n,ℝ)) : Prop :=
  let H := fun t => Embedding.support (normalizedSurface p g (X t))
  SmoothAtEnd D (fun t => extend (H t)) (extend h) ∧
    SmoothAtEnd D (fun t => inverseGauss (H t)) (inverseGauss h)

theorem NormalizedSolution.to_surface (F : NormalizedSolution hk p φ s z) (hp : 2 ≤ p)
    (hφ : Newton.Smooth φ) (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (hZ : InitialHypersurface Z) (hi : restrictSphere s = Embedding.support Z)
    {h : C(Sphere n, ℝ)}
    (hc : SmoothConvergence (fun t => extend (Spherical.Space.S n (z t))) (extend h) ∧
      SmoothConvergence (fun t => inverseGauss (Spherical.Space.S n (z t))) (inverseGauss h)) :
    ∃ D X ν, MaximalMotion k p (restrictSphere φ) Z D X ν ∧
      RescaledLimit p (restrictSphere φ) D X h := by
  obtain ⟨D,X,ν,hX,r,hm,hr,he⟩ := F.motion hp hφ hs hpos hZ hi
  have h' t (ht : t ∈ D) :
      Embedding.support (normalizedSurface p (restrictSphere φ) (X t)) =
      Spherical.Space.S n (z (r t)) := by
    ext u
    rw [normalized_support F.evolution.contφ F.evolution.posφ (hX.flow.positive _ ht)]
    exact congrFun (he t ht) u
  exact ⟨D,X,ν,hX,to_end hm hr (fun t ht => congrArg Spherical.extend (h' t ht)) hc.1,
    to_end hm hr (fun t ht => congrArg Orbit.inverseGauss (h' t ht)) hc.2⟩

end RadiiFlow
