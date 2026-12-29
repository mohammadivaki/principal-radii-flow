module

public import RadiiFlow.EstimatesTests

/-! # The evolution of ρ² − Ah² in the principal frame of Lemma 2.5 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace

namespace RadiiFlow.Estimates

variable {n k : ℕ} {p t T : ℝ} {φ : Profile n} {H S : ℝ → Profile n}
variable {g : ℝ × Sphere n → ℝ} {u : Sphere n}

def halfSquare (H : ℝ → Profile n) (g : ℝ × Sphere n → ℝ) (z : ℝ × Sphere n) :=
  H z.1 z.2 ^ 2 * (1 + g z ^ 2) / 2

def axis (i : Fin n) (a : ℝ) : Fin n → ℝ := Pi.single i a

/-- At a maximum of |∇ log h|, take a principal frame with i in the gradient
direction. Here r is the vector of the radii divided by h and w is the diagonal
of the Hessian of ρ²/2. -/
def RhoContact (j : ℕ) (p : ℝ) (φ : Profile n) (H S : ℝ → Profile n)
    (g : ℝ × Sphere n → ℝ) (t : ℝ) (u : Sphere n) : Prop :=
  let q := rateOn p φ H S (t,u)
  let R := halfSquare H g
  let h := H t u
  let m := g (t,u)
  ∃ (r w : Fin n → ℝ) (i : Fin n) (B : ℝ)
    (v : Fin n → Sphere n) (ho : ∀ l, ⟪u.val,(v l).val⟫ = 0),
    (∀ l, 0 < r l) ∧ S t u = sigma j (fun l => h * r l) ∧
    HasDerivAt (fun s => Real.log (φ (Homotopy.circle u (v i) (ho i) s))) B 0 ∧
    DirectionsAt (fun l => Homotopy.circle u (v l) (ho l)) u (H t)
      (axis i (h*m)) (fun l => h*(r l - 1)) ∧
    DirectionsAt (fun l => Homotopy.circle u (v l) (ho l)) u (fun z => R (t,z))
      (axis i (h^2*r i*m)) w ∧
    Dt R t u (q*linearRatio j r w + ((j:ℝ)+1)*h^2*q -
      2*eta φ (H t) (S t)*R (t,u) + h^2*q*m*(B+(2-p)*m) -
      h^2*q*linearRatio j r (fun l => (r l)^2))

theorem DirectionsAt.square {X : Type*} {c : Fin n → ℝ → X} {x : X} {f : X → ℝ}
    {v w : Fin n → ℝ} (hf : DirectionsAt c x f v w) :
    DirectionsAt c x (fun y => f y ^ 2) (fun l => 2*f x*v l)
      (fun l => 2*(f x*w l+(v l)^2)) := by
  intro l
  obtain ⟨he,d,hd,hd',hd''⟩ := hf l
  refine ⟨he,fun s => 2*f (c l s)*d s,by simp [he,hd],?_,?_⟩
  · filter_upwards [hd'] with s hs
    simpa using! hs.pow 2
  · apply ((hd'.self_of_nhds.const_mul 2).mul hd'').congr_deriv
    rw [he,hd]
    ring

/-- The diagonal of ∇²(ρ² − Ah²) at contact. -/
def testHessian (h m : ℝ) (r w : Fin n → ℝ) (i : Fin n) :=
  (2:ℝ) • w - (2*(1+m^2)*h^2) • (r - 1 + m^2 • (Pi.single i 1 : Fin n → ℝ))

theorem test_hessian {v : Fin n → Sphere n} {ho : ∀ l, ⟪u.val,(v l).val⟫ = 0}
    {r w : Fin n → ℝ} {i : Fin n}
    (hH : DirectionsAt (fun l => Homotopy.circle u (v l) (ho l)) u (H t)
      (axis i (H t u*g (t,u))) (fun l => H t u*(r l - 1)))
    (hR : DirectionsAt (fun l => Homotopy.circle u (v l) (ho l)) u
      (fun z => halfSquare H g (t,z)) (axis i (H t u ^ 2*r i*g (t,u))) w) (l : Fin n) :
    Homotopy.HasRadius u (v l) (ho l)
      (fun z => gradientTest (Function.uncurry H) g (1+g (t,u)^2) (t,z))
      (testHessian (H t u) (g (t,u)) r w i l) := by
  obtain ⟨_,d,_,hd,hd'⟩ := hR l
  obtain ⟨_,e,_,he,he'⟩ := hH.square l
  let A := 1+g (t,u)^2
  refine ⟨fun s => 2*d s - A*e s,?_,?_⟩
  · filter_upwards [hd,he] with s hs hs'
    apply ((hs.const_mul 2).sub (hs'.const_mul A)).congr_of_eventuallyEq
    filter_upwards with a
    simp only [gradientTest,halfSquare,Function.uncurry,Pi.sub_apply,A]
    ring
  · apply ((hd'.const_mul 2).sub (he'.const_mul A)).congr_deriv
    by_cases h : l = i <;>
      simp [testHessian,axis,gradientTest,A,h] <;> ring

theorem normalized_euler {r : Fin n → ℝ} (hk : k+1 ≤ n) (hr : ∀ l, 0 < r l) :
    linearRatio (k+1) r r = ((k+1:ℕ):ℝ) := by
  have he := radial_derivative k r 1
  rw [one_smul,one_mul,sigma,← mul_div_assoc] at he
  have hC : 0 < (n.choose (k+1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [linearRatio,div_left_inj₀ hC.ne' |>.mp he,mul_div_cancel_right₀ _ (pk_pos hk hr).ne',
    Nat.cast_add,Nat.cast_one]

theorem test_contraction {r : Fin n → ℝ} (hk : k+1 ≤ n) (hr : ∀ l, 0 < r l)
    (h m : ℝ) (w : Fin n → ℝ) (i : Fin n) :
    linearRatio (k+1) r (testHessian h m r w i) =
      2*linearRatio (k+1) r w - 2*(1+m^2)*h^2*
      (((k+1:ℕ):ℝ) - linearRatio (k+1) r 1 + m^2*linearRatio (k+1) r (Pi.single i 1)) := by
  rw [← normalized_euler hk hr]
  simp only [linearRatio,testHessian,map_sub,map_add,map_smul,smul_eq_mul,sub_div,add_div,
    mul_div_assoc]

theorem contact_direction {v : Fin n → Sphere n} {ho : ∀ l, ⟪u.val,(v l).val⟫ = 0}
    {r w : Fin n → ℝ} {i : Fin n}
    (hh : 0 < H t u) (hm : MaxAt g t u) (hv : ∀ y, 0 ≤ g (t,y)) (hg : 0 < g (t,u))
    (hH : DirectionsAt (fun l => Homotopy.circle u (v l) (ho l)) u (H t)
      (axis i (H t u*g (t,u))) (fun l => H t u*(r l - 1)))
    (hR : DirectionsAt (fun l => Homotopy.circle u (v l) (ho l)) u
      (fun z => halfSquare H g (t,z)) (axis i (H t u ^ 2*r i*g (t,u))) w) :
    r i = 1+g (t,u)^2 := by
  let A := 1+g (t,u)^2
  have he (y) : A*H t u^2 - 2*halfSquare H g (t,u) ≤ A*H t y^2 - 2*halfSquare H g (t,y) := by
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv y) (hm y) 2) (sq_nonneg (H t y))
    unfold A halfSquare
    linarith only [hu]
  have hi := (hH.square.contact hR he i).1
  simp only [axis,Pi.single_eq_same,A] at hi
  apply mul_right_cancel₀ (show H t u ^ 2*g (t,u) ≠ 0 by positivity)
  linarith only [hi]

/-- At the maximum in Lemma 2.5 we have aᵢᵢ = 1 + |∇ log h|².
Differentiate the test in time and apply Euler's identity to its Hessian. -/
theorem RhoContact.gradient (hk : k+1 ≤ n) (ht : t ∈ Ioc 0 T)
    (F : NormalizedOn (k+1) p φ (Icc 0 T) H S)
    (hm : MaxAt g t u) (hv : ∀ y, 0 ≤ g (t,y)) (hg : 0 < g (t,u))
    (hc : RhoContact (k+1) p φ H S g t u) :
    GradientContact (k+1) p φ H S g t u := by
  obtain ⟨r,w,i,B,v,ho,hr,hσ,hB,hH,hR,hd⟩ := hc
  obtain ⟨hh,hdH⟩ := (F t ⟨ht.1.le,ht.2⟩).2 u
  have hi := contact_direction hh hm hv hg hH hR
  have hdH' := hdH.mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (Ico_mem_nhdsLT ht.1) fun _ hx => ⟨hx.1,hx.2.le.trans ht.2⟩)
  let A := 1+g (t,u)^2
  let z := testHessian (H t u) (g (t,u)) r w i
  refine ⟨r,z,i,_,B,hr,hi,hσ,⟨v i,ho i,hB⟩,
    fun l => ⟨v l,ho l,test_hessian hH hR l⟩,?_,rfl⟩
  have he : (fun s => gradientTest (Function.uncurry H) g A (s,u)) =
      fun s => 2 * halfSquare H g (s,u) - A * H s u ^ 2 := by
    funext s
    simp only [gradientTest,Function.uncurry,halfSquare]
    ring
  unfold Dt
  rw [he]
  unfold Dt at hd
  apply ((hd.const_mul 2).sub ((hdH'.pow 2).const_mul A)).congr_deriv
  unfold z
  rw [test_contraction hk hr,speed_eq _ _ _ hh]
  simp only [A,gradientReaction,halfSquare,rateOn]
  ring

end RadiiFlow.Estimates
