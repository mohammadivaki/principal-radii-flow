# Formalization of `doi:10.1007/s00526-018-1462-3`

> **Version formalized** · The [published journal article](https://doi.org/10.1007/s00526-018-1462-3) (2019), pp. 1–18. Equation numbers and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *Deforming a hypersurface by principal radii of curvature and support function* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Deforming a hypersurface by principal radii of curvature and support function*
- **Author** · Mohammad N. Ivaki
- **Source** · [arXiv:1803.08470](https://arxiv.org/abs/1803.08470) · *Calculus of Variations and Partial Differential Equations* **58** (2019), Article 1 · [DOI 10.1007/s00526-018-1462-3](https://doi.org/10.1007/s00526-018-1462-3)
- **Copyright of the journal article** · © Springer-Verlag GmbH Germany, part of Springer Nature 2018.
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The formalization uses the spherical geometry and parabolic estimates in [Christoffel–Minkowski flows](https://github.com/mohammadivaki/christoffel-minkowski-flows/tree/e518bbe000a462e6dac9d06202b9f852d061632e). The linearization, estimates and normalization here are for (1.3) and (1.4).
- **Formalization license** · The project has no repository-wide license. The [PaperLib and TauCeti sources](https://github.com/mohammadivaki/christoffel-minkowski-flows/blob/e518bbe000a462e6dac9d06202b9f852d061632e/Vendor/README.md) retain their own copyright and license notices.

## Architecture

- [**Theorem 1.1**](RadiiFlow/MainTheorems.lean) · For $1\le k<n$ and $p\ge k+1$, assume (2.3). The solution of (1.1) exists for all time and is unique. The rescaled hypersurfaces converge smoothly to a strictly convex solution of (1.5).
- [**Theorem 1.2**](RadiiFlow/GaussTheorem.lean) · For $k=n$ and $p\ge n+1$, the same conclusion holds for every smooth positive $\varphi$.
- [**Theorem 1.3**](RadiiFlow/MainTheorems.lean) · For $p>2$ and $\varphi=1$, the rescaled hypersurfaces converge smoothly to the unit sphere.
- [**Example 4.1**](RadiiFlow/Example.lean) · For $k<n$ and $p+k-1>0$, a rotationally symmetric weight and a strictly convex initial hypersurface give a solution whose curvature becomes unbounded in finite time.

The initial hypersurface is a smooth embedding of the sphere with positive second fundamental form. Positivity of its support function expresses that the origin lies in the interior. [The equation](RadiiFlow/MotionSurface.lean) uses fixed material labels. [Smooth convergence](RadiiFlow/SurfaceLimit.lean) means uniform convergence of the support functions and inverse Gauss maps with all their derivatives after the dilation in (1.2).

## Source Correspondence

The declarations below belong to the namespace `RadiiFlow`. [RadiiFlow.lean](RadiiFlow.lean) imports the project.

<details>
<summary>Statements and proofs</summary>

- **§1.** [The flow and its support function](RadiiFlow/Basic.lean), [short-time existence and uniqueness](RadiiFlow/ShortTime.lean), [the normal parametrization](RadiiFlow/Motion.lean), [the change of time](RadiiFlow/NormalizedPath.lean) and [equations (1.5) and (1.6)](RadiiFlow/Solitons.lean). The elementary symmetric functions satisfy $\sigma_k(1,\ldots,1)=1$.
- **§1, pp. 4–5.** [Preservation of (ii) and (iii)](RadiiFlow/Rotational.lean) for rotationally symmetric data. In the [integral identity](RadiiFlow/RotationalIntegral.lean), the coefficient is $k/n$ for $\sigma_k$ and $\binom{n-1}{k-1}$ for the ordinary elementary symmetric polynomial.
- **Lemmas 2.1 and 2.2.** [First variation and monotonicity](RadiiFlow/EntropySphere.lean) and [bounds on $\eta$](RadiiFlow/EntropyEta.lean). The proof includes $p=0$ in Lemma 2.1 and uses the mixed-volume comparison in footnote 4 for Lemma 2.2.
- **Lemma 2.3.** [Evolution of the radii matrix and its inverse](RadiiFlow/EvolutionTensor.lean), [the scalar equations](RadiiFlow/Parabolic.lean) and [the squared distance](RadiiFlow/EstimatesDistance.lean).
- **Lemmas 2.4–2.6.** [Bounds on the speed divided by the support](RadiiFlow/UniformRate.lean), [the gradient estimate and bounds on the support and density](RadiiFlow/EstimatesClassical.lean).
- **Lemma 2.7.** The [first proof](RadiiFlow/FirstProof.lean) applies the maximum principle to the largest eigenvalue of $r^{ij}/h$. The [second proof](RadiiFlow/EstimatesComplete.lean) uses a lower support for $h\lambda_1$. Both use [inverse concavity](RadiiFlow/EstimatesInverse.lean) and [completion of the square](RadiiFlow/EstimatesSquare.lean). Lean proves [(2.4)](RadiiFlow/LowerSupport.lean) for smooth lower supports. Theorem 1.1 uses the second proof with a constant lower support.
- **Remark 2.8.** [Mixed-volume comparison](RadiiFlow/EntropyComparison.lean), [curvature bounds](RadiiFlow/EstimatesStandaloneFlow.lean), [the alternative proof of Lemma 2.2](RadiiFlow/RemarkCritical.lean) and [the direct argument for $k=1$](RadiiFlow/Remark.lean).
- **Lemmas 2.9 and 2.10.** [Lower and upper bounds on the density](RadiiFlow/EstimatesStandaloneFlow.lean). The second estimate starts from bounds on $\rho^2$.
- **Remark 2.11.** [The speed estimate](RadiiFlow/GeneralFlow.lean) for a positive elliptic homogeneous function satisfying the quadratic inequality, and [the sufficient conditions](RadiiFlow/GeneralCriteria.lean) from inverse concavity or pinching.
- **§3.** [Theorem 1.1](RadiiFlow/UniformBounds.lean) uses (2.3). For [Theorem 1.2](RadiiFlow/GaussUniform.lean), the weighted curvature estimate uses the largest principal curvature in place of the norm of the second fundamental form in [21, Lemma 8]. [Theorem 1.3](RadiiFlow/EstimatesGeneral.lean) uses [reflection](RadiiFlow/Reflection.lean) and the two nonhomogeneous test functions.
- **§3, regularity and convergence.** [Interior Hölder estimates](RadiiFlow/RegularityInterior.lean), [Schauder estimates of all orders](RadiiFlow/RegularitySchauder.lean), [continuation](RadiiFlow/Restart.lean), [uniqueness of the normalized soliton](RadiiFlow/EntropyCritical.lean) and [smooth convergence](RadiiFlow/Convergence.lean). The [inverse change of time](RadiiFlow/Stretch.lean) gives (1.1) on its [maximal interval](RadiiFlow/MaximalMotion.lean).
- **§4.** [The initial profile](RadiiFlow/LossProfile.lean), [the sign at the equator](RadiiFlow/LossSign.lean), [dependence on the perturbation](RadiiFlow/LossLocalImplicit.lean) and [loss of smoothness](RadiiFlow/Example.lean). The [equatorial calculation](RadiiFlow/LossMixed.lean) gives a negative time derivative of the meridional radius. A [centered difference](RadiiFlow/LossLocalGap.lean) detects the loss of convexity for nearby strictly convex data.

</details>

## Formalization Notes

1. **Abstract and p. 9.** For the weight in Example 4.1, the tensor in (2.3) has a negative eigenvalue at the equator. Its meridional eigenvalue there is $-1/2$. The [transverse eigenvalue](RadiiFlow/LossTransverse.lean) is $3/2+\sin^2\theta>0$ everywhere. Thus “negative definite at some point” should read “has a negative eigenvalue at some point.”
2. **Lemma 2.7, pp. 10–11.** In the first proof the mixed term has coefficient $2(2-p)/(k+1)^2$. Hence the two terms in the square should be subtracted. Inside the braces on p. 10, the coefficient of $-\varphi_s^2/\varphi$ should be $(p+k-2)/(p+k-1)$, as on p. 11. The resulting term is nonnegative for $p\ge2$, and the proof continues with (2.3).
3. **Lemma 2.7, p. 11.** If $\lambda_i\ge L^{-1}$ for every $i$, the normalization of $\sigma_k$ gives $(k/n)L^{1-k}\max_i\lambda_i\le\sigma_k$. The factor $k/n$ changes only the constant.
4. **Remark 2.8(3), p. 13.** If $a\le h\le b$, then $a^{k+1}\le\eta\int_{\mathbb{S}^n}\varphi^{-1}\thinspace dx/\omega_n\le b^{k+1}$. The bounds in the paper hold after [rescaling the weight](RadiiFlow/EntropyWeight.lean) so that $\int_{\mathbb{S}^n}\varphi^{-1}\thinspace dx=\omega_n$. This changes only the time scale.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the project root.

1. `lake exe cache get`
2. `lake build RadiiFlow`
3. `lake env lean Verify.lean`
4. `lake env lean --run Replay.lean`

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and its dependencies. [Verify.lean](Verify.lean) checks every project module for incomplete proofs and unexpected axioms. It also checks that the proof terms of Theorems 1.1–1.3 and Example 4.1 use the indicated intermediate results. [Replay.lean](Replay.lean) rechecks the project declarations in Lean’s kernel over the external imports.

The audit checked 2,129 theorems across 209 modules. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay passed for 2,694 distinct declarations over the imported libraries.

<details>
<summary>Inspect the main results in Lean</summary>

`import RadiiFlow`<br>
`open RadiiFlow`<br>
`#check theorem_1_1`<br>
`#check theorem_1_2`<br>
`#check theorem_1_3`<br>
`#check example_4_1`<br>
`#check Estimates.classical_uniform_curvatures_first`<br>
`#check Estimates.classical_uniform_curvatures`<br>
`#check Regularity.all_orders`<br>
`#check Slab.restart`<br>
`#check Orbit.Evolution.smooth_convergence`<br>
`#print axioms theorem_1_1`<br>
`#print axioms theorem_1_2`<br>
`#print axioms theorem_1_3`<br>
`#print axioms example_4_1`

</details>
