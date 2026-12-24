/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Iterated
public import TauCeti.Geometry.Manifold.Morse.Sphere.Boundary
public import TauCeti.Geometry.Manifold.Morse.Sphere.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Morse homology of powers of spheres and of tori

On the product $`(S^n)^{r+1} = \operatorname{IteratedProd}(\operatorname{sphere}(0, 1), r)` of
$`r + 1` copies of the unit sphere $`S^n`, the sum of the height functions of the factors
$`\operatorname{iteratedProdSum}(\operatorname{sphereHeight}(v), r)(x_0, \ldots, x_r) = \langle x_0, v\rangle + \cdots + \langle x_r, v\rangle`
is a Morse function. Its critical points are the tuples of poles, and the index of such a tuple is
$`n` times the number of north poles in it, so its Morse polynomial is $`(1 + t^n)^{r+1}`
({name}`TauCeti.criticalCount_iteratedProdSum_sphereHeight`). For $`n = 1` the product is the torus
$`T^{r+1} = S^1 \times \cdots \times S^1`, and the function is the standard Morse function on the
torus, with $`\binom{r+1}{k}` critical points of index $`k`.

The integral Morse boundary of the height function on a sphere vanishes for every adapted
pseudo-gradient and every choice of orientations
({name}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_sphereHeight`), and every such
pseudo-gradient is Morse–Smale, so the integral Morse boundary of the iterated product field
vanishes as well, for every choice of orientation data
({forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_iteratedProd_sphereHeight`). Hence
the integral Morse homology of $`(S^n)^{r+1}` in degree $`k`, with coefficients in any ring with the
strong rank condition, has rank the coefficient of $`t^k` in $`(1 + t^n)^{r+1}`
({forward}`TauCeti.IsAdaptedPseudoGradient.finrank_homology_signedMorseComplex_iteratedProd_sphereHeight`).
Over $`\mathbb{Z}` these are the ranks of the integral singular homology of $`(S^n)^{r+1}`, which is
free by the Künneth theorem; the comparison of Morse and singular homology is not made here. For the
torus $`T^{r+1}` the integral Morse homology in degree $`k` has rank $`\binom{r+1}{k}`
({forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_homology_signedMorseComplex_iteratedProd_sphereHeight_eq_choose)}`finrank_homology_signedMorseComplex_iteratedProd_sphereHeight_eq_choose`,
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_iteratedProd_sphereHeight`: its
  integral Morse boundary vanishes, for every adapted pseudo-gradient of the factor and every choice
  of orientation data.
* {forward}`TauCeti.IsAdaptedPseudoGradient.finrank_homology_signedMorseComplex_iteratedProd_sphereHeight`:
  its integral Morse homology in degree $`k` has rank the coefficient of $`t^k` in
  $`(1 + t^n)^{r+1}`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.finrank_homology_signedMorseComplex_iteratedProd_sphereHeight_eq_choose)}`finrank_homology_signedMorseComplex_iteratedProd_sphereHeight_eq_choose`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`: the integral Morse homology of the torus
  $`T^{r+1}` in degree $`k` has rank $`\binom{r+1}{k}`.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 4 (the integral Morse complex, and its computation for the torus).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product).
-/

public section

open Metric Module Polynomial
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Sphere

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
  {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X)
  (r : ℕ) (𝔬 : MorseOrientation (iteratedProdSum (sphereHeight v) r) (iteratedProdField X r))
  (hf : IsMorse 𝓘(ℝ, IteratedProdModel (EuclideanSpace ℝ (Fin n)) r)
    (iteratedProdSum (sphereHeight v) r))

/-- *The integral Morse boundary of a sum of height functions on a power of a sphere is zero.* For
every pseudo-gradient {name}`X` adapted to the height function on $`S^n`, and every choice of
orientation data for the iterated product field on $`(S^n)^{r+1}`, such as the torus
$`T^{r+1} = S^1 \times \cdots \times S^1`, the integral Morse complex of the sum of the height
functions, with coefficients in any ring, has zero differential. -/
@[simp]
theorem signedMorseBoundary_iteratedProd_sphereHeight (R : Type*) [Ring R] :
    (hX.iteratedProd r).signedMorseBoundary 𝔬 hf R = 0 := by
  obtain ⟨𝔬₀⟩ := hX.nonempty_morseOrientation
  exact hX.isMorseSmale_sphereHeight.signedMorseBoundary_iteratedProd_eq_zero
    (isMorse_sphereHeight v) (signedMorseBoundaryCoeff_sphereHeight 𝔬₀) r 𝔬 hf R

/-- *The integral Morse homology of a power of a sphere.* For every pseudo-gradient {name}`X`
adapted to the height function on $`S^n` and every choice of orientation data for the iterated
product field on $`(S^n)^{r+1}`, the integral Morse homology of the sum of the height functions in
degree {lean}`k`, with coefficients in any ring with the strong rank condition such as
$`\mathbb{Z}`, has rank the coefficient of $`t^k` in $`(1 + t^n)^{r+1}`, the rank of the integral
homology of $`(S^n)^{r+1}`. -/
theorem finrank_homology_signedMorseComplex_iteratedProd_sphereHeight {R : Type*} [Ring R]
    [StrongRankCondition R] (k : ℕ) :
    finrank R
        (((hX.isMorseSmale_sphereHeight.iteratedProd r).signedMorseComplex 𝔬 hf R).homology k) =
      ((1 + Polynomial.X ^ n) ^ (r + 1) : ℕ[X]).coeff k := by
  rw [IsMorseSmale.finrank_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero _
    (signedMorseBoundary_iteratedProd_sphereHeight hX r 𝔬 hf R),
    criticalCount_iteratedProdSum_sphereHeight, ENat.toNat_natCast]

end IsAdaptedPseudoGradient

end Sphere

namespace IsAdaptedPseudoGradient

/-- *The integral Morse homology of a torus.* For every pseudo-gradient {name}`X` adapted to the
height function on the circle $`S^1` and every choice of orientation data for the iterated product
field on the torus $`T^{r+1} = S^1 \times \cdots \times S^1`, the integral Morse homology of the sum
of the height functions in degree {lean}`k`, with coefficients in any ring with the strong rank
condition such as $`\mathbb{Z}`, has rank $`\binom{r+1}{k}`, the rank of the integral homology of
$`T^{r+1}`. -/
theorem finrank_homology_signedMorseComplex_iteratedProd_sphereHeight_eq_choose
    [Fact (finrank ℝ E = 1 + 1)] [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
    {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 1) x}
    (hX : IsAdaptedPseudoGradient (sphereHeight v) X) (r : ℕ)
    (𝔬 : MorseOrientation (iteratedProdSum (sphereHeight v) r) (iteratedProdField X r))
    (hf : IsMorse 𝓘(ℝ, IteratedProdModel (EuclideanSpace ℝ (Fin 1)) r)
      (iteratedProdSum (sphereHeight v) r))
    {R : Type*} [Ring R] [StrongRankCondition R] (k : ℕ) :
    finrank R
        (((hX.isMorseSmale_sphereHeight.iteratedProd r).signedMorseComplex 𝔬 hf R).homology k) =
      (r + 1).choose k := by
  rw [finrank_homology_signedMorseComplex_iteratedProd_sphereHeight hX r 𝔬 hf, pow_one,
    coeff_one_add_X_pow, Nat.cast_id]

end IsAdaptedPseudoGradient

end TauCeti
