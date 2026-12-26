/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import TauCeti.Topology.JacobsonSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Images of closed points of a Jacobson ring

For a ring homomorphism $`f \colon R \to S` from $`R` to $`S`, Mathlib's
{name}`PrimeSpectrum.vanishingIdeal_range_comap` computes the vanishing ideal of the image of
$`\operatorname{Spec} S \to \operatorname{Spec} R` as $`\sqrt{\ker f}`. When $`S` is a Jacobson
ring, the closed points of $`\operatorname{Spec} S` already suffice: their images have the same
closure, and hence the same vanishing ideal, as the whole image. This is the case
$`X = \operatorname{Spec} S` of the topological fact {name}`Continuous.closure_image_closedPoints`
for a Jacobson space $`X`.

The main application is to generic fibres. Let $`B` be a reduced algebra over a ring $`R`, let
$`\varpi \in R` act on $`B` as a non-zero-divisor, and suppose $`B[1/\varpi]` is a Jacobson ring, as
happens for complete Noetherian local algebras over a complete discrete valuation ring with
uniformizer $`\varpi`. Then an element of $`R` vanishing at the image of every closed point of
$`\operatorname{Spec} B[1/\varpi]` maps to zero in $`B`:
{forward}`PrimeSpectrum.vanishingIdeal_range_comap_comp_toPrimeSpectrum_eq_ker`. This is how Zariski
density statements in local deformation rings are reduced to points with values in finite extensions
of the coefficient field.

## Main results

* {forward}`PrimeSpectrum.vanishingIdeal_range_comap_comp_toPrimeSpectrum`: for $`S` Jacobson, the
  images of the closed points of $`\operatorname{Spec} S` cut out $`\sqrt{\ker f}`.
* {forward}`PrimeSpectrum.closure_range_comap_comp_toPrimeSpectrum`: their closure is $`V(\ker f)`.
* {forward}`PrimeSpectrum.vanishingIdeal_range_comap_comp_toPrimeSpectrum_eq_ker`: for
  $`R \to B \to C` with $`B` reduced, $`B \to C` injective and $`C` Jacobson, the images of the
  closed points of $`\operatorname{Spec} C` cut out $`\ker (R \to B)`.

## References

* M. Emerton and V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras* (2020), proof of
  Proposition 2.11.
-/

public section

open Ideal

namespace PrimeSpectrum

variable {R S : Type*} [CommSemiring R] [CommRing S]

/-- The images in $`\operatorname{Spec} R` of the closed points of $`\operatorname{Spec} S`, for
{lean}`S` a Jacobson ring, are dense in the closure $`V(\ker f)` of the whole image, compare
{name}`PrimeSpectrum.closure_range_comap`. -/
theorem closure_range_comap_comp_toPrimeSpectrum [IsJacobsonRing S] (f : R →+* S) :
    closure (Set.range (comap f ∘ MaximalSpectrum.toPrimeSpectrum)) =
      zeroLocus (RingHom.ker f) := by
  rw [Set.range_comp, MaximalSpectrum.toPrimeSpectrum_range, ← closure_range_comap]
  exact (continuous_comap f).closure_image_closedPoints

/-- The images in $`\operatorname{Spec} R` of the closed points of $`\operatorname{Spec} S`, for
{lean}`S` a Jacobson ring, have vanishing ideal $`\sqrt{\ker f}`: the closed points detect the
whole image of $`\operatorname{Spec} S`, compare {name}`PrimeSpectrum.vanishingIdeal_range_comap`.
-/
theorem vanishingIdeal_range_comap_comp_toPrimeSpectrum [IsJacobsonRing S] (f : R →+* S) :
    vanishingIdeal (Set.range (comap f ∘ MaximalSpectrum.toPrimeSpectrum)) =
      (RingHom.ker f).radical := by
  rw [← vanishingIdeal_closure, closure_range_comap_comp_toPrimeSpectrum,
    vanishingIdeal_zeroLocus_eq_radical]

/-- Let $`R \to B \to C` be algebras with {lean}`B` reduced, $`B \to C` injective and {lean}`C` a
Jacobson ring. Then an element of {lean}`R` vanishing at the image of every closed point of
$`\operatorname{Spec} C` maps to zero in {lean}`B`.

The typical case is the generic fibre $`C = B[1/\varpi]` of a reduced algebra {lean}`B` on which
$`\varpi` is a non-zero-divisor. Reducedness and the injectivity are both needed: for a discrete
valuation ring $`O` with uniformizer $`\varpi`, $`R = O[x]` and $`C = B[1/\varpi]`, the element
$`x \in R` vanishes at the image of every closed point of $`\operatorname{Spec} C` but is nonzero in
{lean}`B`, both for the nonreduced $`B = O[x]/(x^2)` and for $`B = O[x]/(\varpi x)`, where
$`B \to B[1/\varpi]` is not injective. -/
theorem vanishingIdeal_range_comap_comp_toPrimeSpectrum_eq_ker {B C : Type*} [CommRing B]
    [CommRing C] [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C] [IsReduced B]
    [IsJacobsonRing C] (h : Function.Injective (algebraMap B C)) :
    vanishingIdeal (Set.range (comap (algebraMap R C) ∘ MaximalSpectrum.toPrimeSpectrum)) =
      RingHom.ker (algebraMap R B) := by
  rw [vanishingIdeal_range_comap_comp_toPrimeSpectrum, IsScalarTower.algebraMap_eq R B C,
    RingHom.ker_comp_of_injective _ h, RingHom.ker_eq_comap_bot]
  exact (isRadical_bot.comap _).radical

end PrimeSpectrum
