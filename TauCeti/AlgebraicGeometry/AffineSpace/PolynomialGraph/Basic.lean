/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.RingTheory.MvPolynomial.PolynomialGraph
import scripts.DocRoles

set_option doc.verso true

/-!
# Kronecker graphs avoiding a hypersurface

For a commutative ring $`R`, the spectrum of the base-$`B` Kronecker substitution
{forward}`MvPolynomial.polynomialGraph` of $`R`, $`m` and $`B` is a morphism
$`\operatorname{Spec} R[T] \to \operatorname{Spec} R[X_0, \ldots, X_{m-1}]`, the graph
$`T \mapsto (T, T^B, \ldots, T^{B^{m - 1}})` of the affine line in affine $`m`-space, which is a
closed immersion when $`m \ne 0`. Given a nonzero polynomial $`h`, choosing $`B` larger than every
exponent of $`h` makes the pullback of $`h` along this graph nonzero
({forward}`AlgebraicGeometry.exists_avoiding_graph`). The preimage of the complement of the
hypersurface $`V(h)` under the graph is the principal open subset of the nonzero pullback. Over a
field this is a nonempty, hence dense, open subset of the affine line, since $`k[T]` is a domain;
over a ring with nilpotents it can be empty. This is how a curve through a rational point of an
étale chart of affine space is made to meet a prescribed dense open subset.

The base must be chosen after $`h`: for $`m \ge 2` the graph itself lies in the hypersurface
$`V(X_1 - X_0^B)`.

For every $`m` and $`B` the graph is a morphism over $`\operatorname{Spec} R`, and for $`B \ne 0` it
sends the origin of the line to the origin of affine $`m`-space.

## Main results

* {forward}`AlgebraicGeometry.isClosedImmersion_spec_map_polynomialGraph`: for $`m \ne 0` the graph
  is a closed immersion.
* {forward}`AlgebraicGeometry.exists_avoiding_graph`: a nonzero polynomial in $`m` variables has
  nonzero pullback along the graph given by some base $`B \ge 2` exceeding all of its exponents.
* {forward}`AlgebraicGeometry.SpecMap_polynomialGraph_comp_SpecMap_algebraMap`: the graph is a
  morphism over $`\operatorname{Spec} R`.
* {forward}`AlgebraicGeometry.SpecMap_constantCoeff_comp_SpecMap_polynomialGraph`: for $`B \ne 0`
  the graph sends the origin to the origin.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, arXiv:2103.09945v2, proofs of Corollary 5.2.7 and Proposition 5.3.5, where a curve
  through a rational point meeting a dense open set is needed.
-/

public section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The graph $`\operatorname{Spec} R[T] \to \operatorname{Spec} R[X_0, \ldots, X_{m-1}]` of the
base-{lean}`B` Kronecker substitution is a morphism over $`\operatorname{Spec} R`, for every
{lean}`m` and every base {lean}`B`. -/
@[reassoc]
theorem SpecMap_polynomialGraph_comp_SpecMap_algebraMap (B : ℕ) :
    Spec.map (CommRingCat.ofHom (polynomialGraph R m B)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin m) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, MvPolynomial.algebraMap_eq,
    polynomialGraph_comp_C, Polynomial.algebraMap_eq]

/-- For $`B \ne 0` the graph of the base-{lean}`B` Kronecker substitution sends the origin of the
affine line, the spectrum of {name}`Polynomial.constantCoeff`, to the origin of affine
{lean}`m`-space, the spectrum of {name}`MvPolynomial.constantCoeff`. For $`B = 0` and $`m \ge 2` it
does not, since then $`X_1 \mapsto 1`. -/
@[reassoc (attr := simp)]
theorem SpecMap_constantCoeff_comp_SpecMap_polynomialGraph {B : ℕ} (hB : B ≠ 0) :
    Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := R))) ≫
      Spec.map (CommRingCat.ofHom (polynomialGraph R m B)) =
      Spec.map (CommRingCat.ofHom (constantCoeff (R := R) (σ := Fin m))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, constantCoeff_comp_polynomialGraph hB]

/-- For $`m \ne 0` the graph
$`\operatorname{Spec} R[T] \to \operatorname{Spec} R[X_0, \ldots, X_{m-1}]` of the base-{lean}`B`
Kronecker substitution, $`T \mapsto (T, T^B, \ldots, T^{B^{m - 1}})`, is a closed immersion, for
every base {lean}`B`. -/
instance isClosedImmersion_spec_map_polynomialGraph [NeZero m] (B : ℕ) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (polynomialGraph R m B))) :=
  .spec_of_surjective _ polynomialGraph_surjective

/-- *A Kronecker graph avoiding a hypersurface.* For a nonzero polynomial {lean}`h` in {lean}`m`
variables over a commutative ring, there is a base $`B \ge 2` exceeding every exponent in the
support of {lean}`h` such that the pullback of {lean}`h` along the graph
$`T \mapsto (T, T^B, \ldots, T^{B^{m - 1}})` is nonzero; when $`m \ne 0`, this graph is a closed
immersion by {name}`isClosedImmersion_spec_map_polynomialGraph`. By
{name}`MvPolynomial.polynomialGraph_eq_zero_iff`, every base exceeding all exponents of {lean}`h`
makes the pullback nonzero. -/
theorem exists_avoiding_graph {h : MvPolynomial (Fin m) R} (hh : h ≠ 0) :
    ∃ B : ℕ, 2 ≤ B ∧ (∀ d ∈ h.support, ∀ i, d i < B) ∧ polynomialGraph R m B h ≠ 0 := by
  have hB : ∀ d ∈ h.support, ∀ i, d i < h.totalDegree + 2 := fun d hd i ↦ by
    have := (monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree h i)
    omega
  exact ⟨h.totalDegree + 2, by omega, hB, (polynomialGraph_eq_zero_iff hB).not.mpr hh⟩

end AlgebraicGeometry
