/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Kähler forms along holomorphic local diffeomorphisms

Let $`q : M \to N` be a surjective map of complex manifolds which is a smooth local diffeomorphism
of the underlying real manifolds and is holomorphic, for instance the projection of a complex
manifold onto its quotient by a free, properly discontinuous group of biholomorphisms. A real
two-form $`\sigma` on $`N` is then Kähler exactly when its pullback $`q^* \sigma` is Kähler on $`M`
({forward}`IsLocalDiffeomorph.isKahler_mpullback_ofComplexManifold_iff`).

Both complex structures are integrable, so being Kähler means being closed and compatible
({name}`TauCeti.SmoothTwoForm.isKahler_ofComplexManifold_iff`). Closedness can be tested after
pulling back along a surjective local diffeomorphism
({name}`IsLocalDiffeomorph.isClosed_mpullback_iff`). Since $`q` is holomorphic, the complex
structure of $`M` is the pullback of that of $`N` along $`q`, whose descent along $`q` recovers the
structure of $`N` ({name}`TauCeti.SmoothAlmostComplexStructure.descend_localPullback`);
compatibility with a descended structure is tested upstairs
({name}`TauCeti.SmoothAlmostComplexStructure.compatible_descend_iff`).

This is how Kähler forms are put on quotients: a Kähler form on the cover which is invariant under
the deck group descends to a Kähler form on the quotient.

## Main results

* {forward}`IsLocalDiffeomorph.isKahler_mpullback_ofComplexManifold_iff`: along a surjective
  holomorphic local diffeomorphism, a two-form is Kähler exactly when its pullback is.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005,
  Section 3.1.
-/

public section

open Function
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
  {q : M → N}

open TauCeti TauCeti.SmoothAlmostComplexStructure in
/-- *Kähler forms along a holomorphic local diffeomorphism.* If $`q : M \to N` is a surjective
holomorphic map of complex manifolds which is a smooth local diffeomorphism, such as the projection
onto a quotient by a free, properly discontinuous group of biholomorphisms, then a real two-form
{lean}`σ` on {lean}`N` is Kähler exactly when its pullback $`q^* \sigma` is Kähler on {lean}`M`. -/
theorem IsLocalDiffeomorph.isKahler_mpullback_ofComplexManifold_iff
    (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ q) (hsurj : Surjective q)
    (hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') q) {σ : SmoothTwoForm 𝓘(ℝ, E') N} :
    SmoothTwoForm.IsKahler (SmoothForm.mpullback q hq.contMDiff σ) (ofComplexManifold E M) ↔
      σ.IsKahler (ofComplexManifold E' N) := by
  -- The structure of `M` is the pullback of that of `N`, since `q` is holomorphic.
  have hJ : ofComplexManifold E M = localPullback hq (ofComplexManifold E' N) :=
    (eq_localPullback_iff hq _ _).2 fun x v ↦ (hhol x).mfderiv_ofComplexManifold_apply v
  rw [SmoothTwoForm.isKahler_ofComplexManifold_iff, SmoothTwoForm.isKahler_ofComplexManifold_iff,
    hq.isClosed_mpullback_iff hsurj,
    ← descend_localPullback hq (ofComplexManifold E' N) hsurj, compatible_descend_iff, ← hJ]
