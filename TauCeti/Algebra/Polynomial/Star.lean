/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The involution of a star algebra on polynomial values

Let $`R` be a commutative star ring and $`A` a star $`R`-algebra. The involution of $`A` carries the
value of a polynomial $`p` at $`a` to the value at $`\operatorname{star}(a)` of the polynomial with
conjugated coefficients ({forward}`Polynomial.star_aeval`). In particular a polynomial with
self-adjoint coefficients takes self-adjoint values at self-adjoint elements, for instance at a
hermitian matrix; {forward}`IsSelfAdjoint.aeval` records this for a coefficient ring with trivial
star, such as $`\mathbb{R}`. When {forward_lean}`γ * star γ = 1` and
$`\operatorname{aeval}(\gamma, v) \cdot \gamma = 1`, {forward}`Polynomial.star_aeval_eq_aeval_comp`
expresses $`\operatorname{star}(\operatorname{aeval}(\gamma, f))` as
$`\operatorname{aeval}(\gamma, \operatorname{map}(\operatorname{starRingEnd}(R), f) \circ v)`.

## Provenance

{forward}`Polynomial.star_aeval_eq_aeval_comp` is adapted from the source's lemma on the conjugate
transpose of a polynomial evaluated at a unitary matrix in
[src/Lib/GaloisRep/BaseChange/GlobalRoot.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/BaseChange/GlobalRoot.lean)
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
({url}`https://github.com/lsernau/grh-lean`, commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe),
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from unitary matrices over a commutative
star ring to arbitrary star algebras.
-/

public section

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A] [Algebra R A]
  [StarModule R A]

/-- The involution carries the value of {lean}`p` at {lean}`a` to the value at {lean}`star a` of
{lean}`p` with its coefficients conjugated. -/
theorem star_aeval (p : R[X]) (a : A) :
    star (aeval a p) = aeval (star a) (p.map (starRingEnd R)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k r =>
    simp [← algebraMap_star_comm, Algebra.commutes, starRingEnd_apply]

/-- If {lean}`γ * star γ = 1` and {lean}`aeval γ v` is a left inverse of {lean}`γ`, then the adjoint
of {lean}`aeval γ f` is obtained by conjugating the coefficients of {lean}`f` and composing with
{lean}`v`. -/
theorem star_aeval_eq_aeval_comp {γ : A} {v : R[X]}
    (hγ : γ * star γ = 1) (hv : aeval γ v * γ = 1) (f : R[X]) :
    star (aeval γ f) = aeval γ ((f.map (starRingEnd R)).comp v) := by
  have h_inv : star γ = aeval γ v := (left_inv_eq_right_inv hv hγ).symm
  rw [star_aeval, h_inv, aeval_comp]

end Polynomial

namespace IsSelfAdjoint

variable {R A : Type*} [CommSemiring R] [StarRing R] [TrivialStar R] [Semiring A] [StarRing A]
  [Algebra R A] [StarModule R A]

/-- A polynomial over a coefficient ring with trivial star (such as $`\mathbb{R}`), evaluated at a
self-adjoint element, is self-adjoint. -/
protected theorem aeval {x : A} (hx : IsSelfAdjoint x) (p : Polynomial R) :
    IsSelfAdjoint (Polynomial.aeval x p) := by
  rw [IsSelfAdjoint, Polynomial.star_aeval, hx.star_eq]
  congr 1
  ext
  simp

end IsSelfAdjoint
