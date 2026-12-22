/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.CentralSimple.Degree` is imported publicly: `TauCeti.Algebra.deg` appears in the
-- statement of `TauCeti.Algebra.deg_moduleEnd`. It also re-exports `Mathlib.Algebra.Central.Basic`
-- and `Mathlib.RingTheory.SimpleRing.Basic`, hence `Algebra.IsCentral` and `IsSimpleRing`, which is
-- why neither is imported again here.
public import TauCeti.Algebra.CentralSimple.Degree
-- Public: Mathlib's `Algebra.IsCentral` instance for the endomorphisms of a free module is the
-- centrality half of "central simple", so it has to reach everywhere `Module.End K V` is asked for
-- as a central simple algebra. It also re-exports `Mathlib.Algebra.Module.LinearMap.End`, hence
-- `Module.End` itself, which is why that is not imported again here.
public import Mathlib.Algebra.Central.End
-- Non-public: the general simplicity theorem for endomorphism rings over simple Artinian rings is
-- used only to supply the field-specific instance below. The dimension count
-- `Module.finrank_linearMap` needs no import of its own: it arrives with
-- `TauCeti.Algebra.CentralSimple.Degree`.
import TauCeti.RingTheory.Semisimple.EndAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The endomorphism algebra of a finite-dimensional vector space is central simple

For a nonzero finite-dimensional vector space $`V` over a field $`K`, the algebra
$`\operatorname{End}_K(V)` is central simple over $`K`: it is the untwisted, "split" central simple
algebra of degree $`\operatorname{finrank}_K(V)`. Centrality is already Mathlib's: its
{name}`Algebra.IsCentral` instance in {module}`Mathlib.Algebra.Central.End` covers the endomorphisms
of any free module. This file supplies the missing half, simplicity, as the instance typeclass
inference needs, so that $`\operatorname{End}_K(V)` is available wherever a central simple algebra
is asked for, and computes the degree. The simplicity theorem itself is the more general
{name}`IsSimpleRing.moduleEnd`, for finite modules over simple Artinian rings; this file promotes
its field specialization to an instance.

Simplicity is not reproved here. The general theorem presents an endomorphism ring as a matrix
algebra over the division ring supplied by Schur's lemma. The content of the declaration in this
file is that its field specialization is available to instance search.

Finite-dimensionality is essential for simplicity: on an infinite-dimensional $`V` the endomorphisms
of finite rank form a proper nonzero two-sided ideal of $`\operatorname{End}_K(V)`. The centre, by
contrast, is the scalars in any dimension, which is why Mathlib's centrality instance carries no
finiteness hypothesis.

## Main results

* {forward}`IsSimpleRing.moduleEnd_of_field`: {forward_lean}`Module.End K V` is a simple ring,
  for $`V` a nonzero finite-dimensional $`K`-vector space, as an instance specialization of
  {name}`IsSimpleRing.moduleEnd`.
* {forward}`TauCeti.Algebra.deg_moduleEnd`: the degree of {forward_lean}`Module.End K V` is
  {forward_lean}`Module.finrank K V`, for any finite-dimensional $`V` -- nonzero or not, since the
  degree is defined for every algebra whose dimension is a square. Equivalently
  {forward_lean}`Module.finrank K (Module.End K V) = (Module.finrank K V) ^ 2`, which is Mathlib's
  {name}`Module.finrank_linearMap`; the point of stating it degree-side is that
  {name}`TauCeti.Algebra.deg` is the invariant that composes, so a split algebra of degree $`d` can
  be compared with a general central simple algebra of degree $`d`.

## References

* R. S. Pierce, _Associative Algebras_, Springer GTM 88 (1982), Chapter 12.
-/

public section

universe u v

variable (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

namespace IsSimpleRing

variable [Nontrivial V]

/-- *The endomorphism algebra of a nonzero finite-dimensional vector space is a simple ring.*

Finite-dimensionality cannot be dropped: on an infinite-dimensional {lean}`V` the finite-rank
endomorphisms are a proper nonzero two-sided ideal. This is the field specialization of
{name}`IsSimpleRing.moduleEnd`. -/
instance moduleEnd_of_field : IsSimpleRing (Module.End K V) :=
  moduleEnd

end IsSimpleRing

namespace TauCeti

/-- The degree of the endomorphism algebra {lean}`Module.End K V` is the dimension of {lean}`V`.
This is the degree-side reading of {name}`Module.finrank_linearMap`, and it needs no hypothesis
beyond finite-dimensionality: {name}`TauCeti.Algebra.deg` is {name}`Nat.sqrt` of the dimension, and
the dimension of {lean}`Module.End K V` is a square whether or not {lean}`V` is nonzero. It is the
degree of a *split central simple* algebra exactly when {lean}`V` is nonzero, which is the extra
hypothesis {name}`IsSimpleRing.moduleEnd_of_field` carries; for $`V = 0` the ring
{lean}`Module.End K V` is trivial, hence not simple, and both sides read $`0`. -/
@[simp]
theorem Algebra.deg_moduleEnd : deg K (Module.End K V) = Module.finrank K V :=
  deg_eq_of_finrank_eq_sq (by rw [Module.finrank_linearMap, sq])

end TauCeti
