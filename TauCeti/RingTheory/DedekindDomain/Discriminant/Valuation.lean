/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic
public import TauCeti.RingTheory.Ideal.Norm.RelNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficients of the relative discriminant

The relative discriminant $`\operatorname{relDiscr}(A, B)` is the relative norm of the different
ideal, so its coefficient at a prime ideal $`p` of $`A` is determined by the coefficients of the
different at the primes of $`B` above $`p`, each weighted by a residue degree:

$`\operatorname{mult}_p(\operatorname{relDiscr}(A, B)) = \sum_{P \mid p} f(P / p) \cdot \operatorname{mult}_P(\mathfrak{D}(B / A))`.

This is the coefficient formula for {forward_lean (ns := TauCeti)}`relDiscr` specifically: it is
{name}`TauCeti.multiplicity_relNorm` applied to the different, through
{name (full := TauCeti.relDiscr_def)}`relDiscr_def`. The hypotheses are those of that formula: $`p`
is a prime ideal of $`A`, and the extension of fraction fields is separable.

The coefficient $`\operatorname{mult}_p(I)` is Mathlib's {name}`multiplicity`, the normalization in
which {name}`Ideal.finprod_heightOneSpectrum_pow_multiplicity` recovers an ideal from its
coefficients.

## Main results

* {forward}`TauCeti.multiplicity_relDiscr`: the coefficient of the relative discriminant at $`p` is
  the weighted sum of the coefficients of the different at the primes above $`p`.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic number theory_], Chapter III, §2.
-/

public section

open Ideal

namespace TauCeti

attribute [local instance] FractionRing.liftAlgebra

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

variable (B) in
/-- *The coefficients of the relative discriminant.* At a prime ideal {lean}`p` of {lean}`A`, the
coefficient of {lean}`relDiscr A B` is the sum of the coefficients of the different at the primes
above {lean}`p`, each weighted by its residue degree. -/
theorem multiplicity_relDiscr (p : Ideal A) [p.IsPrime] [Fintype (p.primesOver B)] :
    multiplicity p (relDiscr A B) =
      ∑ P ∈ (p.primesOver B).toFinset,
        P.inertiaDeg A * multiplicity P (differentIdeal A B) := by
  rw [relDiscr_def]
  exact multiplicity_relNorm B p

end TauCeti

end
