/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of the ramification locus of an extension of Dedekind domains

Let $`B` be a Dedekind domain, module-finite and torsion-free over a Dedekind domain $`A`, with the
extension of fraction fields separable. Mathlib's {name}`Algebra.unramifiedLocus` of $`A` and $`B`
is the set of primes of $`B` at which $`B` is unramified over $`A`, and Mathlib knows it is open.
Here it is shown that its complement — the ramification locus — is _finite_.

The tool is the different ideal. Mathlib's {name}`not_dvd_differentIdeal_iff` says a prime is
unramified exactly when it does not divide $`\operatorname{differentIdeal}(A, B)`, and
{name}`differentIdeal_ne_bot` says that ideal is nonzero; a nonzero ideal of a Dedekind domain has
only finitely many divisors.

## Main results

* {forward}`Algebra.finite_compl_unramifiedLocus`: the ramification locus is finite.

Stated over Dedekind domains directly rather than in an AKLB tower: no ambient fraction fields $`K`
and $`L` and no {name}`IsIntegralClosure` instance for $`B` over $`A` in $`L` are needed, since the
separability hypothesis can be carried by {name}`FractionRing` $`A` and {name}`FractionRing` $`B`
themselves, which is the form {name}`not_dvd_differentIdeal_iff` already takes.

The finiteness is consumed by {module -checked}`TauCeti.NumberTheory.Chebotarev.RamifiedPrimes`,
which contracts the ramification locus of $`\mathcal{O} L` over $`\mathcal{O} K` to build the finite
set of primes of $`K` ramifying in $`L`.

## Provenance

Ported from the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, at
[dev/hasse-weil @ 513e83879e2f][AINTLIB-513e838]),
[HasseWeil/Curves/RamificationFinite.lean][RamificationFinite], declarations the source's finiteness
lemma for primes dividing the different ideal, the source's finiteness lemma for primes of
ramification index other than one and the source's finiteness lemma for ramified primes lying under.

Changes from the source. The source works in an AKLB tower and rebuilds the standard instances along
the way, including {name}`differentIdeal_ne_bot`, which Mathlib now proves; those are dropped, and
with them the tower. The ramification locus is named by Mathlib's {name}`Algebra.unramifiedLocus`
and the criterion by Mathlib's {name}`Algebra.IsUnramifiedAt`, in place of the source's hand-rolled
ramified-under locus definition and its $`\operatorname{ramificationIdx} \ne 1` spelling. The
source's divisor-finiteness step is Mathlib's {name}`UniqueFactorizationMonoid.fintypeSubtypeDvd`
applied to the monoid of ideals, so it is neither rebuilt nor made public API here. Sixteen
declarations become one.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[RamificationFinite]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Curves/RamificationFinite.lean
-/

public section

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace Algebra

variable (A B : Type*) [CommRing A] [IsDedekindDomain A] [CommRing B] [Algebra A B]
  [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- *A module-finite, torsion-free extension of Dedekind domains whose fraction-field extension
is separable ramifies at only finitely many primes*: the complement of
{name}`Algebra.unramifiedLocus` is finite. A ramified prime divides the different ideal, which is
nonzero and so, being an ideal of a Dedekind domain, has finitely many divisors. -/
theorem finite_compl_unramifiedLocus : (unramifiedLocus A B)ᶜ.Finite := by
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (differentIdeal_ne_bot (A := A) (B := B))
  refine .of_finite_image (.subset (s := {I | I ∣ differentIdeal A B}) (Set.toFinite _) ?_)
    fun _ _ _ _ ↦ PrimeSpectrum.ext
  rintro _ ⟨p, hp, rfl⟩
  exact dvd_differentIdeal_iff.mpr hp

end Algebra

end
