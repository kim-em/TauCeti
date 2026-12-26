/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.RingTheory.Localization.Normal
import scripts.DocRoles

set_option doc.verso true

/-!
# Geometrically normal algebras

A ring $`R` is _normal_ when its localization at every prime is an integrally closed domain (Stacks,
Definition 10.37.11 (00GV)); this is the condition
{lean}`∀ (R : Type) [CommRing R] (p : Ideal R) [p.IsPrime], IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)`,
which
{name (scope := "TauCeti.AlgebraicGeometry.Scheme.Normal")}`TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff_forall_localization`
identifies with the normality of $`\operatorname{Spec} R`.

An algebra $`A` over a field $`k` is _geometrically normal_ when $`K \otimes_{k} A` is normal for
every field extension $`K / k` (Stacks, Definition 10.165.2 (0380), condition (1) of Lemma 10.165.1
(037Z)). The ring $`K \otimes_{k} A` need not be a domain: for $`k = \mathbb{Q}` and
$`A = K = \mathbb{Q}(i)` it is $`\mathbb{Q}(i) \times \mathbb{Q}(i)`, which is normal. Geometric
normality is stronger than geometric reducedness: over $`k = \mathbb{F}_p(t)` with $`p > 2`, the
domain $`k[x, y] / (x^p + y^2 + t)` stays a domain after every field extension, but is not normal
after adjoining $`t^{1 / p}`.

## Main definitions

* {forward}`Algebra.IsGeometricallyNormal` $`k` $`A`: $`K \otimes_{k} A` is normal for every field
  extension $`K / k` in the universe of $`k`.

## Main results

* {forward}`Ideal.isDomain_and_isIntegrallyClosed_atPrime_of_isGeometricallyNormal`: a geometrically
  normal algebra is a normal ring.
* {forward}`Algebra.IsGeometricallyNormal.isReduced_tensorProduct`: every $`K \otimes_{k} A` is
  reduced.
* {forward}`Algebra.IsGeometricallyNormal.of_subsingleton`: the zero ring is geometrically normal.

## References

* [Stacks Project, Lemma 10.165.1](https://stacks.math.columbia.edu/tag/037Z) and
  [Definition 10.165.2](https://stacks.math.columbia.edu/tag/0380).
-/

public section

open TensorProduct

universe u v

namespace Algebra

/-- An algebra {lean}`A` over a field {lean}`k` is *geometrically normal* when $`K \otimes_{k} A` is
a normal ring for every field extension $`K / k`: its localization at every prime is an integrally
closed domain. The fields $`K` range over the universe of {lean}`k`. Stacks, Definition 10.165.2
(0380). -/
@[stacks 0380]
class IsGeometricallyNormal (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A] :
    Prop where
  /-- For every field extension $`K / k`, every localization of $`K \otimes_{k} A` at a prime is an
  integrally closed domain. -/
  forall_isDomain_and_isIntegrallyClosed (K : Type u) [Field K] [Algebra k K]
    (P : Ideal (K ⊗[k] A)) [P.IsPrime] :
    IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)

namespace IsGeometricallyNormal

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]

/-- *A geometrically normal algebra is a normal ring*: taking $`K = k`, the ring
$`k \otimes_{k} A \cong A` is normal. -/
theorem _root_.Ideal.isDomain_and_isIntegrallyClosed_atPrime_of_isGeometricallyNormal
    [IsGeometricallyNormal k A] (q : Ideal A)
    [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) :=
  (TensorProduct.lid k A).toRingEquiv.forall_isDomain_and_isIntegrallyClosed
    (fun P _ ↦ forall_isDomain_and_isIntegrallyClosed (A := A) k P) q

/-- If {lean}`A` is geometrically normal over {lean}`k`, then for every field extension $`K / k` (in
the universe of {lean}`k`), $`K \otimes_{k} A` is reduced. -/
theorem isReduced_tensorProduct [IsGeometricallyNormal k A] (K : Type u) [Field K] [Algebra k K] :
    IsReduced (K ⊗[k] A) :=
  isReduced_ofLocalizationMaximal _ fun P _ ↦
    have := (forall_isDomain_and_isIntegrallyClosed (A := A) K P).1
    inferInstance

/-- *The zero ring is geometrically normal*: every $`K \otimes_{k} A` is the zero ring, which has no
prime ideals. -/
theorem of_subsingleton [Subsingleton A] : IsGeometricallyNormal k A where
  forall_isDomain_and_isIntegrallyClosed _ _ _ P hP :=
    absurd (Subsingleton.elim (⊤ : Ideal _) P) hP.ne_top.symm

end IsGeometricallyNormal

end Algebra
