/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Inflation
import scripts.DocRoles

set_option doc.verso true

/-!
# Inflation from the maximal pro-p quotient of an absolute Galois group

For a field $`K` and a prime $`p`, pullback along the quotient $`G_K \to G_K(p)` identifies
degree-one continuous cohomology with trivial $`\mathbb{F}_p` coefficients. In degree two the same
inflation map is injective. These are the low-degree comparison results between the absolute Galois
group and its maximal pro-$`p` quotient, specialized from the statements
{name}`TauCeti.inflH1MaximalProP` and {name}`TauCeti.inflH2MaximalProP_injective` for an arbitrary
profinite group.

## Main results

* {forward}`TauCeti.inflH1AbsoluteGaloisProP`: degree-one inflation from $`G_K(p)` to $`G_K` is a
  linear equivalence.
* {forward}`TauCeti.inflH2AbsoluteGaloisProP_injective`: degree-two inflation from $`G_K(p)` to
  $`G_K` is injective.

## References

* J.-P. Serre, _Galois Cohomology_, Chapter I, §2.6 and §4.3.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, I §1.6.
-/

public section

namespace TauCeti

universe u

variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K]

/-- *Degree-one inflation from the maximal pro-{lean}`p` quotient.* Pullback along
$`G_K \to G_K(p)` identifies $`H^1(G_K(p), \mathbb{F}_p)` with $`H^1(G_K, \mathbb{F}_p)`. -/
noncomputable def inflH1AbsoluteGaloisProP :
    cohomFp p (absoluteGaloisGroupProP p K) 1 ≃ₗ[ZMod p]
      cohomFp p (Field.absoluteGaloisGroup K) 1 :=
  inflH1MaximalProP p (Field.absoluteGaloisGroup K)

/-- The degree-one equivalence is the usual contravariant cohomology map along $`G_K \to G_K(p)`. -/
@[simp]
theorem inflH1AbsoluteGaloisProP_apply
    (x : cohomFp p (absoluteGaloisGroupProP p K) 1) :
    inflH1AbsoluteGaloisProP p K x =
      cohomFpMap p (absoluteGaloisGroupProPQuotientMap p K) 1 x :=
  inflH1MaximalProP_apply p (Field.absoluteGaloisGroup K) x

omit [Fact p.Prime] in
/-- *Degree-two inflation from $`G_K(p)` to $`G_K` is injective.* The inflation map
$`H^2(G_K(p), \mathbb{F}_p) \to H^2(G_K, \mathbb{F}_p)` is injective. -/
theorem inflH2AbsoluteGaloisProP_injective :
    Function.Injective (cohomFpMap p (absoluteGaloisGroupProPQuotientMap p K) 2) :=
  inflH2MaximalProP_injective p (Field.absoluteGaloisGroup K)

end TauCeti
