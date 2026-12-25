/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Prescription
public import TauCeti.NumberTheory.LocalField.ProP.Inflation
public import TauCeti.NumberTheory.LocalField.ProP.Rank
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Character.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.CupForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Local maximal pro-$`p` Galois groups are Demushkin groups

Let $`K` be a nonarchimedean local field containing a primitive $`p`th root of unity, for a prime
$`p`. Then the maximal pro-$`p` quotient $`G_K(p)` of its absolute Galois group is a Demushkin
group: it is pro-$`p`, $`H^1(G_K(p), \mathbb{F}_p)` is finite, $`H^2(G_K(p), \mathbb{F}_p)` is
one-dimensional, and the cup-product pairing on $`H^1(G_K(p), \mathbb{F}_p)` is perfect. All four
clauses are read off from $`G_K` through inflation, which is an isomorphism in degrees one and two.

When moreover $`K` is a finite extension of $`\mathbb{Q}_p`, the rank of this Demushkin group, its
number of topological generators, is $`[K : \mathbb{Q}_p] + 2`; this is the rank at which Labute's
classification of Demushkin groups is applied to $`G_K(p)`.

The other invariant entering that classification is the canonical character of the Demushkin group,
the unique continuous character $`G_K(p) \to \mathbb{Z}_p^x` with Labute's prescription property.
For $`G_K(p)` it is the cyclotomic orientation, the character through which the $`p`-adic cyclotomic
character of $`G_K` factors, because the cyclotomic orientation has the prescription property by
Kummer theory. In particular the canonical character and the cyclotomic character have the same
image in $`\mathbb{Z}_p^x`.

## Main results

* {forward}`TauCeti.isDemushkin_absoluteGaloisGroupProP_of_mu`: $`G_K(p)` is a Demushkin group when
  $`K` contains a primitive $`p`th root of unity.
* {forward}`TauCeti.demushkinRank_absoluteGaloisGroupProP`: its rank is $`[K : \mathbb{Q}_p] + 2`.
* {forward}`TauCeti.demushkinCharacter_absoluteGaloisGroupProP`: its canonical character is the
  cyclotomic orientation.
* {forward}`TauCeti.range_demushkinCharacter_absoluteGaloisGroupProP`: the image of its canonical
  character is the image of the cyclotomic character.

## References

* S. P. Demushkin, _The group of a maximal $`p`-extension of a local field_, Izv. Akad. Nauk SSSR
  Ser. Mat. 25 (1961), 329–346.
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132.
* J.-P. Serre, _Galois Cohomology_, Chapter II, §5.6, Theorem 4.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.5.11).
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- *Demushkin's theorem*: the maximal pro-{lean}`p` quotient $`G_K(p)` of the absolute Galois group
of a nonarchimedean local field {lean}`K` containing a primitive {lean}`p`th root of unity is a
Demushkin group. -/
theorem isDemushkin_absoluteGaloisGroupProP_of_mu (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    IsDemushkin p (absoluteGaloisGroupProP p K) :=
  let ⟨_, hζ⟩ := hmu
  have : NeZero (p : K) := hζ.neZero'
  .of_cupFp_injective (isProP_absoluteGaloisGroupProP p K) Module.Finite.of_finite
    (finrank_cohomFp_two_absoluteGaloisGroupProP_of_mu p K hmu)
    (cupFp_bijective_absoluteGaloisGroupProP_of_mu p K hmu).injective

/-- *The rank of the Demushkin group $`G_K(p)`* is $`[K : \mathbb{Q}_p] + 2` for a finite extension
{lean}`K` of $`\mathbb{Q}_p` containing a primitive {lean}`p`th root of unity. -/
theorem demushkinRank_absoluteGaloisGroupProP [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    demushkinRank (isDemushkin_absoluteGaloisGroupProP_of_mu p K hmu) =
      Module.finrank ℚ_[p] K + 2 :=
  (isDemushkin_absoluteGaloisGroupProP_of_mu p K hmu).finrank_cohomFp_one.symm.trans
    (finrank_cohomFp_one_absoluteGaloisGroupProP_of_exists_isPrimitiveRoot p K hmu)

/-- *The canonical character of the Demushkin group $`G_K(p)` is the cyclotomic orientation*: the
unique continuous character $`G_K(p) \to \mathbb{Z}_p^x` with the prescription property is the
character through which the {lean}`p`-adic cyclotomic character of $`G_K` factors, for a
nonarchimedean local field {lean}`K` containing a primitive {lean}`p`th root of unity. -/
theorem demushkinCharacter_absoluteGaloisGroupProP (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    demushkinCharacter (isDemushkin_absoluteGaloisGroupProP_of_mu p K hmu) =
      cyclotomicOrientation p K hmu :=
  ((cyclotomicOrientation_hasPrescriptionProperty p K hmu).eq_demushkinCharacter _).symm

/-- *The image of the canonical character of $`G_K(p)`* is the image of the cyclotomic character of
$`G_K`, for a nonarchimedean local field {lean}`K` containing a primitive {lean}`p`th root of unity.
-/
@[simp]
theorem range_demushkinCharacter_absoluteGaloisGroupProP (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    (demushkinCharacter (isDemushkin_absoluteGaloisGroupProP_of_mu p K hmu) :
        absoluteGaloisGroupProP p K →* ℤ_[p]ˣ).range =
      (localCyclotomicCharacter p K).range := by
  rw [demushkinCharacter_absoluteGaloisGroupProP p K hmu]
  exact cyclotomicOrientation_range hmu

end TauCeti
