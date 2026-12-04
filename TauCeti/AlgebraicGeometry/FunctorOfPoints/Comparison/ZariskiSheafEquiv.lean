/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.ZariskiTopology
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
public import TauCeti.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-!
# Zariski sheaves on LRS-schemes are Zariski sheaves on affines

For a commutative ring `R`, restriction along Mathlib's relative spectrum functor `algSpec` is an
equivalence between sheaves of sets on LRS-schemes over `Spec R` with the Zariski topology and
sheaves of sets on the algebraic Zariski site `(CommAlgCat R)ᵒᵖ`. It sends the sheaf represented by
an LRS-scheme `X` to the points functor of `X`. The comparison is not an input to the native
theory.

The algebraic Zariski site is a dense subsite of LRS-schemes over `Spec R`, so Mathlib's comparison
lemma applies to sheaves with values in `Type (u + 1)`, the universe of the objects of both sites.
For sheaves with values in `Type u`, a sheaf on LRS-schemes is determined on each `X` by its values
on the members of the `u`-small cover of `X` by affine opens, so its sections are `u`-small whenever
its restriction to affines has `u`-small sections, and the equivalence descends to `Type u`.

## Main declarations

* `TauCeti.CommAlgCat.zariskiSheafEquiv`: Zariski sheaves of sets on LRS-schemes over `Spec R` are
  equivalent to algebraic Zariski sheaves of sets, by restriction along `algSpec`.
* `TauCeti.CommAlgCat.zariskiSheafEquiv_yoneda`: the restriction of the sheaf represented by `X` is
  the points functor of `X`.

## References

* P. T. Johnstone, *Sketches of an Elephant*, C2.2, the comparison lemma for dense subsites.
* [The Stacks Project, Tag 020W](https://stacks.math.columbia.edu/tag/020W), the big Zariski site.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

variable (R : Type u) [CommRing R]

/-- Restriction along `algSpec` of Zariski sheaves of sets on LRS-schemes over `Spec R` to
algebraic Zariski sheaves of sets is an equivalence. -/
instance isEquivalence_sheafPushforwardContinuous_algSpec_zariskiTopology :
    ((algSpec (CommRingCat.of R)).sheafPushforwardContinuous (Type u) (zariskiTopology R)
      (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))).IsEquivalence :=
  Functor.isEquivalence_sheafPushforwardContinuous_of_hasCofinalSmallCovers.{u, u + 1} _

/-- **Zariski sheaves on LRS-schemes are Zariski sheaves on affines.** Restriction along `algSpec`
is an equivalence between Zariski sheaves of sets on LRS-schemes over `Spec R` and algebraic
Zariski sheaves of sets on `(CommAlgCat R)ᵒᵖ`. -/
@[expose] noncomputable def zariskiSheafEquiv :
    Sheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) (Type u) ≌
      Sheaf (zariskiTopology R) (Type u) :=
  ((algSpec (CommRingCat.of R)).sheafPushforwardContinuous (Type u) (zariskiTopology R)
    (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))).asEquivalence

/-- The functor of `zariskiSheafEquiv` is restriction along `algSpec`. -/
@[simp]
theorem zariskiSheafEquiv_functor :
    (zariskiSheafEquiv R).functor =
      (algSpec (CommRingCat.of R)).sheafPushforwardContinuous (Type u) (zariskiTopology R)
        (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) :=
  (rfl)

variable {R}

/-- **The points functor is the restriction of the represented sheaf.** Restricting the Zariski
sheaf represented by an LRS-scheme `X` over `Spec R` to affines gives the points functor of `X`. -/
theorem zariskiSheafEquiv_yoneda (X : Over (Spec (CommRingCat.of R))) :
    ((zariskiSheafEquiv R).functor.obj
        ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj X)).obj =
      (pointsFunctor R).obj X :=
  (rfl)

end TauCeti.CommAlgCat
