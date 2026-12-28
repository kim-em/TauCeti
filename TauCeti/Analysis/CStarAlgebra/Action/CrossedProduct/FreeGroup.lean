/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Discrete
public import TauCeti.Analysis.CStarAlgebra.UniversalUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The full group C⋆-algebra of a free group

The universal unital C⋆-algebra {name}`TauCeti.UniversalUnitaryCStarAlgebra` of $`\iota`, on
unitary generators indexed by $`\iota`, is the full group C⋆-algebra $`C^*(F_\iota)` of the free
group $`F_\iota` (the {name}`FreeGroup` on $`\iota`), that is, the full crossed product of the
trivial action of the discrete group $`F_\iota` on $`\mathbb{C}` with counting measure. For
$`\iota = \mathbb{N}` this identifies $`C^*(F_\infty)` with the full C⋆-algebra of the free group
on countably many generators.

The two universal properties induce the inverse maps. The generators of
{name}`TauCeti.UniversalUnitaryCStarAlgebra` of $`\iota` determine the unital ⋆-homomorphism
sending the generator $`i` to the canonical unitary
{name}`TauCeti.CStarAction.FullCrossedProduct.groupUnitary`
of {name}`FreeGroup.of` $`i` in $`C^*(F_\iota)` ({name}`TauCeti.UniversalUnitaryCStarAlgebra.lift`).
In the other direction, the free group homomorphism extending the generators is a unitary
representation of $`F_\iota` in {name}`TauCeti.UniversalUnitaryCStarAlgebra` of $`\iota`, which
integrates to $`C^*(F_\iota)`:
{name}`TauCeti.CStarAction.FullCrossedProduct.liftUnitary`
Both composites fix the generators, so they are the identities.

The discrete topology and the Borel σ-algebra on the {name}`FreeGroup` on $`\iota` are taken as
instance arguments, since Mathlib puts no topology on free groups.

## Main definitions

* {forward}`TauCeti.UniversalUnitaryCStarAlgebra.equivFullCrossedProduct`: the ⋆-isomorphism
  between the universal unital C⋆-algebra on unitary generators indexed by $`\iota` and the full
  group C⋆-algebra of the {name}`FreeGroup` on $`\iota`, sending each generator to the canonical
  unitary of the corresponding basis element.

## References

* B. Blackadar, _Operator Algebras_, II.8.3.1–II.8.3.2.
* K. R. Davidson, _C⋆-Algebras by Example_, Chapter VII.
-/

public section

noncomputable section

open MeasureTheory TauCeti.CStarAction TauCeti.CStarAction.FullCrossedProduct

namespace TauCeti.UniversalUnitaryCStarAlgebra

variable (ι : Type*) [TopologicalSpace (FreeGroup ι)] [DiscreteTopology (FreeGroup ι)]
  [MeasurableSpace (FreeGroup ι)] [BorelSpace (FreeGroup ι)]

/-- *The universal unital C⋆-algebra on unitary generators indexed by {lean}`ι` is the full group
C⋆-algebra of the free group on {lean}`ι`*: the generator $`i` corresponds to the canonical unitary
{name}`groupUnitary` of {name}`FreeGroup.of` $`i`. For $`\iota = \mathbb{N}` this is
$`C\cdot(F_{\infty})`. The map and its inverse are given by the two universal properties
({forward}`toStarAlgHom_equivFullCrossedProduct` and
{forward}`toStarAlgHom_equivFullCrossedProduct_symm`). -/
def equivFullCrossedProduct :
    UniversalUnitaryCStarAlgebra ι ≃⋆ₐ[ℂ]
      FullCrossedProduct (trivial : CStarAction (FreeGroup ι) ℂ) Measure.count :=
  StarAlgEquiv.ofStarAlgHom
    (lift ι _ fun i => groupUnitary (trivial : CStarAction (FreeGroup ι) ℂ) (FreeGroup.of i))
    (liftUnitary _ _ (FreeGroup.lift (generator ι)))
    (hom_ext fun i => by simp)
    ((liftUnitary _ _).symm.injective <| FreeGroup.ext_hom _ _ fun i => Subtype.ext (by simp))

/-- The ⋆-isomorphism {name}`equivFullCrossedProduct` is the unital ⋆-homomorphism given by the
universal property of {lean}`UniversalUnitaryCStarAlgebra ι` on the canonical unitaries of the basis
elements. -/
theorem toStarAlgHom_equivFullCrossedProduct :
    (equivFullCrossedProduct ι).toStarAlgHom =
      lift ι _ fun i => groupUnitary (trivial : CStarAction (FreeGroup ι) ℂ) (FreeGroup.of i) :=
  (rfl)

/-- The inverse of {name}`equivFullCrossedProduct` is the unital ⋆-homomorphism given by the
universal property of the full group C⋆-algebra on the free group homomorphism extending the
generators. -/
theorem toStarAlgHom_equivFullCrossedProduct_symm :
    (equivFullCrossedProduct ι).symm.toStarAlgHom =
      liftUnitary _ _ (FreeGroup.lift (generator ι)) :=
  (rfl)

variable {ι}

/-- {name}`equivFullCrossedProduct` sends the generator {lean}`i` to the canonical unitary of the
basis element {lean}`FreeGroup.of i`. -/
@[simp]
theorem equivFullCrossedProduct_generator (i : ι) :
    equivFullCrossedProduct ι (generator ι i) =
      groupUnitary (trivial : CStarAction (FreeGroup ι) ℂ) (FreeGroup.of i) :=
  lift_generator _ i

/-- The inverse of {name}`equivFullCrossedProduct` sends the canonical unitary of a free group
element {lean}`w` to the word in the generators that {lean}`w` represents. -/
@[simp]
theorem equivFullCrossedProduct_symm_groupUnitary (w : FreeGroup ι) :
    (equivFullCrossedProduct ι).symm (groupUnitary (trivial : CStarAction (FreeGroup ι) ℂ) w) =
      FreeGroup.lift (generator ι) w :=
  liftUnitary_groupUnitary _ w

end TauCeti.UniversalUnitaryCStarAlgebra
