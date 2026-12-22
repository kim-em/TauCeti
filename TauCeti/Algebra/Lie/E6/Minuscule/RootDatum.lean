/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.E6.Minuscule.GroupScheme
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import scripts.DocRoles

set_option doc.verso true

/-!
# Torus characters of the type E6 minuscule carrier in its named root datum

{name}`TauCeti.E6Minuscule.groupScheme` is the full-weight Chevalley carrier obtained from the
twenty-seven-dimensional minuscule representation of the type-$`E_6` Serre presentation. Its
numbered raising and lowering subgroups and its rank-six split weight torus are explicit, and
their conjugation equation is stated in terms of the corresponding row of {lean}`CartanMatrix.E 6`.

This file identifies that table with the uniform simply connected root datum used by downstream
consumers. For a validity proof $`ht` of {forward}`TauCeti.DynkinType.E6.Valid`, the root character
of the $`i`-th raising subgroup is

```
(E6.simplyConnectedRootDatum ht).root (E6.simpleIndex ht i),
```

and the character of the matching lowering subgroup is its negative. Rewriting the carrier's
conjugation equation by these identifications gives the two torus conjugation equations against
the named positive and negative simple roots.

The distinction from the equations already in {module}`TauCeti.Algebra.Lie.E6.Minuscule.GroupScheme`
is the dispatcher in the target:
{name (full := TauCeti.DynkinType.simplyConnectedRootDatum)}`DynkinType.simplyConnectedRootDatum` is
the root datum reached from a validated Lie-type index, whereas the carrier was constructed directly
from the concrete tables {name}`TauCeti.DynkinType.e6Root` and
{name}`TauCeti.DynkinType.e6SimpleIndex`. These results certify that the two routes use the same
Bourbaki numbering and the same character lattice.

This file does not assert reductivity, maximality of the weight torus, existence of all root
subgroups, or an identification of the carrier with an independently defined algebraic group.
It packages only the torus-character compatibility that the explicit construction already proves.

## Main results

* {forward}`TauCeti.E6Minuscule.rootGeneratorWeight_inl_eq_root_simpleIndex`: the raising-subgroup
  character is the corresponding simple root of the uniform simply connected datum.
* {forward}`TauCeti.E6Minuscule.rootGeneratorWeight_inr_eq_neg_root_simpleIndex`: the
  lowering-subgroup character is the negative of that simple root.
* {forward}`TauCeti.E6Minuscule.weightTorus_conj_rootSubgroup_root_simpleIndex` and
  {forward}`TauCeti.E6Minuscule.weightTorus_conj_rootSubgroup_neg_root_simpleIndex`: the positive
  and negative simple-root torus conjugation equations.

## References

* R. W. Carter, _Simple Groups of Lie Type_, Sections 4.4 and 7.1.
* J. E. Humphreys, _Linear Algebraic Groups_, Sections 26--27.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate V.

The root-identification proofs and torus-conjugation wrapper patterns are adapted from
{module -checked}`TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.RootDatum`, added in
[TauCetiProject/TauCeti#5198](https://github.com/TauCetiProject/TauCeti/pull/5198), and
{module -checked}`TauCeti.Algebra.Lie.Symplectic.StandardCarrier.RootDatum`, developed in
[TauCetiProject/TauCeti#5203](https://github.com/TauCetiProject/TauCeti/pull/5203).
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti.E6Minuscule

open TauCeti.E6

open DynkinType

/-! ## The numbered subgroups sit at the named simple roots -/

/-- *The {lean}`i`-th raising subgroup sits at the {lean}`i`-th simple root of the uniform
type-$`E_6` datum.* Its character for the action of the carrier's split weight torus is the root
selected by the uniform Bourbaki simple-root index. -/
theorem rootGeneratorWeight_inl_eq_root_simpleIndex (ht : E6.Valid) (i : Fin 6) :
    rootGeneratorWeight (.inl i) =
      (E6.simplyConnectedRootDatum ht).root (E6.simpleIndex ht i) := by
  -- The dependent root index blocks rewriting the dispatcher equation directly, so both sides
  -- are identified with the Cartan-matrix row through the carrier's concrete-table lemma.
  refine Eq.trans ?_ (root_simpleIndex E6 ht i).symm
  rw [cartanMatrix_E6, rootGeneratorWeight_inl_eq_e6Root_e6SimpleIndex, root_e6SimpleIndex]

/-- *The {lean}`i`-th lowering subgroup sits at the negative of the {lean}`i`-th simple root of the
uniform type-$`E_6` datum.* -/
theorem rootGeneratorWeight_inr_eq_neg_root_simpleIndex (ht : E6.Valid) (i : Fin 6) :
    rootGeneratorWeight (.inr i) =
      -(E6.simplyConnectedRootDatum ht).root (E6.simpleIndex ht i) :=
  (rootGeneratorWeight_inr_eq_neg_e6Root_e6SimpleIndex i).trans
    (congrArg Neg.neg ((rootGeneratorWeight_inl_eq_e6Root_e6SimpleIndex i).symm.trans
      (rootGeneratorWeight_inl_eq_root_simpleIndex ht i)))

/-! ## Torus conjugation equations against the named simple roots -/

/-- *The torus conjugation equation at a named positive simple root.* A point of the split weight
torus conjugates the raising-subgroup element of parameter {lean}`u` at node {lean}`i` to the same
subgroup with parameter $`\alpha_i(s)u`, where $`\alpha_i` is the corresponding root of the uniform
simply connected type-$`E_6` datum. -/
theorem weightTorus_conj_rootSubgroup_root_simpleIndex (ht : E6.Valid) (i : Fin 6)
    (A : Type) [CommRing A]
    (s : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (SplitTorus.groupScheme ℤ (Fin 6)).X)
    (u : A) :
    (s ≫ weightTorus.hom.hom) *
        ((AdditiveGroup.groupSchemePointMulEquiv A)
            ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
              (Multiplicative.ofAdd u)) ≫ (rootSubgroup (.inl i)).hom.hom) *
        (s ≫ weightTorus.hom.hom)⁻¹ =
      (AdditiveGroup.schemePointsMulEquiv A).symm
          (Multiplicative.ofAdd
            ((TauCeti.torusCharacter
                (SplitTorus.schemePointsMulEquiv (R := ℤ) (A := A) s)
                ((E6.simplyConnectedRootDatum ht).root (E6.simpleIndex ht i)) : A) * u)) ≫
        (rootSubgroup (.inl i)).hom.hom := by
  rw [← rootGeneratorWeight_inl_eq_root_simpleIndex]
  exact weightTorus_conj_rootSubgroup (.inl i) A s u

/-- *The torus conjugation equation at a named negative simple root.* A point of the split weight
torus conjugates the lowering-subgroup element of parameter {lean}`u` at node {lean}`i` to the same
subgroup with parameter $`(-\alpha_i)(s)u`. -/
theorem weightTorus_conj_rootSubgroup_neg_root_simpleIndex (ht : E6.Valid) (i : Fin 6)
    (A : Type) [CommRing A]
    (s : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (SplitTorus.groupScheme ℤ (Fin 6)).X)
    (u : A) :
    (s ≫ weightTorus.hom.hom) *
        ((AdditiveGroup.groupSchemePointMulEquiv A)
            ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm
              (Multiplicative.ofAdd u)) ≫ (rootSubgroup (.inr i)).hom.hom) *
        (s ≫ weightTorus.hom.hom)⁻¹ =
      (AdditiveGroup.schemePointsMulEquiv A).symm
          (Multiplicative.ofAdd
            ((TauCeti.torusCharacter
                (SplitTorus.schemePointsMulEquiv (R := ℤ) (A := A) s)
                (-(E6.simplyConnectedRootDatum ht).root (E6.simpleIndex ht i)) : A) * u)) ≫
        (rootSubgroup (.inr i)).hom.hom := by
  rw [← rootGeneratorWeight_inr_eq_neg_root_simpleIndex]
  exact weightTorus_conj_rootSubgroup (.inr i) A s u

end TauCeti.E6Minuscule
