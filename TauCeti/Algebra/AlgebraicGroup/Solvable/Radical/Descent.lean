/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.HopfBaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Radical.Descent
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Descent
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Isomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent and base change of the solvable radical

The conditions defining a solvable-radical candidate — normality, geometric connectedness,
smoothness and solvability of the geometric points of the represented closed subgroup — are all
reflected by arbitrary field extensions. Consequently, a base-changed Hopf ideal cuts out a
solvable-radical candidate after scalar extension if and only if the original Hopf ideal does.

Together with the isomorphism invariance of the solvable radical $`R(G)` and the inclusion
$`R(G)_K \le R(G_K)`, this makes the defining ideals of the solvable radicals a radical family
({name}`TauCeti.FiniteTypeCommHopfAlgCat.IsRadicalFamily`). The descent theorems for radical
families then give the invariance of the solvable radical along separable algebraic extensions, and
along every extension of a perfect field:

1. Along any field extension $`K / k`, the solvable radical of $`K \otimes_{k} H` descends to a Hopf
   ideal over $`k` if and only if it equals the base change of the solvable radical of $`H`. Along a
   surjective field map every Hopf ideal descends, so the solvable radical commutes with such scalar
   extensions. In particular, passing from an algebraically closed field to its algebraic closure
   introduces no new radical candidates.
2. A $`k`-algebra equivalence $`\varphi : K \simeq_{k} E` of extension fields is a surjective field
   map, so by step 1 and isomorphism invariance of the radical,
   $`\operatorname{mapBaseChangeHopfIdeal}(\varphi)` carries
   $`\operatorname{solvableRadicalDefiningIdeal}(K \otimes_{k} H)` to
   $`\operatorname{solvableRadicalDefiningIdeal}(E \otimes_{k} H)`. Along a Galois extension the
   solvable radical is therefore Galois stable, so it descends, and step 1 identifies the descended
   Hopf ideal with $`\operatorname{solvableRadicalDefiningIdeal}(H)`.
3. For an arbitrary separable algebraic extension $`K / k`, embed $`K` into {name}`SeparableClosure`
   of $`k`, which is Galois over $`k`. After extension to {name}`SeparableClosure` of $`k`, the base
   change to $`K` of the solvable radical over $`k` becomes the solvable radical over
   {name}`SeparableClosure` of $`k`, so by step 1, applied over $`K`, it is the solvable radical
   over $`K`.
4. Over a perfect field $`k`, the same argument applies to every field extension $`K / k`, which may
   be transcendental (not necessarily algebraic), with an algebraic closure $`\Omega` of $`K` in
   place of the separable closure: the automorphisms of the algebraically closed field $`\Omega`
   over the perfect field $`k` fix only $`k`, so the solvable radical over $`\Omega` descends to
   $`k`.

Over a perfect field $`k`, the solvable radical therefore commutes with every field extension; in
particular the base change of the solvable radical over $`k` to {name}`AlgebraicClosure` of $`k` is
the geometric solvable radical. Combining this defining-ideal identity with scalar extension of
normal coinvariants also identifies $`(G / R(G))_K` with $`G_K / R(G_K)` along every separable
algebraic extension $`K / k`. Along an inseparable extension only the inclusion
{name}`TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_baseChange_le` holds in
general. When the two defining ideals are nevertheless known to agree, the comparisons below are the
instances of {name}`TauCeti.FiniteTypeCommHopfAlgCat.quotientBaseChangeIsoOfEq`,
{name}`TauCeti.CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq`,
{name}`CommHopfAlgCat.mapIso_baseChange_quotientClosedSubgroup` and
{name}`TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_eq_augmentation_iff` for that equality.

Candidate descent reuses Borel-candidate descent together with normality descent.

## Main declarations

* {forward}`TauCeti.HopfIdeal.IsSolvableRadicalCandidate.of_baseChange` and
  {forward}`TauCeti.HopfIdeal.IsSolvableRadicalCandidate.baseChange_iff`: descent and
  field-extension invariance of solvable-radical candidates.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.isRadicalFamily_solvableRadicalDefiningIdeal`: the
  defining ideals of the solvable radicals form a radical family.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_solvableRadicalDefiningIdeal`:
  algebra equivalences of extension fields preserve the solvable radical.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.exists_baseChangeHopfIdeal_eq_solvableRadicalDefiningIdeal_iff`:
  the solvable radical after field extension descends to $`k` exactly when it equals the base change
  of the solvable radical over $`k`.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_surjective`:
  the solvable radical commutes with surjective field extensions.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_solvableRadicalDefiningIdeal`: the
  defining ideal of the solvable radical commutes with separable algebraic field extensions.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_perfectField`:
  the defining ideal of the solvable radical commutes with every extension of a perfect field.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalBaseChangeIso`: the induced isomorphism
  $`K \otimes_{k} O(R(G)) \cong O(R(G_K))` of coordinate Hopf algebras.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalCoinvariantsBaseChangeIso`: the induced
  isomorphism $`K \otimes_{k} O(G / R(G)) \cong O(G_K / R(G_K))` of the coordinate Hopf algebras of
  the normal affine quotients.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.mapIso_baseChange_quotientClosedSubgroup_solvableRadicalDefiningIdeal`:
  the corresponding equality of closed subgroup schemes.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Chapter 2 and Proposition 19.1.
* {module -checked}`TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent`: proves the analogous
  statements for the unipotent radical (Milne, Proposition 19.9), whose formal organization this
  file follows; both files apply the descent theorems for radical families of
  {module}`TauCeti.Algebra.AlgebraicGroup.Radical.Descent`.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti

universe u

noncomputable section

namespace HopfIdeal.IsSolvableRadicalCandidate

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- The solvable-radical candidate conditions descend under field extension. -/
theorem of_baseChange
    (hI : IsSolvableRadicalCandidate
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I)) :
    IsSolvableRadicalCandidate H I :=
  (HopfIdeal.IsBorelCandidate.of_baseChange
    (H := H.obj) hI.isBorelCandidate).isSolvableRadicalCandidate_of_isNormal
    (CommHopfAlgCat.isNormal_of_baseChangeHopfIdeal hI.isNormal)

/-- Being a solvable-radical candidate is invariant under field extension. -/
@[simp]
theorem baseChange_iff :
    IsSolvableRadicalCandidate
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) ↔
      IsSolvableRadicalCandidate H I :=
  ⟨of_baseChange, baseChange⟩

end HopfIdeal.IsSolvableRadicalCandidate

namespace FiniteTypeCommHopfAlgCat

/-- The defining ideals of the solvable radicals form a radical family: isomorphisms preserve the
solvable radical, the base change of the solvable radical is contained in the solvable radical of
the base change, and a closed subgroup whose base change is the solvable radical of the base
change is a solvable-radical candidate, hence contained in the solvable radical. -/
theorem isRadicalFamily_solvableRadicalDefiningIdeal :
    IsRadicalFamily fun (F : Type u) [Field F] (H : FiniteTypeCommHopfAlgCat.{u, u} F) ↦
      solvableRadicalDefiningIdeal H where
  comapOfSurjective_eq e := comapOfSurjective_solvableRadicalDefiningIdeal e
  baseChange_le H := solvableRadicalDefiningIdeal_baseChange_le H
  le_of_baseChangeHopfIdeal_eq H J hJ :=
    solvableRadicalDefiningIdeal_le H J <| .of_baseChange <|
      hJ.symm ▸ isSolvableRadicalCandidate_solvableRadicalDefiningIdeal _

section ArbitraryExtension

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

/-- Along any field extension $`K / k`, the solvable radical of $`K \otimes_{k} H` descends to a
Hopf ideal over {lean}`k` if and only if it equals the base change of the solvable radical of
{lean}`H`. -/
theorem exists_baseChangeHopfIdeal_eq_solvableRadicalDefiningIdeal_iff
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (∃ J : HopfIdeal k H,
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) J =
          solvableRadicalDefiningIdeal (baseChange (K := K) H)) ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) (solvableRadicalDefiningIdeal H) =
        solvableRadicalDefiningIdeal (baseChange (K := K) H) :=
  isRadicalFamily_solvableRadicalDefiningIdeal.exists_baseChangeHopfIdeal_eq_iff H

/-- The solvable radical commutes with scalar extension along a surjective map of fields.
This applies, in particular, to algebraic extensions of algebraically closed fields. -/
theorem baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_surjective
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (h : Function.Surjective (algebraMap k K)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (solvableRadicalDefiningIdeal H) =
      solvableRadicalDefiningIdeal (baseChange (K := K) H) :=
  isRadicalFamily_solvableRadicalDefiningIdeal.baseChangeHopfIdeal_eq_of_surjective H h

/-- A {lean}`k`-algebra equivalence between extension fields transports the defining ideal of the
solvable radical to the defining ideal of the solvable radical over the target field. -/
@[simp]
theorem mapBaseChangeHopfIdeal_solvableRadicalDefiningIdeal
    (e : K ≃ₐ[k] E) (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal e
        (solvableRadicalDefiningIdeal (baseChange (K := K) H)) =
      solvableRadicalDefiningIdeal (baseChange (K := E) H) :=
  isRadicalFamily_solvableRadicalDefiningIdeal.mapBaseChangeHopfIdeal_eq e H

end ArbitraryExtension

section Separable

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparable k K]

/-- *Formation of the solvable radical commutes with separable algebraic field extensions.* In
particular, when {lean}`k` is perfect this applies to {lean}`AlgebraicClosure k` / {lean}`k`,
identifying the base change of the solvable radical over {lean}`k` with the geometric solvable
radical. -/
@[simp]
theorem baseChangeHopfIdeal_solvableRadicalDefiningIdeal
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (solvableRadicalDefiningIdeal H) =
      solvableRadicalDefiningIdeal (baseChange (K := K) H) :=
  isRadicalFamily_solvableRadicalDefiningIdeal.baseChangeHopfIdeal_eq H

/-- Along a separable algebraic field extension, triviality of the solvable radical is preserved
and reflected by base change. -/
@[simp]
theorem solvableRadicalDefiningIdeal_baseChange_eq_augmentation_iff
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    solvableRadicalDefiningIdeal (baseChange (K := K) H) =
        HopfIdeal.augmentation K (baseChange (K := K) H) ↔
      solvableRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  rw [← baseChangeHopfIdeal_solvableRadicalDefiningIdeal,
    CommHopfAlgCat.baseChangeHopfIdeal_eq_augmentation_iff]

/-- *Base-change comparison for the solvable radical* along a separable algebraic field
extension $`K / k`: the scalar extension of the coordinate Hopf algebra of $`R(G)` is canonically
isomorphic to the coordinate Hopf algebra of $`R(G_K)`. -/
def solvableRadicalBaseChangeIso (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    baseChange (K := K) (solvableRadical H) ≅ solvableRadical (baseChange (K := K) H) :=
  quotientBaseChangeIsoOfEq _ _ (baseChangeHopfIdeal_solvableRadicalDefiningIdeal H)

/-- The solvable-radical base-change isomorphism commutes with the coordinate quotient maps. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_solvableRadicalCoordinateMap_comp_solvableRadicalBaseChangeIso_hom
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    baseChangeMap (K := K) (solvableRadicalCoordinateMap H) ≫
        (solvableRadicalBaseChangeIso (K := K) H).hom =
      solvableRadicalCoordinateMap (baseChange (K := K) H) := by
  simp only [solvableRadicalBaseChangeIso, solvableRadicalCoordinateMap_def,
    baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfEq_hom]

/-- The inverse solvable-radical base-change isomorphism commutes with the coordinate quotient
maps. -/
@[reassoc (attr := simp)]
theorem solvableRadicalCoordinateMap_comp_solvableRadicalBaseChangeIso_inv
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    solvableRadicalCoordinateMap (baseChange (K := K) H) ≫
        (solvableRadicalBaseChangeIso (K := K) H).inv =
      baseChangeMap (K := K) (solvableRadicalCoordinateMap H) := by
  simp only [solvableRadicalBaseChangeIso, solvableRadicalCoordinateMap_def,
    mkQuotient_comp_quotientBaseChangeIsoOfEq_inv]

/-- *Base-change comparison for the normal affine quotient by the solvable radical* along a
separable algebraic field extension $`K / k`: the scalar extension of the coinvariant coordinate
Hopf algebra of $`G / R(G)` is canonically isomorphic to that of $`G_K / R(G_K)`.
No smoothness or geometric-reducedness hypothesis on $`G` is required. -/
def solvableRadicalCoinvariantsBaseChangeIso (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChange (K := K)
        (CommHopfAlgCat.coinvariants (isNormal_solvableRadicalDefiningIdeal H)) ≅
      CommHopfAlgCat.coinvariants
        (isNormal_solvableRadicalDefiningIdeal (baseChange (K := K) H)) :=
  CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq _ _
    (baseChangeHopfIdeal_solvableRadicalDefiningIdeal H)

/-- The base-change comparison for $`G / R(G)` commutes with the quotient coordinate
inclusions. -/
@[reassoc (attr := simp)]
theorem solvableRadicalCoinvariantsBaseChangeIso_hom_comp_coinvariantsι
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (solvableRadicalCoinvariantsBaseChangeIso (K := K) H).hom ≫
        CommHopfAlgCat.coinvariantsι
          (isNormal_solvableRadicalDefiningIdeal (baseChange (K := K) H)) =
      CommHopfAlgCat.baseChangeMap (K := K)
        (CommHopfAlgCat.coinvariantsι (isNormal_solvableRadicalDefiningIdeal H)) :=
  CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq_hom_comp_coinvariantsι _ _ _

/-- The inverse base-change comparison for $`G / R(G)` commutes with the quotient coordinate
inclusions. -/
@[reassoc (attr := simp)]
theorem solvableRadicalCoinvariantsBaseChangeIso_inv_comp_baseChangeMap
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (solvableRadicalCoinvariantsBaseChangeIso (K := K) H).inv ≫
        CommHopfAlgCat.baseChangeMap (K := K)
          (CommHopfAlgCat.coinvariantsι (isNormal_solvableRadicalDefiningIdeal H)) =
      CommHopfAlgCat.coinvariantsι
        (isNormal_solvableRadicalDefiningIdeal (baseChange (K := K) H)) :=
  CommHopfAlgCat.coinvariantsBaseChangeIsoOfEq_inv_comp_baseChangeMap _ _ _

/-- *Scheme-level base change of the solvable radical.* Along a separable algebraic field extension
$`K / k`, the base change of the closed subgroup scheme $`R(G) \le G` along
$`\operatorname{Spec} K \longrightarrow \operatorname{Spec} k` agrees, under
{name (full := TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso)}`hopfSpecBaseChangeGrpIso`,
with $`R(G_K) \le G_K`. -/
theorem mapIso_baseChange_quotientClosedSubgroup_solvableRadicalDefiningIdeal
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    ClosedSubgroupScheme.mapIso (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := K) H.obj)
        ((CommHopfAlgCat.quotientClosedSubgroup H.obj (solvableRadicalDefiningIdeal H)).baseChange
          (Spec.map (CommRingCat.ofHom (algebraMap k K)))) =
      CommHopfAlgCat.quotientClosedSubgroup (CommHopfAlgCat.baseChange (K := K) H.obj)
        (solvableRadicalDefiningIdeal (baseChange (K := K) H)) := by
  rw [_root_.CommHopfAlgCat.mapIso_baseChange_quotientClosedSubgroup,
    baseChangeHopfIdeal_solvableRadicalDefiningIdeal]

end Separable

section PerfectField

variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]

/-- *Formation of the solvable radical commutes with every extension of a perfect field.* The
extension $`K / k` may be transcendental (not necessarily algebraic). Over an imperfect ground
field this holds along separable algebraic extensions
({name}`baseChangeHopfIdeal_solvableRadicalDefiningIdeal`), and only the inclusion
{name}`solvableRadicalDefiningIdeal_baseChange_le` holds in general. -/
@[simp]
theorem baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_perfectField
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (solvableRadicalDefiningIdeal H) =
      solvableRadicalDefiningIdeal (baseChange (K := K) H) :=
  isRadicalFamily_solvableRadicalDefiningIdeal.baseChangeHopfIdeal_eq_of_perfectField H

/-- Over a perfect field, triviality of the solvable radical is preserved and reflected by every
field extension. -/
@[simp]
theorem solvableRadicalDefiningIdeal_baseChange_eq_augmentation_iff_of_perfectField
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    solvableRadicalDefiningIdeal (baseChange (K := K) H) =
        HopfIdeal.augmentation K (baseChange (K := K) H) ↔
      solvableRadicalDefiningIdeal H = HopfIdeal.augmentation k H :=
  isRadicalFamily_solvableRadicalDefiningIdeal.baseChange_eq_augmentation_iff_of_perfectField
    H

end PerfectField

end FiniteTypeCommHopfAlgCat

end

end TauCeti
