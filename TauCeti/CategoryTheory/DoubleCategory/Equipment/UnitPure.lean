/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Inclusion
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.FromEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.UnitPure
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit-purity in terms of companions and conjoints

A pseudo double category $`D` is _unit-pure_ when the unit functor $`\operatorname{unit}(D)` is full
(see {name}`TauCeti.full_unit_iff`). Through the sliding bijections
$`\operatorname{Cell}(\operatorname{looseId}(a), \operatorname{looseId}(b), f, g) \simeq (g_! \longrightarrow f_!) \simeq (f^* \longrightarrow g^*)`
of {name}`TauCeti.TightBicat.companionMap₂Equiv` and {name}`TauCeti.TightBicat.conjointMap₂Equiv`,
unit-purity says equivalently that a globular cell between companions, or between conjoints, of
parallel tight arrows exists only when the two arrows are equal, and is then unique
({forward}`TauCeti.full_unit_iff_companion`, {forward}`TauCeti.full_unit_iff_conjoint`). In
particular, in a unit-pure equipment $`f_! \cong g_!` forces $`f = g`, and every globular cell
between two companions or two conjoints of the same tight arrow is the canonical comparison
({forward}`TauCeti.globular_companion_eq_uniqueUpToIso_hom`,
{forward}`TauCeti.globular_conjoint_eq_uniqueUpToIso_hom`); so every globular endomorphism of a
companion or conjoint is the identity. A flat equipment is unit-pure iff a globular cell
$`f_! \longrightarrow g_!` forces $`f = g` ({forward}`TauCeti.full_unit_iff_of_isFlat_companion`).

In a unit-pure double category every inclusion is a monomorphism and every cover is an epimorphism
of the tight category ({forward}`TauCeti.mono_of_isInclusion`, {forward}`TauCeti.epi_of_isCover`):
if $`u \gg f = v \gg f`, the unit cell of $`u \gg f` factors through the cartesian unit cell of $`f`
as a cell between loose identities with frames $`u` and $`v`.

## Main declarations

* {forward}`TauCeti.full_unit_iff_companion`, {forward}`TauCeti.full_unit_iff_conjoint`: unit-purity
  in terms of globular cells between companions or between conjoints.
* {forward}`TauCeti.full_unit_iff_of_isFlat_companion`: unit-purity of a flat equipment in terms of
  globular cells between companions.
* {forward}`TauCeti.mono_of_isInclusion`, {forward}`TauCeti.epi_of_isCover`.

## References

* E. Aleiferi, _Cartesian double categories with an emphasis on characterizing spans_, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 4.3.7 and Remark 4.3.8.
* M. Lambert, _Double categories of relations_, Theory and Applications of Categories *38*
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Definition 4.3 and Lemma 4.6.
* K. Hoshino and H. Nasu, _Double categories of relations relative to factorisation systems_,
  Applied Categorical Structures *33* (2025), no. 2
  ([arXiv:2310.19428v3](https://arxiv.org/abs/2310.19428v3)), Definition 4.1.1 and Lemma 4.1.4
  (arXiv numbering).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Companions and conjoints -/

section CompanionConjoint

open TightBicat

section Full

variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category, a globular cell $`f_! \longrightarrow g_!` between
companions of parallel tight arrows forces $`f = g`. -/
theorem eq_of_globular_companion {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g)
    (φ : Globular F.loose G.loose) : f = g :=
  (eq_of_cell_looseId ((companionMap₂Equiv F G).symm φ)).symm

/-- In a unit-pure pseudo double category there is at most one globular cell between companions
of parallel tight arrows. -/
instance subsingleton_globular_companion {a b : D} {f g : a ⟶ b} (F : Companion f)
    (G : Companion g) : Subsingleton (Globular F.loose G.loose) :=
  (companionMap₂Equiv F G).symm.injective.subsingleton

/-- In a unit-pure pseudo double category every globular endomorphism of a companion is the
identity. -/
theorem globular_companion_eq_cellId {a b : D} {f : a ⟶ b} (F : Companion f)
    (φ : Globular F.loose F.loose) : φ = cellId F.loose :=
  Subsingleton.elim _ _

/-- In a unit-pure pseudo double category, every globular cell between two companions of the same
tight arrow is their canonical comparison. -/
theorem globular_companion_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (F G : Companion f)
    (φ : Globular F.loose G.loose) : φ = (F.uniqueUpToIso G).hom :=
  Subsingleton.elim _ _

/-- In a unit-pure pseudo double category, a globular cell $`f^* \longrightarrow g^*` between
conjoints of parallel tight arrows forces $`f = g`. -/
theorem eq_of_globular_conjoint {a b : D} {f g : a ⟶ b} (F' : Conjoint f) (G' : Conjoint g)
    (φ : Globular F'.loose G'.loose) : f = g :=
  eq_of_cell_looseId ((conjointMap₂Equiv G' F').symm φ)

/-- In a unit-pure pseudo double category there is at most one globular cell between conjoints
of parallel tight arrows. -/
instance subsingleton_globular_conjoint {a b : D} {f g : a ⟶ b} (F' : Conjoint f)
    (G' : Conjoint g) : Subsingleton (Globular F'.loose G'.loose) :=
  (conjointMap₂Equiv G' F').symm.injective.subsingleton

/-- In a unit-pure pseudo double category every globular endomorphism of a conjoint is the
identity. -/
theorem globular_conjoint_eq_cellId {a b : D} {f : a ⟶ b} (F' : Conjoint f)
    (φ : Globular F'.loose F'.loose) : φ = cellId F'.loose :=
  Subsingleton.elim _ _

/-- In a unit-pure pseudo double category, every globular cell between two conjoints of the same
tight arrow is their canonical comparison. -/
theorem globular_conjoint_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (F' G' : Conjoint f)
    (φ : Globular F'.loose G'.loose) : φ = (F'.uniqueUpToIso G').hom :=
  Subsingleton.elim _ _

end Full

/-- A pseudo double category with companions is unit-pure iff a globular cell between companions
of parallel tight arrows $`f` and $`g` exists only when $`f = g`, and is then unique. -/
theorem full_unit_iff_companion [HasCompanions D] :
    (PseudoDoubleCategory.unit D).Full ↔
      ∀ {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g),
        (Globular F.loose G.loose → f = g) ∧ Subsingleton (Globular F.loose G.loose) := by
  refine ⟨fun _ _ _ _ _ F G => ⟨eq_of_globular_companion F G, inferInstance⟩, fun h => ?_⟩
  refine full_unit_iff.mpr ⟨fun {_ _ f g} α => ?_, fun {_ _ f} α => ?_⟩
  · exact ((h (Companion.choose g) (Companion.choose f)).1
      (companionMap₂Equiv (Companion.choose g) (Companion.choose f) α)).symm
  · have := (h (Companion.choose f) (Companion.choose f)).2
    exact (companionMap₂Equiv (Companion.choose f) (Companion.choose f)).injective
      (Subsingleton.elim _ _)

/-- A pseudo double category with conjoints is unit-pure iff a globular cell between conjoints
of parallel tight arrows $`f` and $`g` exists only when $`f = g`, and is then unique. -/
theorem full_unit_iff_conjoint [HasConjoints D] :
    (PseudoDoubleCategory.unit D).Full ↔
      ∀ {a b : D} {f g : a ⟶ b} (F' : Conjoint f) (G' : Conjoint g),
        (Globular F'.loose G'.loose → f = g) ∧ Subsingleton (Globular F'.loose G'.loose) := by
  refine ⟨fun _ _ _ _ _ F' G' => ⟨eq_of_globular_conjoint F' G', inferInstance⟩, fun h => ?_⟩
  refine full_unit_iff.mpr ⟨fun {_ _ f g} α => ?_, fun {_ _ f} α => ?_⟩
  · exact (h (Conjoint.choose f) (Conjoint.choose g)).1
      (conjointMap₂Equiv (Conjoint.choose g) (Conjoint.choose f) α)
  · have := (h (Conjoint.choose f) (Conjoint.choose f)).2
    exact (conjointMap₂Equiv (Conjoint.choose f) (Conjoint.choose f)).injective
      (Subsingleton.elim _ _)

/-- A flat pseudo double category with companions is unit-pure iff a globular cell
$`f_! \longrightarrow g_!` between companions of parallel tight arrows exists only when $`f = g`. -/
theorem full_unit_iff_of_isFlat_companion [IsFlat D] [HasCompanions D] :
    (PseudoDoubleCategory.unit D).Full ↔
      ∀ {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g),
        Globular F.loose G.loose → f = g := by
  refine ⟨fun _ _ _ _ _ F G => eq_of_globular_companion F G, fun h => ?_⟩
  refine full_unit_iff_of_isFlat.mpr fun {_ _ f g} α => ?_
  exact (h (Companion.choose g) (Companion.choose f)
    (companionMap₂Equiv (Companion.choose g) (Companion.choose f) α)).symm

end CompanionConjoint

/-! ### Inclusions and covers -/

section InclusionCover

variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category every inclusion is a monomorphism of the tight
category. -/
instance mono_of_isInclusion {a b : D} (f : a ⟶ b) [IsInclusion f] : Mono f where
  right_cancellation u _ huv :=
    eq_of_cell_looseId (IsCartesianCell.lift (unitCell f) (unitCell (u ≫ f)) rfl huv.symm)

/-- In a unit-pure pseudo double category every cover is an epimorphism of the tight
category. -/
instance epi_of_isCover {a b : D} (f : a ⟶ b) [IsCover f] : Epi f where
  left_cancellation u _ huv :=
    eq_of_cell_looseId (IsOpcartesianCell.desc (unitCell f) (unitCell (f ≫ u)) rfl huv.symm)

end InclusionCover

end TauCeti
