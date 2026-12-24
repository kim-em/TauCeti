/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Thin
public import Mathlib.Order.Defs.PartialOrder
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat pseudo double categories

A pseudo double category is _flat_ ({forward}`TauCeti.IsFlat`) when every type
$`\operatorname{Cell}(m, n, f, g)` is a subsingleton, i.e., there is at most one cell with any given
boundary.

In a flat pseudo double category:
* all coherence and functoriality axioms of {name}`TauCeti.PseudoDoubleCategory` hold automatically
  from {name}`TauCeti.PseudoDoubleCategoryStruct` ({forward}`TauCeti.PseudoDoubleCategory.ofFlat`);
* $`\operatorname{CellIso}(m, n, e_1, e_2)` and $`\operatorname{GlobularIso}(m, n)` are
  subsingletons, and a cell over tight isomorphisms is invertible iff a cell with the inverse frames
  exists;
* each globular hom-category {name}`TauCeti.LooseHom` of $`a` and $`b` (hence each hom-category of
  {forward_lean}`TauCeti.LooseBicat D`) is thin, and carries a scoped preorder
  $`m \le n \iff \operatorname{Nonempty}(\operatorname{Globular}(m, n))` respecting loose
  composition, with isomorphisms characterized by mutual comparability.

## References

* M. Shulman, _Framed bicategories and monoidal fibrations_, Theory and Applications of Categories
  *20* (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
* M. Lambert, _Double categories of relations_, Theory and Applications of Categories *38*
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)), §2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A pseudo double category is _flat_ when there is at most one cell for every boundary
$`(m, n, f, g)`. -/
class IsFlat (D : Type u) [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D] : Prop where
  /-- Every cell type is a subsingleton. -/
  subsingleton_cell : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d},
    Subsingleton (Cell m n f g)

instance IsFlat.instSubsingletonCell [IsFlat D] {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} :
    Subsingleton (Cell m n f g) :=
  IsFlat.subsingleton_cell

/-- A pseudo double category structure is flat iff every cell type is a subsingleton. -/
theorem isFlat_iff :
    IsFlat D ↔
      ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d},
        Subsingleton (Cell m n f g) :=
  ⟨fun h => h.subsingleton_cell, fun h => ⟨h⟩⟩

/-- Every flat {name}`PseudoDoubleCategoryStruct` satisfies all axioms of
{name}`PseudoDoubleCategory`. -/
-- Exposed so `toPseudoDoubleCategoryStruct` remains definitionally transparent for concrete flat
-- double categories.
@[expose, instance_reducible]
def PseudoDoubleCategory.ofFlat (D : Type u) [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] [IsFlat D] :
    PseudoDoubleCategory.{u, v, w, x} D where
  id_vcomp _ := Subsingleton.elim _ _
  vcomp_id _ := Subsingleton.elim _ _
  vcomp_assoc _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  unitCell_id _ := Subsingleton.elim _ _
  unitCell_comp _ _ _ := Subsingleton.elim _ _
  hcomp_cellId _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ _ _ _ := Subsingleton.elim _ _
  leftUnitor_vcomp_inv _ := Subsingleton.elim _ _
  leftUnitorInv_vcomp _ := Subsingleton.elim _ _
  rightUnitor_vcomp_inv _ := Subsingleton.elim _ _
  rightUnitorInv_vcomp _ := Subsingleton.elim _ _
  associator_vcomp_inv _ _ _ := Subsingleton.elim _ _
  associatorInv_vcomp _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

instance IsFlat.instSubsingletonCellIso [IsFlat D] {a b c d : D}
    {m : Loose a b} {n : Loose c d} {e₁ : a ≅ c} {e₂ : b ≅ d} :
    Subsingleton (CellIso m n e₁ e₂) :=
  ⟨fun _ _ => CellIso.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- In a flat pseudo double category, any cell together with a cell over the inverse frames forms
an invertible cell {name}`CellIso`. -/
def CellIso.ofFlat [IsFlat D] {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (hom : Cell m n e₁.hom e₂.hom) (inv : Cell n m e₁.inv e₂.inv) :
    CellIso m n e₁ e₂ where
  hom := hom
  inv := inv
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

@[simp]
theorem CellIso.ofFlat_hom [IsFlat D] {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (hom : Cell m n e₁.hom e₂.hom) (inv : Cell n m e₁.inv e₂.inv) :
    (CellIso.ofFlat hom inv).hom = hom := (rfl)

@[simp]
theorem CellIso.ofFlat_inv [IsFlat D] {a b c d : D} {m : Loose a b} {n : Loose c d}
    {e₁ : a ≅ c} {e₂ : b ≅ d} (hom : Cell m n e₁.hom e₂.hom) (inv : Cell n m e₁.inv e₂.inv) :
    (CellIso.ofFlat hom inv).inv = inv := (rfl)

/-- In a flat pseudo double category, a cell over invertible frames is invertible iff a cell with
the inverse frames exists. -/
theorem isIsoCell_iff_nonempty_inv [IsFlat D] {a b c d : D} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} [IsIso f] [IsIso g] (α : Cell m n f g) :
    IsIsoCell α ↔ Nonempty (Cell n m (inv f) (inv g)) :=
  ⟨fun ⟨⟨β, _⟩⟩ => ⟨β⟩, fun ⟨β⟩ => ⟨⟨β, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

end Struct

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

instance IsFlat.instIsThinLooseHom [IsFlat D] {a b : D} : Quiver.IsThin (LooseHom a b) :=
  fun _ _ => IsFlat.instSubsingletonCell

instance IsFlat.instIsThinLooseBicatHom [IsFlat D] {a b : LooseBicat D} :
    Quiver.IsThin (a ⟶ b) :=
  IsFlat.instIsThinLooseHom (a := a.obj) (b := b.obj)

namespace IsFlat

/-- The preorder on {lean}`LooseHom a b` given by the existence of a globular cell from $`m` to
$`n`. Scoped so it does not interfere with existing preorders on underlying loose-arrow types. -/
@[implicit_reducible]
scoped instance preorderLooseHom {a b : D} : Preorder (LooseHom a b) where
  le m n := Nonempty (Globular m n)
  le_refl m := ⟨Globular.id m⟩
  le_trans _ _ _ := fun ⟨α⟩ ⟨β⟩ => ⟨Globular.comp α β⟩

/-- By definition of the scoped preorder on {lean}`LooseHom a b`, $`m \le n` iff
{lean}`Globular m n` is nonempty. -/
theorem le_iff_nonempty_globular {a b : D} {m n : LooseHom a b} :
    m ≤ n ↔ Nonempty (Globular m n) :=
  Iff.rfl

/-- By definition of the scoped preorder on {lean}`LooseHom a b`, $`m \le n` iff
$`m \longrightarrow n` is nonempty. -/
theorem le_iff_nonempty_hom {a b : D} {m n : LooseHom a b} :
    m ≤ n ↔ Nonempty (m ⟶ n) :=
  Iff.rfl

/-- Loose composition preserves the scoped preorder on globular hom-categories. -/
theorem looseComp_mono {a b c : D} {m₁ m₂ : LooseHom a b} {n₁ n₂ : LooseHom b c}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    @LE.le (LooseHom a c) _ (m₁ ⊙ n₁) (m₂ ⊙ n₂) := by
  rcases hm with ⟨α⟩
  rcases hn with ⟨β⟩
  exact ⟨hcomp α β⟩

/-- Two loose arrows in a flat pseudo double category are isomorphic in {lean}`LooseHom a b` iff
they are mutually comparable. -/
theorem nonempty_iso_iff_le_and_le [IsFlat D] {a b : D} {m n : LooseHom a b} :
    Nonempty (m ≅ n) ↔ m ≤ n ∧ n ≤ m :=
  ⟨fun ⟨e⟩ => ⟨⟨e.hom⟩, ⟨e.inv⟩⟩, fun ⟨⟨α⟩, ⟨β⟩⟩ => ⟨CategoryTheory.iso_of_both_ways α β⟩⟩

/-- Two loose arrows in a flat pseudo double category are globularly isomorphic iff they are
mutually comparable. -/
theorem nonempty_globularIso_iff_le_and_le [IsFlat D] {a b : D} {m n : LooseHom a b} :
    Nonempty (GlobularIso m n) ↔ m ≤ n ∧ n ≤ m :=
  ⟨fun ⟨e⟩ => ⟨⟨e.hom⟩, ⟨e.inv⟩⟩, fun ⟨⟨α⟩, ⟨β⟩⟩ => ⟨CellIso.ofFlat α β⟩⟩

/-- A globular cell $`\alpha : m \longrightarrow n` in a flat pseudo double category is an
isomorphism in {lean}`LooseHom a b` iff $`n \le m` (i.e., a reverse globular cell exists). -/
theorem isIso_iff_le [IsFlat D] {a b : D} {m n : LooseHom a b} (α : m ⟶ n) :
    IsIso α ↔ n ≤ m :=
  ⟨fun _ => ⟨inv α⟩, fun ⟨β⟩ => ⟨⟨β, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

end IsFlat

end Lawful

end TauCeti
