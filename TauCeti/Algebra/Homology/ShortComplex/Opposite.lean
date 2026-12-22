/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology class map of an opposite short complex

For a short complex $`S` with homology, Mathlib identifies the homology of the opposite short
complex {name}`CategoryTheory.ShortComplex.op` $`S` with the opposite of the homology of $`S`
({name (full := CategoryTheory.ShortComplex.homologyOpIso)}`ShortComplex.homologyOpIso`), and the
cycles of {name}`CategoryTheory.ShortComplex.op` $`S` with the opposite of the opcycles of $`S`
({name (full := CategoryTheory.ShortComplex.cyclesOpIso)}`ShortComplex.cyclesOpIso`). This file
records that, under these identifications, the projection
{name (full := CategoryTheory.ShortComplex.homologyπ)}`homologyπ` of the cycles of
{name}`CategoryTheory.ShortComplex.op` $`S` onto its homology is the opposite of the inclusion
{name (full := CategoryTheory.ShortComplex.homologyι)}`homologyι` of the homology of $`S` into its
opcycles
({forward}`CategoryTheory.ShortComplex.op_homologyπ_homologyOpIso_hom`). It also records the $`\hom`
form {forward}`CategoryTheory.ShortComplex.cyclesOpIso_hom_pOpcycles_op` of Mathlib's
{name}`CategoryTheory.ShortComplex.cyclesOpIso_inv_op_iCycles`.

Finally, it records that mapping a short complex in an opposite category along an opposite
functor commutes with unopposing ({forward}`CategoryTheory.ShortComplex.unop_map_op`).
-/

public section

namespace CategoryTheory.ShortComplex

section

variable {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] (S : ShortComplex C)

/-- Under the identification {name}`cyclesOpIso`, the opposite of the projection {lean}`S.pOpcycles`
onto the opcycles is the inclusion of the cycles of the opposite short complex. -/
@[reassoc (attr := simp)]
lemma cyclesOpIso_hom_pOpcycles_op [S.HasRightHomology] :
    S.cyclesOpIso.hom ≫ S.pOpcycles.op = S.op.iCycles := by
  rw [← cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]

variable [S.HasHomology]

/-- Under the identifications {name}`homologyOpIso` and {name}`cyclesOpIso`, the projection of the
cycles of the opposite short complex onto its homology is the opposite of {lean}`S.homologyι`. -/
@[reassoc (attr := simp)]
lemma op_homologyπ_homologyOpIso_hom :
    S.op.homologyπ ≫ S.homologyOpIso.hom = S.cyclesOpIso.hom ≫ S.homologyι.op := by
  -- `leftHomologyOpIso` is the left homology isomorphism of the opposite right homology data.
  have h : S.op.leftHomologyπ ≫ S.leftHomologyOpIso.hom =
      S.cyclesOpIso.hom ≫ S.rightHomologyι.op :=
    S.rightHomologyData.op.leftHomologyπ_comp_leftHomologyIso_hom
  simp [homologyOpIso, homologyπ, homologyι, reassoc_of% h]

end

section

variable {C D : Type*} [Category* C] [Category* D] [Limits.HasZeroMorphisms C]
  [Limits.HasZeroMorphisms D]

/-- Mapping a short complex in $`C^{\mathrm{op}}` along {lean}`F.op` and then unopposing agrees with
unopposing and then mapping along {lean}`F`. Both {lean}`F` and {lean}`F.op` are assumed to preserve
zero morphisms, as the two maps require; for an additive functor both instances are found
automatically. -/
@[simp]
lemma unop_map_op {F : C ⥤ D} [F.PreservesZeroMorphisms] [F.op.PreservesZeroMorphisms]
    (S : ShortComplex Cᵒᵖ) :
    (S.map F.op).unop = S.unop.map F :=
  rfl

end

end CategoryTheory.ShortComplex
