/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Sections
import scripts.DocRoles

set_option doc.verso true

/-!
# The structure sheaf as an $`\mathcal{O}_X`-module

Mathlib's structure sheaf of modules
{forward_lean}`SheafOfModules.unit (X : AlgebraicGeometry.Scheme).ringCatSheaf` is an object of
{forward_lean}`SheafOfModules (X : AlgebraicGeometry.Scheme).ringCatSheaf`, whose category structure
is not reducibly that of the category {forward_lean}`(X : AlgebraicGeometry.Scheme).Modules` of
$`\mathcal{O}_X`-modules on a scheme $`X`. This file names it as an object of
{forward_lean}`(X : AlgebraicGeometry.Scheme).Modules`, so that morphisms of
{forward_lean}`(X : AlgebraicGeometry.Scheme).Modules` out of or into $`\mathcal{O}_X` compose, and
are rewritten, in {forward_lean}`(X : AlgebraicGeometry.Scheme).Modules`.

## Main declarations

* {forward_lean}`AlgebraicGeometry.Scheme.Modules.unit X`: the structure sheaf $`\mathcal{O}_X` as
  an object of {forward_lean}`(X : AlgebraicGeometry.Scheme).Modules`.
* {forward}`AlgebraicGeometry.Scheme.Modules.not_isZero_unit`: on a nonempty scheme,
  {forward_lean (ns := AlgebraicGeometry.Scheme.Modules)}`unit X` is not zero.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The structure sheaf $`\mathcal{O}_X` as an object of {lean}`X.Modules`. Since {lean}`X.Modules`
is not reducibly {lean}`SheafOfModules X.ringCatSheaf`, morphisms of {lean}`X.Modules` out of
$`\mathcal{O}_X`, such as the restriction
{name (scope := "TauCeti.AlgebraicGeometry.IdealSheaf.Sequence")}`AlgebraicGeometry.Scheme.IdealSheafData.toPushforwardSubscheme`,
are stated with this object to stay well-typed at reducible transparency, where {tactic}`rw` and
{tactic}`simp` work. -/
noncomputable abbrev unit (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

open CategoryTheory Limits in
/-- On a nonempty scheme, the structure sheaf $`\mathcal{O}_X` (the monoidal unit of
{lean}`X.Modules`) is not a zero object. -/
theorem not_isZero_unit (X : Scheme.{u}) [Nonempty X] : ¬ IsZero (unit X) := fun h0 ↦
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have : Nontrivial Γ(X, ⊤) := Scheme.component_nontrivial X ⊤
  not_subsingleton Γ(X, ⊤) ((isZero_iff_subsingleton_sections (unit X)).mp h0 ⊤)

/-- The restriction maps of $`\mathcal{O}_X`, viewed as a module over itself, are those of the
structure sheaf. -/
@[simp]
lemma presheaf_unit_map_apply {X : Scheme.{u}} {U U' : X.Opens} (i : U ⟶ U') (s : Γ(X, U')) :
    (unit X).presheaf.map i.op s = X.presheaf.map i.op s :=
  rfl

end AlgebraicGeometry.Scheme.Modules
