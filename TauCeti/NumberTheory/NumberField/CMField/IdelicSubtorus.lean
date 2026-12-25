/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The idelic points of the subtorus $`x \iota_E(x) \in \mathbb{G}_m` for a CM field $`E`

Let $`E` be a CM field with complex conjugation $`\iota_E`, acting on the adeles $`\mathbb{A}_E`
through the action of $`\operatorname{Aut}(E/\mathbb{Q})`
({name}`TauCeti.GlobalNumberFields.adeleGaloisAction`). The ideles $`x \in \mathbb{A}_E^x` with
$`x \cdot \iota_E(x) \in \mathbb{A}_{\mathbb{Q}}^x`, where $`\mathbb{A}_{\mathbb{Q}}^x` is read in
$`\mathbb{A}_E^x` through the extension of ideles {name}`TauCeti.GlobalNumberFields.ideleExtension`,
form the subgroup {forward}`TauCeti.GlobalNumberFields.ideleCMSubtorus` of $`E`: the idelic points
of the subtorus of $`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m` whose $`R`-points are
{forward}`TauCeti.cmSubtorusUnits` of $`E` and $`R`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.ideleCMSubtorus` of $`E`: the ideles $`x` of $`E` with
  $`x \cdot \iota_E(x) \in \mathbb{A}_{\mathbb{Q}}^x`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.mem_ideleCMSubtorus`: membership in
  {forward}`TauCeti.GlobalNumberFields.ideleCMSubtorus` of $`E`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- *The idelic points of the subtorus $`x \iota_E(x) \in \mathbb{G}_m` of
$`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`.* The ideles $`x` of the CM field {lean}`E` for
which $`x \cdot \iota_E(x)` is the extension to $`\mathbb{A}_E` of an idele of $`\mathbb{Q}`: the
preimage of the image of $`\mathbb{A}_{\mathbb{Q}}^x` under $`x \mapsto x \cdot \iota_E(x)`. -/
def ideleCMSubtorus : Subgroup (IdeleGroup (𝓞 E) E) :=
  (ideleExtension ℚ E).range.comap
    (MonoidHom.id _ * Units.map (adeleGaloisAction ℚ E
      ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom)

variable {E}

/-- An idele {lean}`x` of {lean}`E` lies in {lean}`ideleCMSubtorus E` iff $`x \cdot \iota_E(x)` is
the extension of an idele $`r` of $`\mathbb{Q}`. -/
@[simp]
theorem mem_ideleCMSubtorus {x : IdeleGroup (𝓞 E) E} :
    x ∈ ideleCMSubtorus E ↔
      ∃ r : IdeleGroup (𝓞 ℚ) ℚ, (x : AdeleRing (𝓞 E) E) *
        adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ) x =
          ideleExtension ℚ E r := by
  simp [ideleCMSubtorus, Units.ext_iff, eq_comm]

end TauCeti.GlobalNumberFields
