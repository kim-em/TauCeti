/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Induction and twisting by a linear character

For a group homomorphism $`\varphi` from $`G` to $`H`, a linear character $`\chi` from $`H` to
$`k^\times` and a representation $`\rho` of $`G`, inducing the twist of $`\rho` by the restriction
$`\chi \circ \varphi` is the same as twisting the induced representation by $`\chi`:

$`\operatorname{Ind}_{\varphi} (\chi \circ \varphi \otimes \rho) \simeq \chi \otimes \operatorname{Ind}_{\varphi} \rho`.

This is the projection formula {name}`TauCeti.indProjectionEquiv` applied to the one-dimensional
representation of $`\chi`, with both lines absorbed by
{name}`Representation.tprodOfLinearCharacterEquivCharTwist`. The first absorption happens inside the
induced representation, through {name}`Representation.Equiv.ind`.

## Main definitions

* {forward}`TauCeti.indCharTwistEquiv`:
  $`\operatorname{Ind}_{\varphi}(\operatorname{charTwist}(\chi \circ \varphi, \rho)) \simeq \operatorname{charTwist}(\chi, \operatorname{Ind}_{\varphi} \rho)`.

## Main statements

* {forward}`TauCeti.indCharTwistEquiv_mk`, {forward}`TauCeti.indCharTwistEquiv_symm_mk`: the twist
  comparison sends $`[\![ h \otimes a ]\!]` to $`\chi(h)^{-1} [\![ h \otimes a ]\!]`, and its
  inverse sends it to $`\chi(h) [\![ h \otimes a ]\!]`.

## Implementation notes

As in {module}`TauCeti.RepresentationTheory.Induction.Projection`, the generator lemmas are stated
with the reducible abbreviation {name}`Representation.IndV.mk`, which {tactic}`simp` unfolds, so
they are not {tactic}`simp` lemmas and are applied by {tactic}`rw`.
-/

public section

open TensorProduct Representation

namespace TauCeti

variable {k G H A : Type*} [CommRing k] [Group G] [Group H] (φ : G →* H)
  [AddCommGroup A] [Module k A] (χ : H →* kˣ) (ρ : Representation k G A)

/-- *Induction commutes with twisting by a linear character*: inducing the twist of {lean}`ρ` by the
restriction $`\chi \circ \varphi` gives the twist of the induced representation by {lean}`χ`. It is
the projection formula {name}`TauCeti.indProjectionEquiv` for the line of {lean}`χ`, with the line
absorbed on both sides by {name}`Representation.tprodOfLinearCharacterEquivCharTwist`, and sends
$`[\![ h \otimes a ]\!]` to $`\chi(h)^{-1} [\![ h \otimes a ]\!]`
({forward}`TauCeti.indCharTwistEquiv_mk`). -/
noncomputable def indCharTwistEquiv :
    (ind φ (charTwist (χ.comp φ) ρ)).Equiv (charTwist χ (ind φ ρ)) :=
  ((((tprodOfLinearCharacterEquivCharTwist (χ.comp φ) ρ).symm.trans
      -- the restricted line produced by the projection formula is the line of `χ ∘ φ`
      (.mk (LinearEquiv.refl k _) fun _ => by rw [ofLinearCharacter_comp]; rfl :
        (ρ.tprod (ofLinearCharacter (χ.comp φ))).Equiv (ρ.tprod ((ofLinearCharacter χ).comp φ))))
      |>.ind φ).trans (indProjectionEquiv φ ρ (ofLinearCharacter χ))).trans
    (tprodOfLinearCharacterEquivCharTwist χ (ind φ ρ))

/-- The twist comparison on generators:
$`[\![ h \otimes a ]\!] \mapsto \chi(h)^{-1} [\![ h \otimes a ]\!]`. The factor $`\chi(h)^{-1}` is
the twist of the coefficient {lean}`a` that the projection formula moves out of the induced
representation. -/
theorem indCharTwistEquiv_mk (h : H) (a : A) :
    indCharTwistEquiv φ χ ρ (IndV.mk φ _ h a) = ((χ h⁻¹ : kˣ) : k) • IndV.mk φ ρ h a := by
  rw [indCharTwistEquiv, Representation.Equiv.trans_apply, Representation.Equiv.trans_apply,
    Representation.Equiv.ind_mk, Representation.Equiv.trans_apply,
    tprodOfLinearCharacterEquivCharTwist_symm_apply, Representation.Equiv.mk_apply,
    LinearEquiv.refl_apply, indProjectionEquiv_apply, indProjectionHom_apply_mk,
    tprodOfLinearCharacterEquivCharTwist_tmul, ofLinearCharacter_apply, mul_one]

/-- The inverse twist comparison on generators:
$`[\![ h \otimes a ]\!] \mapsto \chi(h) [\![ h \otimes a ]\!]`. -/
theorem indCharTwistEquiv_symm_mk (h : H) (a : A) :
    (indCharTwistEquiv φ χ ρ).symm (IndV.mk φ ρ h a) = ((χ h : kˣ) : k) • IndV.mk φ _ h a := by
  rw [← (indCharTwistEquiv φ χ ρ).symm_apply_apply (((χ h : kˣ) : k) • IndV.mk φ _ h a),
    map_smul, indCharTwistEquiv_mk, smul_smul, map_inv, Units.mul_inv, one_smul]

end TauCeti
