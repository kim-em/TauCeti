/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Gallagher
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CanonicalExtension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gallagher's correspondence for the canonical extension

Let a finite group $`S` act on a finite group $`\Gamma` through $`\varphi`, and let $`\psi` be the
canonical extension to $`\Gamma \rtimes[\varphi] S` of an irreducible character $`\chi` of
$`\Gamma`. Gallagher's correspondence over a semidirect product
({name}`TauCeti.gallagher_bijOn_semidirectProduct`) then describes
$`\operatorname{Irr}(\Gamma \rtimes S \mid \chi)` as
$`\{\psi \beta : \beta \in \operatorname{Irr}(S)\}`, each obtained once
({forward}`TauCeti.IsCanonicalExtension.gallagher_bijOn`).

## Main results

* {forward}`TauCeti.IsCanonicalExtension.gallagher_bijOn`: Gallagher's correspondence
  $`\operatorname{Irr}(S) \simeq \operatorname{Irr}(\Gamma \rtimes S \mid \chi)`,
  $`\beta \mapsto \psi \beta`, for the canonical extension $`\psi` of $`\chi`.

## References

* G. Glauberman, _Correspondences of characters for relatively prime operator groups_,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 2 (c), p. 1470.
-/

public section

open SemidirectProduct

namespace TauCeti

variable {k Γ S : Type*} [Group Γ] [Group S] {φ : S →* MulAut Γ}
  [Field k] [IsAlgClosed k] [CharZero k] [Finite Γ] [Finite S]

/-- *Gallagher's correspondence for the canonical extension.* If {lean}`ψ` is the canonical
extension of an irreducible character {lean}`χ` of {lean}`Γ`, the irreducible characters of
$`\Gamma \rtimes[\varphi] S` lying over {lean}`χ` are the products $`\psi \cdot \beta` for $`\beta`
an irreducible character of {lean}`S`, each obtained once. -/
theorem IsCanonicalExtension.gallagher_bijOn {χ : Γ → k} {ψ : Γ ⋊[φ] S → k}
    (h : IsCanonicalExtension φ χ ψ) (hχ : χ ∈ irreducibleCharacters k Γ) :
    Set.BijOn (fun (β : S → k) (g : Γ ⋊[φ] S) => ψ g * β g.right) (irreducibleCharacters k S)
      (irreducibleCharactersOver k (rightHom : Γ ⋊[φ] S →* S).ker
        (χ ∘ mulEquivKerRightHom.symm)) :=
  gallagher_bijOn_semidirectProduct (isCanonicalExtension_iff.1 h).1 hχ
    (isCanonicalExtension_iff.1 h).2.1

end TauCeti
