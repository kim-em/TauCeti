/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification.QuadraticCharacter
import TauCeti.Examples.NumberTheory.NumberField.RestrictedRamification.Roots
import TauCeti.Examples.NumberTheory.NumberField.RestrictedRamification.SqrtThree

set_option doc.verso true

/-!
# Checks: quadratic characters against $`G_{\mathbb{Q},S}` for $`S` the places above $`2`

Let $`F` be a number field, $`a \ne 0` in $`F^{alg}` $`=` {name}`AlgebraicClosure` $`F` a square
root of an element of $`F`, and $`\eta : G_F \to \mathbb{Z}^x` the sign character of $`a`, so
$`g a = \eta(g) a` ({name}`TauCeti.exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq`). The
rank-one representation $`\operatorname{ofCharacter}(\eta)` on the discrete module $`\mathbb{Z}` is
unramified outside $`S` exactly when $`a` lies in the maximal extension $`K_S` unramified outside
$`S` ({name}`TauCeti.ContinuousRep.isUnramifiedOutside_ofCharacter_iff_mem_maxUnramifiedOutside`),
that is, exactly when it factors through the restriction $`G_F \to G_{F,S}`
({name}`TauCeti.ContinuousRep.exists_res_eq_ofCharacter_iff_mem_maxUnramifiedOutside`).

For $`F = \mathbb{Q}` and $`S` the places above $`2`:

* the character of $`\mathbb{Q}(\sqrt{3})` does not factor through $`G_{\mathbb{Q},S}`, since
  $`\sqrt{3} \notin \mathbb{Q}_S`
  ({name (full := TauCeti.Examples.RestrictedRamification.notMem_maxUnramifiedOutside_two_of_sq_eq_three)}`notMem_maxUnramifiedOutside_two_of_sq_eq_three`);
* the character of $`\mathbb{Q}(i)` factors through $`G_{\mathbb{Q},S}`, since $`i \in \mathbb{Q}_S`
  ({name (full := TauCeti.Examples.RestrictedRamification.mem_maxUnramifiedOutside_two_of_sq_eq_neg_one)}`mem_maxUnramifiedOutside_two_of_sq_eq_neg_one`).
-/

public section

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification TauCeti.ContinuousRep

/-- *The character of $`\mathbb{Q}(\sqrt{3})` does not factor through $`G_{\mathbb{Q},S}`*, $`S` the
places above $`2`: the line $`\mathbb{Z}` on which $`G_{\mathbb{Q}}` acts by the sign character of a
square root of $`3` is not the restriction of a continuous representation of $`G_{\mathbb{Q},S}`,
since $`3` ramifies in $`\mathbb{Q}(\sqrt{3})`. -/
theorem not_exists_res_eq_ofCharacter_of_sq_eq_three {a : AlgebraicClosure ℚ}
    {η : Field.absoluteGaloisGroup ℚ →ₜ* ℤˣ} (hsq : a ^ 2 = 3)
    (hη : ∀ g : Gal(AlgebraicClosure ℚ/ℚ), g a = (η g : ℤ) • a) :
    ¬ ∃ ρ : ContinuousRep (galoisGroupS ℚ (AlgebraicClosure ℚ) {v | (2 : 𝓞 ℚ) ∈ v.asIdeal}) ℤ ℤ,
      ρ.res (restrictionS ℚ (AlgebraicClosure ℚ) _) = ofCharacter η := by
  rw [exists_res_eq_ofCharacter_iff_mem_maxUnramifiedOutside (by rintro rfl; norm_num at hsq) hη]
  exact notMem_maxUnramifiedOutside_two_of_sq_eq_three hsq

/-- *The character of $`\mathbb{Q}(i)` factors through $`G_{\mathbb{Q},S}`*, $`S` the places above
$`2`: the line $`\mathbb{Z}` on which $`G_{\mathbb{Q}}` acts by the sign character of a square root
of $`-1` is the restriction of a continuous representation of $`G_{\mathbb{Q},S}`. -/
theorem exists_res_eq_ofCharacter_of_sq_eq_neg_one {a : AlgebraicClosure ℚ}
    {η : Field.absoluteGaloisGroup ℚ →ₜ* ℤˣ} (hsq : a ^ 2 = -1)
    (hη : ∀ g : Gal(AlgebraicClosure ℚ/ℚ), g a = (η g : ℤ) • a) :
    ∃ ρ : ContinuousRep (galoisGroupS ℚ (AlgebraicClosure ℚ) {v | (2 : 𝓞 ℚ) ∈ v.asIdeal}) ℤ ℤ,
      ρ.res (restrictionS ℚ (AlgebraicClosure ℚ) _) = ofCharacter η := by
  rw [exists_res_eq_ofCharacter_iff_mem_maxUnramifiedOutside (by rintro rfl; norm_num at hsq) hη]
  exact mem_maxUnramifiedOutside_two_of_sq_eq_neg_one hsq

/-- Some character of `G_ℚ` cutting out `ℚ(√3)` exists, and it does not factor through
`G_{ℚ,S}`. -/
example {a : AlgebraicClosure ℚ} (hsq : a ^ 2 = 3) :
    ∃ η : Field.absoluteGaloisGroup ℚ →ₜ* ℤˣ,
      (∀ g : Gal(AlgebraicClosure ℚ/ℚ), g a = (η g : ℤ) • a) ∧
      ¬ ∃ ρ : ContinuousRep (galoisGroupS ℚ (AlgebraicClosure ℚ)
        {v | (2 : 𝓞 ℚ) ∈ v.asIdeal}) ℤ ℤ,
        ρ.res (restrictionS ℚ (AlgebraicClosure ℚ) _) = ofCharacter η := by
  obtain ⟨η, hη⟩ := exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq (c := (3 : ℚ))
    (by rw [hsq, map_ofNat])
  exact ⟨η, hη, not_exists_res_eq_ofCharacter_of_sq_eq_three hsq hη⟩

end TauCeti.Examples.RestrictedRamification
