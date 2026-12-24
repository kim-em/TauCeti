/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Torus
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Translations of the symplectic torus

Let $`T` = {forward_lean (ns := TauCeti)}`∀ i : ι ⊕ ι, AddCircle (p i)` be the torus of dimension
$`2 m`, $`m = |\iota|`, with its standard symplectic form $`\omega_T`
({name}`TauCeti.torusSymplecticForm`). Every translation $`x \mapsto x + c` of $`T` is symplectic
({forward}`TauCeti.isSymplecticMap_add_right_torusSymplecticForm`): its derivative is the identity,
and $`\omega_T` has constant coefficients. So the translation by the image $`[v]` of a real vector
$`v`, the final diffeomorphism of the translation diffeotopy $`x \mapsto x + [t v]`
({name}`TauCeti.torusTranslationDiffeotopy`), is a symplectomorphism of $`(T, \omega_T)`
({forward}`TauCeti.isSymplectomorphism_final_torusTranslationDiffeotopy`).

## Main results

* {forward}`TauCeti.isSymplecticMap_add_right_torusSymplecticForm`: translations of $`T` are
  symplectic.
* {forward}`TauCeti.isSymplectomorphism_final_torusTranslationDiffeotopy`: the translation by $`[v]`
  is a symplectomorphism of $`(T, \omega_T)`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι] (p : ι ⊕ ι → ℝ) [∀ i, Fact (0 < p i)]

/-- *Translations of the torus are symplectic.* Every translation $`x \mapsto x + c` of the torus
{lean}`∀ i : ι ⊕ ι, AddCircle (p i)` preserves its standard symplectic form: its derivative is the
identity, and the form has constant coefficients. -/
theorem isSymplecticMap_add_right_torusSymplecticForm (c : ∀ i, AddCircle (p i)) :
    (torusSymplecticForm p).IsSymplecticMap (torusSymplecticForm p) (· + c) :=
  SmoothTwoForm.isSymplecticMap_iff.2 fun x v w ↦ by
    rw [AddCircle.mfderiv_pi_add_right, eval₂_torusSymplecticForm, eval₂_torusSymplecticForm]
    -- Both sides are the same sum: the identity map is applied to `v` and `w`, read in the tangent
    -- spaces, type synonyms of `ι ⊕ ι → ℝ` on which `ContinuousLinearMap.id_apply` does not fire.
    rfl

variable (v : ι ⊕ ι → ℝ) {n : ℕ∞ω}

/-- *Translations of the torus are symplectomorphisms.* The translation $`x \mapsto x + [v]` of the
torus {lean}`∀ i : ι ⊕ ι, AddCircle (p i)`, the final diffeomorphism of the translation diffeotopy
along {lean}`v`, is a symplectomorphism of its standard symplectic form. -/
theorem isSymplectomorphism_final_torusTranslationDiffeotopy :
    (torusSymplecticForm p).IsSymplectomorphism (torusSymplecticForm p)
      (torusTranslationDiffeotopy (n := n) p v).final := by
  rw [SmoothTwoForm.isSymplectomorphism_iff,
    funext (final_torusTranslationDiffeotopy_apply (n := n) p v)]
  exact isSymplecticMap_add_right_torusSymplecticForm p _

end TauCeti
