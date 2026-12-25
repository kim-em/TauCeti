/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Counting.CongruenceLattice
public import TauCeti.RingTheory.Ideal.CoprimeCoset
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements of an ideal congruent to one, in the mixed space

For a nonzero integral ideal $`\mathfrak{a}` and a modulus $`\mathfrak{m}` with finite part
$`\mathfrak{m}_0`, consider the elements of $`\mathfrak{a}` that are congruent to one modulo
$`\mathfrak{m}_0`. *Provided there is at least one*, they form a coset of
$`\mathfrak{a} \cdot \mathfrak{m}_0` — the set is empty unless such an element exists, which is why
the theorem below takes a witness $`\xi` rather than a hypothesis on $`\mathfrak{a}` alone. A
witness comes from coprimality of $`\mathfrak{a}` and $`\mathfrak{m}_0`, via
{name}`Ideal.isCoprime_iff_exists_mem_and_sub_one_mem`.

This file records what the images of those elements look like in the mixed space: a single
translate of
{name}`TauCeti.GlobalNumberFields.congruenceLattice` for the modulus $`\mathfrak{m}` and the
fractional ideal $`\mathfrak{a}` (as a unit, via {name}`FractionalIdeal.mk0`).

The lattice being translated depends only on $`\mathfrak{m}` and $`\mathfrak{a}`, not on the element
chosen to name the translate, so those images are the points of one translate of a fixed lattice.

Nothing here asks that $`\mathfrak{a}` represent a given ray class, nor divides out the congruence
roots of unity acting on the ray fundamental domain; a ray-class ideal count imposes both itself.

## Main results

* {forward}`TauCeti.GlobalNumberFields.image_setOf_mem_and_sub_one_mem_eq_vadd_congruenceLattice`:
  those images are a translate of the congruence lattice.
-/

public section

open IsDedekindDomain NumberField NumberField.mixedEmbedding

open scoped Pointwise nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- *The elements congruent to one map onto a coset of the congruence lattice.* For a nonzero
integral ideal {lean}`𝔞` and an element {lean}`ξ` of {lean}`𝔞` congruent to one modulo
$`\mathfrak{m}_0`, the elements of {lean}`𝔞` congruent to one modulo $`\mathfrak{m}_0` map onto the
translate of {lean}`congruenceLattice 𝔪 (FractionalIdeal.mk0 K 𝔞)` by the image of {lean}`ξ`.

Such a {lean}`ξ` is what {name}`Ideal.isCoprime_iff_exists_mem_and_sub_one_mem` extracts from
coprimality of {lean}`𝔞` and $`\mathfrak{m}_0`, and the lattice on the right does not involve
{lean}`ξ`: two such choices give translates of the same lattice. -/
theorem image_setOf_mem_and_sub_one_mem_eq_vadd_congruenceLattice (𝔪 : Modulus K)
    (𝔞 : (Ideal (𝓞 K))⁰) {ξ : 𝓞 K} (hξ𝔞 : ξ ∈ (𝔞 : Ideal (𝓞 K))) (hξ𝔪 : ξ - 1 ∈ 𝔪.finitePart) :
    (fun y : 𝓞 K ↦ mixedEmbedding K (y : K)) ''
        {α : 𝓞 K | α ∈ (𝔞 : Ideal (𝓞 K)) ∧ α - 1 ∈ 𝔪.finitePart} = mixedEmbedding K (ξ : K) +ᵥ
          (congruenceLattice 𝔪 (FractionalIdeal.mk0 K 𝔞) : Set (mixedSpace K)) := by
  rw [Ideal.setOf_mem_and_sub_one_mem_eq_vadd_mul hξ𝔞 hξ𝔪, coe_congruenceLattice_mk0_eq_image]
  -- `rw` cannot finish here: the map in the statement is the coercion of the composite ring hom
  -- only up to unfolding, and `rw` matches syntactically
  exact Set.image_vadd_distrib ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)) ξ _

end TauCeti.GlobalNumberFields
