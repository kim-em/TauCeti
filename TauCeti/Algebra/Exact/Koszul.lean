/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Koszul-exact pairs

A map $`i : X_1 \to X_2` from a type $`X_1` and a self-map $`g` of an additive group $`X_2` are
_Koszul-exact_ ({forward_lean (ns := Function)}`Function.KoszulExact i g`) if $`i` is injective,
every fixed point of $`g` lies in the range of $`i`, and $`z \mapsto g(z) - z` is onto. Neither
map is assumed additive. When $`g` fixes the range of $`i`, this says that $`i` is injective, that
$`i` and $`z \mapsto g(z) - z` are exact in the sense of {name}`Function.Exact` (the range of $`i`
is the set of $`z` with $`g(z) - z = 0`), and that $`z \mapsto g(z) - z` is onto
({forward}`Function.koszulExact_iff`).

Only in the additive case is this a statement about cohomology. If $`X_1` and $`X_2` are abelian
groups and $`i` and $`g` are additive, then $`g - 1` is the differential of the two-term Koszul
complex $`X_2 \to X_2` of $`g`, and, when $`g` fixes the range of $`i`, Koszul-exactness is the
exactness of $`0 \to X_1 \to X_2 \to X_2 \to 0` with maps $`i` and $`g - 1`: the complex has
cohomology $`X_1` in degree $`0`, through $`i`, and none in degree $`1`. This is the case of the
values of a coefficient functor, whose Koszul-exactness is the hypothesis of the criterion for
lines in the cohomology of functors on $`C \times B\mathbb{N}`
({name (scope := "TauCeti.CategoryTheory.Abelian.FunctorCohomology.Line.Koszul")}`CategoryTheory.TimesBNat.IsLineFor.of_koszulExact`).

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file
  [src/Lib/PadicComparison/ToricTower.lean][ToricTower] (declaration
  [New.Variety.KoszulExact][ToricTower-228]); Apache 2.0, Copyright 2026 Anthropic, PBC.

[ToricTower]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean
[ToricTower-228]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L228
-/

public section

namespace Function

variable {X₁ X₂ : Type*} [AddGroup X₂]

/-- A map $`i : X_1 \to X_2` and a self-map {lean}`g` of the additive group {lean}`X₂` are
_Koszul-exact_ if {lean}`i` is injective, every fixed point of {lean}`g` lies in the range of
{lean}`i`, and $`z \mapsto g z - z` is onto. Neither map is assumed additive. When the range of
{lean}`i` consists of fixed points of {lean}`g`, this says that {lean}`i` is injective, {lean}`i`
and $`z \mapsto g z - z` are exact ({name}`Function.Exact`), and $`z \mapsto g z - z` is onto
({forward}`Function.koszulExact_iff`); for additive maps of abelian groups, that is the exactness of
$`0 \to X_1 \to X_2 \to X_2 \to 0` with maps {lean}`i` and $`g - 1`. -/
structure KoszulExact (i : X₁ → X₂) (g : X₂ → X₂) : Prop where
  injective : Injective i
  mem_range_of_apply_eq {z : X₂} : g z = z → z ∈ Set.range i
  surjective_sub : Surjective fun z ↦ g z - z

/-- When {lean}`g` fixes the range of {lean}`i`, {lean}`i` and {lean}`g` are Koszul-exact exactly
when {lean}`i` is injective, {lean}`i` and $`z \mapsto g z - z` are exact, and $`z \mapsto g z - z`
is onto. For additive maps of abelian groups, this is the exactness of the sequence
$`0 \to X_1 \to X_2 \to X_2 \to 0` with maps {lean}`i` and $`g - 1`. -/
theorem koszulExact_iff {i : X₁ → X₂} {g : X₂ → X₂} (hfix : ∀ x, g (i x) = i x) :
    KoszulExact i g ↔ Injective i ∧ Exact i (fun z ↦ g z - z) ∧ Surjective fun z ↦ g z - z :=
  ⟨fun h ↦ ⟨h.injective, fun z ↦ sub_eq_zero.trans
      ⟨h.mem_range_of_apply_eq, by rintro ⟨x, rfl⟩; exact hfix x⟩, h.surjective_sub⟩,
    fun ⟨hi, he, hs⟩ ↦ ⟨hi, fun hz ↦ (he _).1 (sub_eq_zero.2 hz), hs⟩⟩

end Function
