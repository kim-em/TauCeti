/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating functions on monoid algebras along a section

For a function $`f : G \to R` and a section $`\operatorname{lift} : C \to G`,
{forward}`TauCeti.evalMonoidAlgebra` applied to $`\operatorname{lift}` and $`f` is the $`O`-linear
map from $`\operatorname{MonoidAlgebra}(O, C)` to $`R` sending
{name}`MonoidAlgebra.single` applied to $`c` and $`r` to $`r \cdot f(\operatorname{lift}(c))`.

## Main declarations

* {forward}`TauCeti.evalMonoidAlgebra`: the evaluation map.
* {forward}`TauCeti.evalMonoidAlgebra_single`, {forward}`TauCeti.map_evalMonoidAlgebra`,
  {forward}`TauCeti.evalMonoidAlgebra_eq_of_comp_eq`, and
  {forward}`TauCeti.evalMonoidAlgebra_const_one_mem_range`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/New/Congruences/Selmer/StickelbergerSystems.lean][StickelbergerSystems]:
[`New.Selmer.groupRingEval`][StickelbergerSystems-173] and
[`New.Selmer.map_groupRingEval`][StickelbergerSystems-178].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[StickelbergerSystems]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/StickelbergerSystems.lean
[StickelbergerSystems-173]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/StickelbergerSystems.lean#L173
[StickelbergerSystems-178]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/StickelbergerSystems.lean#L178
-/

public section

namespace TauCeti

variable {O C G R R' : Type*} [Semiring O] [AddCommMonoid R] [Module O R]
  [AddCommMonoid R'] [Module O R']

/-- The {lean}`O`-linear map evaluating $`f : G \to R` on {lean}`MonoidAlgebra O C` along a section
{lean}`lift : C → G`, sending {name}`MonoidAlgebra.single` applied to
$`c` and $`r` to $`r \cdot f(\operatorname{lift}(c))`. -/
noncomputable def evalMonoidAlgebra (lift : C → G) (f : G → R) :
    MonoidAlgebra O C →ₗ[O] R where
  toFun a := Finsupp.linearCombination O (fun c ↦ f (lift c)) a.coeff
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Evaluating {lean}`f` at a single basis element {lean}`MonoidAlgebra.single c r` gives
{lean}`r • f (lift c)`. -/
@[simp]
theorem evalMonoidAlgebra_single (lift : C → G) (f : G → R) (c : C) (r : O) :
    evalMonoidAlgebra lift f (MonoidAlgebra.single c r) = r • f (lift c) := by
  simp [evalMonoidAlgebra]

/-- An {lean}`O`-linear map commutes with {name}`evalMonoidAlgebra`. -/
theorem map_evalMonoidAlgebra (lift : C → G) (L : R →ₗ[O] R') (f : G → R)
    (a : MonoidAlgebra O C) :
    L (evalMonoidAlgebra lift f a) = evalMonoidAlgebra lift (fun g ↦ L (f g)) a :=
  Finsupp.apply_linearCombination O L _ a.coeff

/-- If {lean}`f` takes the same values on two sections {lean}`lift₁`, {lean}`lift₂ : C → G`, then
{name}`evalMonoidAlgebra` does not depend on the choice of section. -/
theorem evalMonoidAlgebra_eq_of_comp_eq {lift₁ lift₂ : C → G} {f : G → R}
    (h : ∀ c : C, f (lift₁ c) = f (lift₂ c)) (a : MonoidAlgebra O C) :
    evalMonoidAlgebra lift₁ f a = evalMonoidAlgebra lift₂ f a := by
  simp only [evalMonoidAlgebra, LinearMap.coe_mk, AddHom.coe_mk, funext h]

/-- Evaluating the constant $`1` function on any element of $`\operatorname{MonoidAlgebra}(O, C)`
lands in the image of {name}`algebraMap` from $`O` to $`K`. -/
theorem evalMonoidAlgebra_const_one_mem_range {O' K : Type*} [CommSemiring O'] [Semiring K]
    [Algebra O' K] (lift : C → G) (a : MonoidAlgebra O' C) :
    evalMonoidAlgebra lift (fun _ ↦ (1 : K)) a ∈ Set.range (algebraMap O' K) := by
  refine ⟨evalMonoidAlgebra lift (fun _ ↦ (1 : O')) a, ?_⟩
  simpa using map_evalMonoidAlgebra lift (Algebra.linearMap O' K) (fun _ ↦ (1 : O')) a

end TauCeti
