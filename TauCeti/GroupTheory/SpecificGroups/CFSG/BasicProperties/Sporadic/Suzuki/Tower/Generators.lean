/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Suzuki
import scripts.DocRoles

set_option doc.verso true

/-!
# The generators and relators of the presented group of $`\operatorname{Suz}` as words

The transcribed presentation {name}`TauCeti.Sporadic.suzPresentation` of the sporadic Suzuki group
has seven generators $`a, \ldots, g`, all of them involutions, and thirty-four relators. This file
names the generators by an index in {lean}`Fin 7` and lists the relators as words in these indices,
the form in which a ranked coset enumeration
({name (scope := "TauCeti.GroupTheory.Coset.RankedEnumeration")}`TauCeti.RankedCosetEnumeration`)
over a subset of the generators takes them.

Every generator is an involution, so the two relators $`a^{-1}(cd)^4` and $`a^{-1}(fg)^2` are listed
as the words $`acdcdcdcd` and $`afgfg`, without inverse letters. Coset enumerations over this
presentation therefore need no letters for inverses.

## Main definitions

* {forward}`TauCeti.Sporadic.suzGen`: the generator of index
  {forward_lean (ns := TauCeti.Sporadic)}`(i : Fin 7)` of the presented group.
* {forward}`TauCeti.Sporadic.suzRelatorWords`: the thirty-four relators as words in the generators.

## Main results

* {forward}`TauCeti.Sporadic.closure_range_suzGen`: the generators generate the presented group.
* {forward}`TauCeti.Sporadic.prod_map_suzGen_eq_one`: each relator word has product one.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., _ATLAS of Finite Group Representations_, version 3,
  $`\operatorname{Suz}`, for the presentation transcribed in
  {name}`TauCeti.Sporadic.suzPresentation`.
-/

public section

namespace TauCeti.Sporadic

/-- The generator of index {lean}`i` of the presented group of $`\operatorname{Suz}`: the generators
$`a`, $`b`, $`c`, $`d`, $`e`, $`f`, $`g` of the source have the indices $`0, \ldots, 6`. -/
def suzGen (i : Fin 7) : suzPresentation.Group :=
  PresentedGroup.of (i.cast suzPresentation_generatorCount.symm)

/-- The generator of index {lean}`i` is the generator of the presentation with the same index. -/
theorem suzGen_def (i : Fin 7) :
    suzGen i = PresentedGroup.of (i.cast suzPresentation_generatorCount.symm) := (rfl)

/-- The seven generators generate the presented group of $`\operatorname{Suz}`. -/
theorem closure_range_suzGen : Subgroup.closure (Set.range suzGen) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.cast suzPresentation_generatorCount, rfl⟩

/-- The thirty-four relators of {name}`TauCeti.Sporadic.suzPresentation` as words in the indices of
the generators, in the order of the transcription: the seven squares, the seven relators of the
edges of the two Coxeter paths, the fourteen commutation relators, and the six additional relators.
The inverse of $`a` in the two relators $`a^{-1}(cd)^4` and $`a^{-1}(fg)^2` is written as $`a`,
which is an involution. -/
@[expose]
def suzRelatorWords : List (List (Fin 7)) :=
  [[0, 0], [1, 1], [2, 2], [3, 3], [4, 4], [5, 5], [6, 6], [0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
   [1, 2, 1, 2, 1, 2], [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3], [3, 4, 3, 4, 3, 4],
   [1, 5, 1, 5, 1, 5], [5, 6, 5, 6, 5, 6, 5, 6], [6, 1, 6, 1, 6, 1], [0, 2, 0, 2],
   [0, 3, 0, 3], [0, 4, 0, 4], [0, 5, 0, 5], [0, 6, 0, 6], [1, 3, 1, 3], [1, 4, 1, 4],
   [2, 4, 2, 4], [2, 5, 2, 5], [2, 6, 2, 6], [3, 5, 3, 5], [3, 6, 3, 6], [4, 5, 4, 5],
   [4, 6, 4, 6], [0, 2, 3, 2, 3, 2, 3, 2, 3], [0, 5, 6, 5, 6],
   [0, 1, 2, 5, 0, 1, 2, 5, 0, 1, 2, 5, 0, 1, 2, 5, 0, 1, 2, 5],
   [1, 5, 6, 1, 5, 6, 1, 5, 6, 1, 5, 6, 1, 5, 6],
   [1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2,
    3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 4, 1, 2, 3, 2, 3, 1, 2, 3,
    2, 3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 3, 2, 3, 4],
   [0, 1, 2, 6, 0, 1, 2, 6, 0, 1, 2, 6, 0, 1, 2, 6, 0, 1, 2, 6]]

/-- Each relator word has product one in the presented group of $`\operatorname{Suz}`. -/
theorem prod_map_suzGen_eq_one : ∀ w ∈ suzRelatorWords, (w.map suzGen).prod = 1 := by
  have key := suzPresentation.eval_of_eq_one
  simp only [suzPresentation_transcribed, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Relator.eval_pow, Relator.eval_mul, Relator.eval_inv,
    Relator.eval_gen, pow_succ, pow_zero, one_mul, mul_assoc] at key
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34⟩ := key
  -- The generator `a` is an involution, so its inverse in the two relators `a⁻¹(cd)⁴` and
  -- `a⁻¹(fg)²` is `a` itself.
  rw [inv_eq_of_mul_eq_one_right h1] at h29 h30
  simp only [suzRelatorWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, suzGen_def]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34⟩

end TauCeti.Sporadic
