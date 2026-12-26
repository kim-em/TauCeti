/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
public import TauCeti.RepresentationTheory.Induction.Eigenvector
import scripts.DocRoles

set_option doc.verso true

/-!
# Parabolic eigenvectors from Hall-algebra determinant-character products

For a finite field $`k`, a finite index type $`n`, a finite linear order $`\iota`, a ranking
$`b : n \to \iota`, and characters $`\chi : \iota \to \operatorname{MulChar}(k, \mathbb{C})`,
conjugating the Hall-algebra determinant-character product gives the class function induced
({name (full := Subgroup.indClassFun)}`indClassFun`) from the block-triangular group
{name}`TauCeti.blockTriangularGroup` of $`b` of the inverse of the character
{name}`TauCeti.BlockTriangularGroup.detProdChar` of $`b` and the unit homomorphisms
$`(\chi_a)^\times`
({name}`TauCeti.HallAlgebra.star_toClassFunction_prod_rankPart_detChar`). Combining this with
{name}`Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section` extracts a nonzero
parabolic {name (full := TauCeti.BlockTriangularGroup.detProdChar)}`detProdChar`-eigenvector from
any nonvanishing conjugate character sum.

## Main results

* {forward}`TauCeti.HallAlgebra.exists_parabolic_eigenvector_section`: parabolic
  {name (full := TauCeti.BlockTriangularGroup.detProdChar)}`detProdChar`-eigenvector extraction
  along a section of a monoid homomorphism $`\varphi` from $`H` to $`\operatorname{GL}_n(k)`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
  in grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC): the source's lemma producing a reindexed eigenvector from a nonvanishing finite sum.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k ι : Type*} [Field k] [Finite k] [Fintype ι] [LinearOrder ι]

/-- Nonvanishing of the conjugate Hall-algebra determinant-character sum along a section {lean}`s`
of {lean}`φ : H →* GL n k` on a {lean}`φ.ker`-fixed vector {lean}`x` produces a nonzero
{lean}`(blockTriangularGroup k b)`- eigenvector in the cyclic {lean}`H`-span of {lean}`x` with
eigencharacter {name (full := TauCeti.BlockTriangularGroup.detProdChar)}`detProdChar`. -/
theorem exists_parabolic_eigenvector_section {n H V : Type*} [Fintype n] [DecidableEq n]
    [Fintype (GL n k)] [Group H] [AddCommMonoid V] [Module ℂ V] (φ : H →* GL n k) {s : GL n k → H}
    (hs : ∀ g : GL n k, φ (s g) = g) (ρ : Representation ℂ H V) {x : V}
    (hx : ∀ u ∈ φ.ker, ρ u x = x) (b : n → ι) (χ : ι → MulChar k ℂ)
    (hne : ∑ g : GL n k,
        star (((∏ a : ι, rankPart (Fintype.card {i // b i = a})
          (χ a).detChar).toClassFunction n).val g) • ρ (s g) x ≠ 0) :
    ∃ y ∈ Submodule.span ℂ (Set.range fun h : H ↦ ρ h x), y ≠ 0 ∧
      ∀ (h : H) (hh : φ h ∈ blockTriangularGroup k b),
        ρ h y = (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) ⟨φ h, hh⟩ : ℂ) • y
    := by
  simp_rw [star_toClassFunction_prod_rankPart_detChar] at hne
  exact Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section
    φ hs ρ hx (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom)) hne

end TauCeti.HallAlgebra
