/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K`-highest vectors of representations of $`gl \iota`

Let $`\varepsilon : \iota \to \mathrm{Bool}` be a signature, splitting the indices into two blocks
$`\iota_+ \sqcup \iota_-`. The matrix units $`E(a, b)` with $`\varepsilon a = \varepsilon b` span
the block diagonal subalgebra $`\mathfrak{k} = gl \iota_+ \times gl \iota_-`, the complexified Lie
algebra of the maximal compact subgroup $`U(p) \times U(q)` of the unitary group $`U(p, q)` of the
signature. A map $`l : \iota \to \alpha` to an order fixes the matrix units $`E(a, b)` with
$`l(b) < l(a)` as the raising operators: the root $`e_a - e_b` is positive for $`l`.

A vector $`x` of a representation $`\rho : gl \iota \to \operatorname{End} M` is *$`K`-highest of
weight $`\nu`* for $`\varepsilon` and $`l` ({forward}`TauCeti.IsKHighest`) when each diagonal matrix
unit $`E(a, a)` acts on $`x` by $`\nu a`, and every compact raising operator, $`E(a, b)` with
$`\varepsilon a = \varepsilon b` and $`l(b) < l(a)`, kills $`x`. The zero vector is allowed, so for
a fixed weight these vectors form a subspace ({forward}`TauCeti.isKHighest_zero`,
{forward}`TauCeti.IsKHighest.add`, {forward}`TauCeti.IsKHighest.smul`). This is the condition that
the lowest $`K`-types of discrete series and the joint harmonics of the theta correspondence for
unitary dual pairs are stated with, for the representations on the Fock module of
{module -checked}`TauCeti.Algebra.Lie.GeneralLinear.Oscillator.DualPair`, which are not module
instances because the same space carries two of them.

For a single block and the order reversing the order of the indices, a nonzero $`K`-highest vector
is a highest weight vector of {module}`TauCeti.Algebra.Lie.GeneralLinear.HighestWeight`
({forward}`TauCeti.isGlHighestWeightVector_iff_isKHighest`).

## Main definitions

* {forward_lean (ns := TauCeti)}`IsKHighest ρ ε l ν x`: $`x` is $`K`-highest of weight $`\nu`
  for $`\varepsilon` and the order of $`l`.

## Main results

* {forward}`TauCeti.isKHighest_iff`: the predicate unfolded, with the projections
  {forward}`TauCeti.IsKHighest.map_single_self_apply` and
  {forward}`TauCeti.IsKHighest.map_single_apply_eq_zero`.
* {forward}`TauCeti.isKHighest_zero`, {forward}`TauCeti.IsKHighest.add`,
  {forward}`TauCeti.IsKHighest.smul`: the $`K`-highest vectors of a weight form a subspace.
* {forward}`TauCeti.isGlHighestWeightVector_iff_isKHighest`: highest weight vectors are the nonzero
  $`K`-highest vectors for one block.
* {forward}`TauCeti.IsKHighest.map_apply_of_blockTriangular`: a block-diagonal $`o`-upper-triangular
  matrix $`Y` acts on a $`K`-highest vector (for {forward_lean}`OrderDual.toDual ∘ o`) by
  $`\sum_a \nu(a) \cdot Y(a, a)`.

## References

* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.
* R. Howe, _Transcending classical invariant theory_, J. Amer. Math. Soc. 2 (1989), 535--552.
* The predicate corresponds to the predicate New.HCParam.IsKHighest in
  [src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean][RepresentationsAndCasimirs] of
  grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
* {forward}`TauCeti.IsKHighest.map_apply_of_blockTriangular` is adapted from the corresponding
  triangular action lemma in
  [src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean][HighestVectorExtension] of
  grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0,
  Copyright 2026 Anthropic, PBC), generalized to any commutative ring $`R`, Boolean blocks
  $`\varepsilon : \iota \to \mathrm{Bool}`, entrywise block-diagonal vanishing, and any injective
  ranking $`o : \iota \to \alpha` into a linear order $`\alpha`.

[RepresentationsAndCasimirs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean
[HighestVectorExtension]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section KHighest

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module R M] {α : Type*} [LT α]
  {ρ : Matrix ι ι R →ₗ⁅R⁆ Module.End R M} {ε : ι → Bool} {l : ι → α} {ν : ι → R} {x y : M}

/-- A vector {lean}`x` of a representation {lean}`ρ` of $`gl \iota` is *$`K`-highest of weight
{lean}`ν`* for the signs {lean}`ε` and the order of {lean}`l` when each diagonal matrix unit
$`E(a, a)` acts on {lean}`x` by $`\nu a` and {lean}`x` is killed by every matrix unit $`E(a, b)`
with $`\varepsilon a = \varepsilon b` and $`l(b) < l(a)`: the raising operators for {lean}`l` of the
block diagonal subalgebra of the signature {lean}`ε`. The zero vector is allowed. -/
def IsKHighest (ρ : Matrix ι ι R →ₗ⁅R⁆ Module.End R M) (ε : ι → Bool) (l : ι → α) (ν : ι → R)
    (x : M) : Prop :=
  (∀ a, ρ (single a a 1) x = ν a • x) ∧
    ∀ a b, ε a = ε b → l b < l a → ρ (single a b 1) x = 0

/-- {name}`TauCeti.IsKHighest` unfolded. The predicate is not exposed, so this is how it is
introduced and eliminated outside this file. -/
theorem isKHighest_iff :
    IsKHighest ρ ε l ν x ↔ (∀ a, ρ (single a a 1) x = ν a • x) ∧
      ∀ a b, ε a = ε b → l b < l a → ρ (single a b 1) x = 0 :=
  Iff.rfl

/-- A weight vector of the diagonal matrix units is a weight vector of the diagonal matrices: if
each $`E(a, a)` acts on {lean}`x` by $`\nu a`, then {lean}`diagonal y` acts on {lean}`x` by
{lean}`∑ a, y a * ν a`. -/
theorem map_diagonal_apply_of_map_single_self (hx : ∀ a, ρ (single a a 1) x = ν a • x)
    (y : ι → R) : ρ (diagonal y) x = (∑ a, y a * ν a) • x := by
  rw [← sum_single_eq_diagonal, map_sum, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show single a a (y a) = y a • single a a 1 by simp [smul_single], map_smul,
    LinearMap.smul_apply, hx, smul_smul]

namespace IsKHighest

/-- The diagonal matrix unit $`E(a, a)` acts on a $`K`-highest vector by the {lean}`a`-th entry of
its weight. -/
theorem map_single_self_apply (h : IsKHighest ρ ε l ν x) (a : ι) :
    ρ (single a a 1) x = ν a • x :=
  h.1 a

/-- The compact raising operators kill a $`K`-highest vector. -/
theorem map_single_apply_eq_zero (h : IsKHighest ρ ε l ν x) {a b : ι} (hab : ε a = ε b)
    (hl : l b < l a) : ρ (single a b 1) x = 0 :=
  h.2 a b hab hl

/-- The sum of two $`K`-highest vectors of the same weight is $`K`-highest of that weight. -/
theorem add (hx : IsKHighest ρ ε l ν x) (hy : IsKHighest ρ ε l ν y) :
    IsKHighest ρ ε l ν (x + y) :=
  ⟨fun a ↦ by rw [map_add, hx.1 a, hy.1 a, smul_add],
    fun a b hab hl ↦ by rw [map_add, hx.2 a b hab hl, hy.2 a b hab hl, add_zero]⟩

/-- A multiple of a $`K`-highest vector is $`K`-highest of the same weight. -/
theorem smul (hx : IsKHighest ρ ε l ν x) (c : R) : IsKHighest ρ ε l ν (c • x) :=
  ⟨fun a ↦ by rw [map_smul, hx.1 a, smul_comm], fun a b hab hl ↦ by
    rw [map_smul, hx.2 a b hab hl, smul_zero]⟩

/-- A block-diagonal, {lean}`o`-upper-triangular matrix {lean}`Y` acts on a $`K`-highest vector
{lean}`x` of weight {lean}`ν` (for Boolean blocks {lean}`ε` and the reversed order
{lean}`OrderDual.toDual ∘ o`) by the scalar {lean}`∑ a, ν a * Y a a`. -/
theorem map_apply_of_blockTriangular {α : Type*} [LinearOrder α] {o : ι → α}
    (hx : IsKHighest ρ ε (OrderDual.toDual ∘ o) ν x) (ho : Function.Injective o)
    {Y : Matrix ι ι R} (hY_block : ∀ i j, ε i ≠ ε j → Y i j = 0)
    (hY_tri : Y.BlockTriangular o) :
    ρ Y x = (∑ a : ι, ν a * Y a a) • x := by
  have hdiag_part : ρ (Matrix.diagonal fun a ↦ Y a a) x = (∑ a : ι, ν a * Y a a) • x := by
    simpa only [mul_comm] using
      map_diagonal_apply_of_map_single_self hx.map_single_self_apply (fun a ↦ Y a a)
  have hoff_zero : ρ (Y - Matrix.diagonal fun a ↦ Y a a) x = 0 := by
    have hdecomp : Y - Matrix.diagonal (fun a ↦ Y a a) =
        ∑ a : ι, ∑ b : ι,
          (Y - Matrix.diagonal fun a ↦ Y a a) a b • Matrix.single a b (1 : R) := by
      simpa [Matrix.smul_single] using
        Matrix.matrix_eq_sum_single (Y - Matrix.diagonal fun a ↦ Y a a)
    rw [hdecomp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
    rcases eq_or_ne b a with rfl | hab
    · simp
    · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hab.symm, sub_zero]
      by_cases hsign : ε a = ε b
      · obtain hlt | hgt := (ho.ne hab).lt_or_gt
        · rw [hY_tri hlt, zero_smul]
        · rw [hx.map_single_apply_eq_zero hsign (OrderDual.toDual_lt_toDual.2 hgt), smul_zero]
      · rw [hY_block a b hsign, zero_smul]
  have hsplit : Y = (Y - Matrix.diagonal fun a ↦ Y a a) + Matrix.diagonal fun a ↦ Y a a :=
    (sub_add_cancel Y _).symm
  conv_lhs => rw [hsplit]
  rw [map_add, LinearMap.add_apply, hoff_zero, zero_add, hdiag_part]

end IsKHighest

variable (ρ ε l ν) in
/-- The zero vector is $`K`-highest of every weight. -/
@[simp]
theorem isKHighest_zero : IsKHighest ρ ε l ν 0 :=
  ⟨fun _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

end KHighest

/-! ### Highest weight vectors as $`K`-highest vectors -/

section HighestWeight

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
  {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule (Matrix n n R) M]
  [LieModule R (Matrix n n R) M] {mu : n → R} {v : M}

/-- *Highest weight vectors are the nonzero $`K`-highest vectors for one block.* For the
signature with a single block, every matrix unit is compact, and the raising operators $`E(i, j)`,
$`i < j`, of a highest weight vector are those with $`l(j) < l(i)` for $`l` the order-reversing map
{name}`OrderDual.toDual`. -/
theorem isGlHighestWeightVector_iff_isKHighest :
    IsGlHighestWeightVector mu v ↔
      v ≠ 0 ∧ IsKHighest (LieModule.toEnd R (Matrix n n R) M) (fun _ ↦ true) OrderDual.toDual
        mu v := by
  simp only [isGlHighestWeightVector_iff, isKHighest_iff, LieModule.toEnd_apply_apply,
    OrderDual.toDual_lt_toDual, forall_const]

end HighestWeight

end TauCeti
