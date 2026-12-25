/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary groups of an orthogonal sum of forms

The orthogonal sum of sesquilinear forms with Gram matrices $`A` (on $`m`) and $`D` (on $`n`) is the
form on $`m \oplus n` with the block-diagonal Gram matrix $`\operatorname{fromBlocks}(A, 0, 0, D)`;
for diagonal forms it is the diagonal form of the concatenated entries
({name}`Matrix.diagonal_comp_sumElim`). Congruence by a block-diagonal matrix acts blockwise:
$`\operatorname{diag}(x, y)^H \cdot \operatorname{diag}(A, D) \cdot \operatorname{diag}(x, y) = \operatorname{diag}(x^H \cdot A \cdot x, y^H \cdot D \cdot y)`
({name}`Matrix.conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks`). Hence a block-diagonal
invertible matrix $`\operatorname{diag}(g, h)` preserves the sum of the forms exactly when $`g`
preserves the form of $`A` and $`h` that of $`D`
({forward}`Matrix.fromBlocksGL_mem_unitaryGroupOf_iff`).

For $`A = 1` and $`D = 1` this underlies the block-diagonal sum of unitary matrices
{name (scope := "TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block")}`Matrix.UnitaryGroup.sum`, and
for $`A = 1`, $`D = -1` the embedding of $`U(p) \times U(q)` in $`U(p, q)`
({name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup")}`TauCeti.Matrix.indefiniteUnitaryGroup.fromBlocksHom`).
Over a CM field it gives the block-diagonal elements of the adelic unitary group of an orthogonal
sum of hermitian spaces.

The block-diagonal embedding {forward}`Matrix.unitaryGroupOf.fromBlocksHom` sends $`(g, h)` to
$`\operatorname{diag}(g, h)`, with left and right factor embeddings
{forward (full := Matrix.unitaryGroupOf.fromBlocksInl)}`fromBlocksInl`
($`g \mapsto \operatorname{diag}(g, 1)`) and
{forward (full := Matrix.unitaryGroupOf.fromBlocksInr)}`fromBlocksInr`
($`h \mapsto \operatorname{diag}(1, h)`). The image of
{forward (full := Matrix.unitaryGroupOf.fromBlocksHom)}`fromBlocksHom` consists of the elements
whose off-diagonal blocks vanish. When $`D` (respectively $`A`) is left-regular, an element of
$`U(\operatorname{diag}(A, D))` lies in the image of
{forward (full := Matrix.unitaryGroupOf.fromBlocksInl)}`fromBlocksInl` (respectively
{forward (full := Matrix.unitaryGroupOf.fromBlocksInr)}`fromBlocksInr`) exactly when its second
(respectively first) block of columns is that of the identity matrix: the remaining off-diagonal
block is killed by $`D` (respectively $`A`) in the form-preservation equation.

## Main definitions

* {forward}`Matrix.unitaryGroupOf.fromBlocksHom` of $`A` and $`D`: the block-diagonal embedding
  $`U(A) \times U(D) \to U(\operatorname{diag}(A, D))` (a monoid homomorphism).
* {forward}`Matrix.unitaryGroupOf.fromBlocksInl` of $`A` and $`D`: the left factor embedding
  $`g \mapsto \operatorname{diag}(g, 1)`.
* {forward}`Matrix.unitaryGroupOf.fromBlocksInr` of $`A` and $`D`: the right factor embedding
  $`h \mapsto \operatorname{diag}(1, h)`.

## Main results

* {forward}`Matrix.fromBlocksGL_mem_unitaryGroupOf_iff`: $`\operatorname{diag}(g, h)` preserves
  $`\operatorname{diag}(A, D)` exactly when $`g` preserves $`A` and $`h` preserves $`D`.
* {forward}`Matrix.mem_unitaryGroupOf_fromBlocks_iff`: an element of
  $`\operatorname{GL} (m \oplus n) R` preserves $`\operatorname{diag}(A, D)` exactly when the four
  blocks of the form-preservation equation hold.
* {forward}`Matrix.unitaryGroupOf.mem_range_fromBlocksHom_iff`: the image of
  {forward (full := Matrix.unitaryGroupOf.fromBlocksHom)}`fromBlocksHom` consists of the elements
  whose off-diagonal blocks vanish.
* {forward}`Matrix.unitaryGroupOf.mem_range_fromBlocksInl_iff`: for left-regular $`D`, the image of
  {forward (full := Matrix.unitaryGroupOf.fromBlocksInl)}`fromBlocksInl` consists of the elements
  whose second block of columns is that of $`1`.
* {forward}`Matrix.unitaryGroupOf.mem_range_fromBlocksInr_iff`: for left-regular $`A`, the image of
  {forward (full := Matrix.unitaryGroupOf.fromBlocksInr)}`fromBlocksInr` consists of the elements
  whose first block of columns is that of $`1`.
* {forward}`Matrix.unitaryGroupOf.toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl`: for left-regular
  $`D`, $`g` and $`h` have the same second block of columns if and only if $`g^{-1} \cdot h` lies in
  the image of {forward (full := Matrix.unitaryGroupOf.fromBlocksInl)}`fromBlocksInl`.
* {forward}`Matrix.unitaryGroupOf.quotientFromBlocksInlEquiv`: the left cosets of the image of
  {forward (full := Matrix.unitaryGroupOf.fromBlocksInl)}`fromBlocksInl` are equivalent to the
  attainable second blocks of columns. For a one-dimensional second summand these are last columns,
  so a sum over cosets can be indexed by last columns without counting any column twice.
* {forward}`Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one`,
  {forward}`Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul`,
  {forward}`Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₁`,
  {forward}`Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₂`: algebraic identities for
  $`w \cdot \operatorname{fromBlocksInl}(A, D, g) \cdot w^{-1} - 1` and its action on
  {name}`Matrix.toCols₁` of $`w` and {name}`Matrix.toCols₂` of $`w`.
* {forward}`Matrix.unitaryGroupOf.sub_one_mul_toCols₂_eq_zero_iff_exists_conj_fromBlocksInl`: for
  left-regular $`D`, an element $`g \in U(\operatorname{fromBlocks}(A, 0, 0, D))` fixes
  {name}`Matrix.toCols₂` of $`w` if and only if
  $`g = w \cdot \operatorname{fromBlocksInl}(A, D, y) \cdot w^{-1}` for some $`y \in U(A)`.

## Attribution

The column characterizations
{forward (full := Matrix.unitaryGroupOf.mem_range_fromBlocksInl_iff)}`mem_range_fromBlocksInl_iff`
and
{forward (full := Matrix.unitaryGroupOf.mem_range_fromBlocksInr_iff)}`mem_range_fromBlocksInr_iff`
are adapted from the source's lemma on the range of the left sum embedding and the source's lemma on
the range of the right sum embedding in [src/Lib/Adelic/Unitary/RationalPoints.lean][RationalPoints]
of grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized here from invertible forms over commutative star rings to left-regular forms over
arbitrary star rings.

The coset description
{forward (full := Matrix.unitaryGroupOf.toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl)}`toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl`
and {forward (full := Matrix.unitaryGroupOf.quotientFromBlocksInlEquiv)}`quotientFromBlocksInlEquiv`
follow the last-column criterion lemma of grh-lean in
[grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean][DeepLevelPoincarePeriod] of
the same repository (commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC), stated here for block Gram matrices without an adelic frame; they
are adapted from TauCetiProject/TauCeti#50256 by sqrt-of-2.

The conjugated block-inclusion identities
{forward (full := Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one)}`conj_fromBlocksInl_sub_one`,
{forward (full := Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul)}`conj_fromBlocksInl_sub_one_mul`,
{forward (full := Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₁)}`conj_fromBlocksInl_sub_one_mul_toCols₁`,
{forward (full := Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₂)}`conj_fromBlocksInl_sub_one_mul_toCols₂`,
and
{forward (full := Matrix.unitaryGroupOf.sub_one_mul_toCols₂_eq_zero_iff_exists_conj_fromBlocksInl)}`sub_one_mul_toCols₂_eq_zero_iff_exists_conj_fromBlocksInl`
are adapted from the source's identity for the conjugated left inclusion minus one, its variant
multiplied by a column block, and the source's existence lemma for conjugates of the left inclusion
in [src/New/Appendix/DiscreteSeries/PositionGroup.lean][PositionGroup] of the same repository
(commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from $`\mathbb{C}`, diagonal sign matrices, and
{forward_lean}`n = Unit` to arbitrary star rings and left-regular block forms $`D`.

[RationalPoints]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/RationalPoints.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[DeepLevelPoincarePeriod]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
[PositionGroup]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/PositionGroup.lean
-/

public section

namespace Matrix

open TauCeti

variable {m n R : Type*}

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Ring R] [StarRing R]
  {A : Matrix m m R} {D : Matrix n n R}

/-- *A block-diagonal matrix preserves an orthogonal sum of forms* exactly when its blocks preserve
the summands: $`\operatorname{diag}(g, h) \in U(\operatorname{diag}(A, D))` if and only if
$`g \in U(A)` and $`h \in U(D)`. -/
theorem fromBlocksGL_mem_unitaryGroupOf_iff {g : GL m R} {h : GL n R} :
    fromBlocksGL (g, h) ∈ unitaryGroupOf (fromBlocks A 0 0 D) ↔
      g ∈ unitaryGroupOf A ∧ h ∈ unitaryGroupOf D := by
  simp only [mem_unitaryGroupOf_iff, coe_fromBlocksGL, star_eq_conjTranspose,
    conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks, fromBlocks_inj, true_and]

/-- *Blockwise form preservation for an orthogonal sum*: $`g \in U(\operatorname{diag}(A, D))`
exactly when the four blocks of $`g^H \cdot \operatorname{diag}(A, D) \cdot g`, computed from the
blocks of {lean}`g`, are those of $`\operatorname{diag}(A, D)`. -/
theorem mem_unitaryGroupOf_fromBlocks_iff {g : GL (m ⊕ n) R} :
    g ∈ unitaryGroupOf (fromBlocks A 0 0 D) ↔
      (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ᴴ * A * (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ +
          (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ᴴ * D *
            (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = A ∧
        (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ᴴ * A * (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ +
          (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ᴴ * D *
            (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = 0 ∧
        (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ᴴ * A * (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ +
          (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ᴴ * D *
            (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 ∧
        (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ᴴ * A * (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ +
          (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ᴴ * D *
            (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = D := by
  rw [mem_unitaryGroupOf_iff]
  conv_lhs => rw [star_eq_conjTranspose, ← fromBlocks_toBlocks (g : Matrix (m ⊕ n) (m ⊕ n) R),
    fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, add_zero, zero_add]

namespace unitaryGroupOf

variable (A D)

/-- The *block-diagonal embedding* $`(g, h) \mapsto \operatorname{diag}(g, h)` of
$`U(A) \times U(D)` into the unitary group of the orthogonal sum {lean}`fromBlocks A 0 0 D`. -/
def fromBlocksHom :
    unitaryGroupOf A × unitaryGroupOf D →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  MonoidHom.codRestrict
    (fromBlocksGL.comp ((unitaryGroupOf A).subtype.prodMap (unitaryGroupOf D).subtype)) _
    fun g ↦ fromBlocksGL_mem_unitaryGroupOf_iff.2 ⟨g.1.property, g.2.property⟩

/-- The *left factor embedding* $`g \mapsto \operatorname{diag}(g, 1)` of $`U(A)` into
$`U(\operatorname{fromBlocks}(A, 0, 0, D))`. -/
def fromBlocksInl : unitaryGroupOf A →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  (fromBlocksHom A D).comp (MonoidHom.inl _ _)

/-- The *right factor embedding* $`h \mapsto \operatorname{diag}(1, h)` of $`U(D)` into
$`U(\operatorname{fromBlocks}(A, 0, 0, D))`. -/
def fromBlocksInr : unitaryGroupOf D →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  (fromBlocksHom A D).comp (MonoidHom.inr _ _)

variable {A D}

@[simp]
theorem fromBlocksInl_apply (g : unitaryGroupOf A) :
    fromBlocksInl A D g = fromBlocksHom A D (g, 1) :=
  (rfl)

@[simp]
theorem fromBlocksInr_apply (h : unitaryGroupOf D) :
    fromBlocksInr A D h = fromBlocksHom A D (1, h) :=
  (rfl)

@[simp]
theorem coe_fromBlocksHom (g : unitaryGroupOf A × unitaryGroupOf D) :
    (fromBlocksHom A D g : GL (m ⊕ n) R) = fromBlocksGL (g.1, g.2) :=
  (rfl)

theorem coe_fromBlocksInl (g : unitaryGroupOf A) :
    (fromBlocksInl A D g : GL (m ⊕ n) R) = fromBlocksGL (g, 1) :=
  (rfl)

theorem coe_fromBlocksInr (h : unitaryGroupOf D) :
    (fromBlocksInr A D h : GL (m ⊕ n) R) = fromBlocksGL (1, h) :=
  (rfl)

theorem toBlocks₁₁_fromBlocksHom (a : unitaryGroupOf A) (d : unitaryGroupOf D) :
    ((fromBlocksHom A D (a, d) : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ =
      ((a : GL m R) : Matrix m m R) := by
  simp

theorem toBlocks₂₂_fromBlocksHom (a : unitaryGroupOf A) (d : unitaryGroupOf D) :
    ((fromBlocksHom A D (a, d) : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ =
      ((d : GL n R) : Matrix n n R) := by
  simp

/-- The block-diagonal embedding $`U(A) \times U(D) \to U(\operatorname{diag}(A, D))` (a monoid
homomorphism) is injective. -/
theorem fromBlocksHom_injective : Function.Injective (fromBlocksHom A D) := by
  intro x y hxy
  have h := fromBlocksGL_injective (congrArg Subtype.val hxy)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- The left factor embedding $`U(A) \to U(\operatorname{diag}(A, D))` (a monoid homomorphism) is
injective. -/
theorem fromBlocksInl_injective : Function.Injective (fromBlocksInl A D) :=
  fromBlocksHom_injective.comp fun _ _ h ↦ congrArg Prod.fst h

/-- The right factor embedding $`U(D) \to U(\operatorname{diag}(A, D))` (a monoid homomorphism) is
injective. -/
theorem fromBlocksInr_injective : Function.Injective (fromBlocksInr A D) :=
  fromBlocksHom_injective.comp fun _ _ h ↦ congrArg Prod.snd h

/-- An element of $`U(\operatorname{fromBlocks}(A, 0, 0, D))` lies in the image of
{lean}`fromBlocksHom A D` if and only if both of its off-diagonal blocks vanish. -/
theorem mem_range_fromBlocksHom_iff {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (fromBlocksHom A D).range ↔
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ = 0 ∧
        ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 := by
  refine ⟨by rintro ⟨⟨a, d⟩, rfl⟩; simp, fun h ↦ ?_⟩
  obtain ⟨⟨u, v⟩, huv⟩ := mem_range_fromBlocksGL_iff.2 h
  have hmem := fromBlocksGL_mem_unitaryGroupOf_iff.1 (huv.symm ▸ g.property)
  exact ⟨(⟨u, hmem.1⟩, ⟨v, hmem.2⟩), Subtype.ext huv⟩

/-- If $`g \in U(\operatorname{fromBlocks}(A, 0, 0, D))` has second column block equal to that of
$`1`, then {lean}`D` kills its lower-left block {name}`toBlocks₂₁`. -/
private theorem mul_toBlocks₂₁_eq_zero_of_toCols₂_eq {g : unitaryGroupOf (fromBlocks A 0 0 D)}
    (hcols : ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = fromRows 0 1) :
    D * ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 := by
  obtain ⟨h₁₂, h₂₂⟩ := toCols₂_eq_fromRows_iff.1 hcols
  have h := (mem_unitaryGroupOf_fromBlocks_iff.1 g.property).2.2.1
  simpa [h₁₂, h₂₂] using h

/-- If $`g \in U(\operatorname{fromBlocks}(A, 0, 0, D))` has first column block equal to that of
$`1`, then {lean}`A` kills its upper-right block {name}`toBlocks₁₂`. -/
private theorem mul_toBlocks₁₂_eq_zero_of_toCols₁_eq {g : unitaryGroupOf (fromBlocks A 0 0 D)}
    (hcols : ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = fromRows 1 0) :
    A * ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ = 0 := by
  obtain ⟨h₁₁, h₂₁⟩ := toCols₁_eq_fromRows_iff.1 hcols
  have h := (mem_unitaryGroupOf_fromBlocks_iff.1 g.property).2.1
  simpa [h₁₁, h₂₁] using h

/-- If {lean}`D` is left-regular, an element of $`U(\operatorname{fromBlocks}(A, 0, 0, D))` lies in
the image of {lean}`fromBlocksInl A D` ($`g \mapsto \operatorname{diag}(g, 1)`) if and only if its
second block of columns is that of the identity matrix. -/
theorem mem_range_fromBlocksInl_iff (hD : IsLeftRegular D)
    {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (fromBlocksInl A D).range ↔
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = fromRows 0 1 := by
  refine ⟨?_, fun hcols ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    simp [← fromCols_fromRows_eq_fromBlocks]
  have hblocks := toCols₂_eq_fromRows_iff.1 hcols
  have h₂₁ := Matrix.mul_left_cancel_of_mulVec_injective
    (Matrix.isLeftRegular_iff_mulVec_injective.mp hD)
    ((mul_toBlocks₂₁_eq_zero_of_toCols₂_eq hcols).trans (Matrix.mul_zero D).symm)
  obtain ⟨⟨a, d⟩, had⟩ := mem_range_fromBlocksHom_iff.2 ⟨hblocks.1, h₂₁⟩
  have hd : d = 1 := unitaryGroupOf.ext (by
    rw [← toBlocks₂₂_fromBlocksHom a d, had]; exact hblocks.2)
  exact ⟨a, by rw [fromBlocksInl_apply, ← hd]; exact had⟩

/-- If {lean}`A` is left-regular, an element of $`U(\operatorname{fromBlocks}(A, 0, 0, D))` lies in
the image of {lean}`fromBlocksInr A D` ($`h \mapsto \operatorname{diag}(1, h)`) if and only if its
first block of columns is that of the identity matrix. -/
theorem mem_range_fromBlocksInr_iff (hA : IsLeftRegular A)
    {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (fromBlocksInr A D).range ↔
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = fromRows 1 0 := by
  refine ⟨?_, fun hcols ↦ ?_⟩
  · rintro ⟨d, rfl⟩
    simp [← fromCols_fromRows_eq_fromBlocks]
  have hblocks := toCols₁_eq_fromRows_iff.1 hcols
  have h₁₂ := Matrix.mul_left_cancel_of_mulVec_injective
    (Matrix.isLeftRegular_iff_mulVec_injective.mp hA)
    ((mul_toBlocks₁₂_eq_zero_of_toCols₁_eq hcols).trans (Matrix.mul_zero A).symm)
  obtain ⟨⟨a, d⟩, had⟩ := mem_range_fromBlocksHom_iff.2 ⟨h₁₂, hblocks.2⟩
  have ha : a = 1 := unitaryGroupOf.ext (by
    rw [← toBlocks₁₁_fromBlocksHom a d, had]; exact hblocks.1)
  exact ⟨d, by rw [fromBlocksInr_apply, ← ha]; exact had⟩

/-- If {lean}`D` is left regular, two unitary matrices {lean}`g`, {lean}`h` have the same right
columns exactly when $`g^{-1} \cdot h` lies in the embedded first summand. -/
theorem toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl (hD : IsLeftRegular D)
    (g h : unitaryGroupOf (fromBlocks A 0 0 D)) :
    ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ =
        ((h : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ ↔
      g⁻¹ * h ∈ (fromBlocksInl A D).range := by
  rw [mem_range_fromBlocksInl_iff hD, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
    toCols₂_mul]
  -- the identity columns are the right columns of `g⁻¹ * g`
  have hone : fromRows (0 : Matrix m n R) 1 =
      (((g : GL (m ⊕ n) R)⁻¹ : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) *
        ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ := by
    rw [← toCols₂_mul, Units.inv_mul, eq_comm, toCols₂_eq_fromRows_iff]
    exact ⟨toBlocks₁₂_one, toBlocks₂₂_one⟩
  rw [hone]
  constructor
  · intro he
    rw [he]
  · intro he
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using
      (congrArg (((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) * ·) he).symm

/-- If {lean}`D` is left regular, the left cosets of the embedded first summand are equivalent to
the attainable right column blocks. The forward map reads the right columns of a representative. -/
noncomputable def quotientFromBlocksInlEquiv (hD : IsLeftRegular D) :
    unitaryGroupOf (fromBlocks A 0 0 D) ⧸ (fromBlocksInl A D).range ≃
      Set.range fun g : unitaryGroupOf (fromBlocks A 0 0 D) ↦
        ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ :=
  (Quotient.congrRight fun g h ↦ QuotientGroup.leftRel_apply.trans
    (toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl hD g h).symm).trans
    (Setoid.quotientKerEquivRange _)

/-- The equivalence sends the coset of {lean}`g` to the right columns of {lean}`g`. -/
@[simp] theorem coe_quotientFromBlocksInlEquiv_mk (hD : IsLeftRegular D)
    (g : unitaryGroupOf (fromBlocks A 0 0 D)) :
    (quotientFromBlocksInlEquiv hD (QuotientGroup.mk g)).val =
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ :=
  -- `Quotient.congrRight` keeps the representative and `Setoid.quotientKerEquivRange` evaluates
  -- the map on it
  (rfl)

/-- For $`w \in U(\operatorname{fromBlocks}(A, 0, 0, D))` and $`g \in U(A)`,
$`w \cdot \operatorname{diag}(g, 1) \cdot w^{-1} - 1 = w \cdot \operatorname{diag}(g - 1, 0) \cdot w^{-1}`.
-/
theorem conj_fromBlocksInl_sub_one (w : unitaryGroupOf (fromBlocks A 0 0 D))
    (g : unitaryGroupOf A) :
    (((w * fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1 =
      ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) *
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 *
        (((w⁻¹ : unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) := by
  have hblock :
      ((fromBlocksInl A D g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1 =
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 := by
    rw [coe_fromBlocksInl, coe_fromBlocksGL]
    ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  rw [← hblock, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp [Matrix.mul_assoc]

/-- For $`w \in U(\operatorname{fromBlocks}(A, 0, 0, D))` and $`g \in U(A)`,
$`(w \cdot \operatorname{diag}(g, 1) \cdot w^{-1} - 1) \cdot w = w \cdot \operatorname{diag}(g - 1, 0)`.
-/
theorem conj_fromBlocksInl_sub_one_mul (w : unitaryGroupOf (fromBlocks A 0 0 D))
    (g : unitaryGroupOf A) :
    ((((w * fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) =
      ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) *
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 := by
  rw [conj_fromBlocksInl_sub_one w g, Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul,
    Matrix.mul_one]

/-- For $`w \in U(\operatorname{fromBlocks}(A, 0, 0, D))` and $`g \in U(A)`,
$`w \cdot \operatorname{fromBlocksInl}(A, D, g) \cdot w^{-1} - 1` acts on the first column block
{name}`Matrix.toCols₁` of $`w` by right multiplication by $`g - 1`. -/
theorem conj_fromBlocksInl_sub_one_mul_toCols₁ (w : unitaryGroupOf (fromBlocks A 0 0 D))
    (g : unitaryGroupOf A) :
    ((((w * fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ =
      ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ *
        (((g : GL m R) : Matrix m m R) - 1) := by
  rw [← toCols₁_mul, conj_fromBlocksInl_sub_one_mul, toCols₁_mul,
    ← fromCols_fromRows_eq_fromBlocks (((g : GL m R) : Matrix m m R) - 1), toCols₁_fromCols]
  conv_lhs => rw [← fromCols_toCols ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)]
  rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero]

/-- For $`w \in U(\operatorname{fromBlocks}(A, 0, 0, D))` and $`g \in U(A)`, the conjugate
{lean}`w * fromBlocksInl A D g * w⁻¹` fixes the second column block {name}`Matrix.toCols₂` of $`w`.
-/
theorem conj_fromBlocksInl_sub_one_mul_toCols₂ (w : unitaryGroupOf (fromBlocks A 0 0 D))
    (g : unitaryGroupOf A) :
    ((((w * fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = 0 := by
  rw [← toCols₂_mul, conj_fromBlocksInl_sub_one_mul, toCols₂_mul,
    ← fromCols_fromRows_eq_fromBlocks (((g : GL m R) : Matrix m m R) - 1), toCols₂_fromCols,
    fromRows_zero, Matrix.mul_zero]

/-- When {lean}`D` is left-regular, an element $`g \in U(\operatorname{fromBlocks}(A, 0, 0, D))`
fixes {name}`Matrix.toCols₂` of $`w`
({lean}`(((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) * ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = 0`)
if and only if $`g = w \cdot \operatorname{fromBlocksInl}(A, D, y) \cdot w^{-1}` for some
$`y \in U(A)`. -/
theorem sub_one_mul_toCols₂_eq_zero_iff_exists_conj_fromBlocksInl (hD : IsLeftRegular D)
    (w : unitaryGroupOf (fromBlocks A 0 0 D)) {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    (((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = 0 ↔
      ∃ y : unitaryGroupOf A, w * fromBlocksInl A D y * w⁻¹ = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ conj_fromBlocksInl_sub_one_mul_toCols₂ w y⟩
  let W : Matrix (m ⊕ n) (m ⊕ n) R := ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  let G : Matrix (m ⊕ n) (m ⊕ n) R := ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  have hGu : G * W.toCols₂ = W.toCols₂ :=
    sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at hg)
  have hcols : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
      Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = fromRows 0 1 := by
    have hmul : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
        Matrix (m ⊕ n) (m ⊕ n) R) =
        (((w⁻¹ : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
          Matrix (m ⊕ n) (m ⊕ n) R) * (G * W) := by simp [G, W, Matrix.mul_assoc]
    have h1 : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
        Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ =
        (((w⁻¹ : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
          Matrix (m ⊕ n) (m ⊕ n) R) * (G * W.toCols₂) := by
      rw [hmul, toCols₂_mul, toCols₂_mul]
    rw [h1, hGu, ← toCols₂_mul, Subgroup.coe_inv, Units.inv_mul,
      toCols₂_eq_fromRows_iff]
    exact ⟨toBlocks₁₂_one, toBlocks₂₂_one⟩
  obtain ⟨y, hy⟩ := (mem_range_fromBlocksInl_iff hD).2 hcols
  exact ⟨y, by rw [hy]; group⟩

end unitaryGroupOf

end Matrix
