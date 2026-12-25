/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal sums and reindexing of hermitian spaces with an adelic frame

Let $`E` be a CM field. A hermitian space with an adelic frame of signs $`s` on a finite index set
$`\iota` ({name}`TauCeti.FramedHermitianSpace` of $`E` and $`s`) is a pair $`V = (J, x)` of a Gram
matrix $`J \in M_{\iota}(E)` and an adelic frame
$`x \in \operatorname{GL}_{\iota}(E_{\infty}) \times \operatorname{GL}_{\iota}(\mathbb{A}_f)` with
$`x^*(J, x) = \operatorname{diag}(s)` at the infinite places and $`x^* J x = 1` at the finite
places. This file builds new spaces from old ones.

* The *orthogonal sum* $`V \oplus V'` of spaces of signs $`s` on $`\iota` and $`s'` on $`\kappa` is
  the space of signs $`\operatorname{Sum.elim}(s, s')` on $`\iota \oplus \kappa` with the
  block-diagonal Gram matrix $`\operatorname{diag}(J, J')` and the block-diagonal frame
  $`\operatorname{diag}(x, x')`: congruence by a block-diagonal matrix acts blockwise, and the
  concatenated sign matrix is
  $`\operatorname{diag}(\operatorname{diag}(s), \operatorname{diag}(s'))`.
* The *reindexing* of $`V` along $`e : \iota \simeq \kappa` is the space of signs $`s \circ e^{-1}`
  on $`\kappa` whose Gram matrix and frame are those of $`V` with rows and columns reindexed along
  $`e`.

The adelic unitary groups follow: $`(g, g') \mapsto \operatorname{diag}(g, g')` embeds
$`G(s) \times G(s')` in $`G(\operatorname{Sum.elim}(s, s'))`
({forward}`TauCeti.adelicUnitaryGroup.sumHom`), and reindexing identifies $`G(s)` with
$`G(s \circ e^{-1})` ({forward}`TauCeti.adelicUnitaryGroup.reindexEquiv`). Both constructions are
compatible with the moved spaces, the lattices and the rational points:
$`V \cdot g \oplus V' \cdot g' = (V \oplus V') \cdot \operatorname{diag}(g, g')`, the lattice of
$`V \oplus V'` is the product of the lattices, and $`\operatorname{diag}(\gamma, \gamma')` is a
rational point of $`V \oplus V'` for rational points $`\gamma` of $`V` and $`\gamma'` of $`V'`;
reindexing carries the lattice and the rational points of $`V` onto those of the reindexed space.
Two elements of $`U(V \oplus V')` have the same right block of columns exactly when their rational
embeddings differ by $`\operatorname{diag}(x^{-1}(u, x), 1)` with $`u \in U(V)`; for $`V'` a line,
this identifies the coset relation modulo $`U(V)` with equality of last columns.

Orthogonal sums are how split spaces are assembled from hyperbolic planes and a core, and how the
doubled space $`V \oplus V^-` of the doubling method is formed; reindexing reorders the coordinates
of such sums.

## Main definitions

* {forward}`TauCeti.adelicUnitaryGroup.sumHom` of $`E`, $`s` and $`s'`: the block-diagonal embedding
  $`G(s) \times G(s') \to_{*} G(\operatorname{Sum.elim}(s, s'))`.
* {forward}`TauCeti.adelicUnitaryGroup.reindexEquiv` of $`E`, $`e` and $`s`: the isomorphism
  $`G(s) \simeq_{*} G(s \circ e^{-1})`.
* {forward}`TauCeti.FramedHermitianSpace.sum` of $`V` and $`V'`: the orthogonal sum $`V \oplus V'`.
* {forward}`TauCeti.FramedHermitianSpace.reindex` of $`e` and $`V`: the reindexing of $`V` along
  $`e`.

## Main results

* {forward}`TauCeti.adelicUnitaryGroup.fromBlocksGL_mem_iff`:
  $`(\operatorname{diag}(g_{\infty}, g'_{\infty}), \operatorname{diag}(g_f, g'_f))` lies in
  $`G(\operatorname{Sum.elim}(s, s'))` exactly when $`g \in G(s)` and $`g' \in G(s')`, and
  {forward}`TauCeti.adelicUnitaryGroup.reindexGL_mem_iff`: the reindexing of $`g` lies in
  $`G(s \circ e^{-1})` exactly when $`g \in G(s)`.
* {forward}`TauCeti.adelicUnitaryGroup.sumHom_injective`: the block-diagonal embedding is injective.
* {forward}`TauCeti.FramedHermitianSpace.sum_smul`,
  {forward}`TauCeti.FramedHermitianSpace.reindex_smul`: sums and reindexing commute with moving
  spaces.
* {forward}`TauCeti.FramedHermitianSpace.mem_lattice_sum_iff`:
  $`\Lambda_{V \oplus V'} = \Lambda_V \times \Lambda_{V'}`, and
  {forward}`TauCeti.FramedHermitianSpace.mem_lattice_reindex_iff`: the lattice of the reindexed
  space.
* {forward}`TauCeti.FramedHermitianSpace.rationalEmbedding_sum`,
  {forward}`TauCeti.FramedHermitianSpace.map_sumHom_prod_rationalPoints_le`: the block-diagonal
  rational points of $`V \oplus V'`.
* {forward}`TauCeti.FramedHermitianSpace.rationalEmbedding_eq_sumHom_iff`: the converse of
  {forward (full := TauCeti.FramedHermitianSpace.rationalEmbedding_sum)}`rationalEmbedding_sum`, and
  {forward}`TauCeti.FramedHermitianSpace.toCols₂_eq_iff_exists_rationalEmbedding_inv_mul_eq_sumHom`:
  two elements of $`U(V \oplus V')` have the same right block of columns exactly when the quotient
  of their rational embeddings is $`\operatorname{diag}(x^{-1}(u, x), 1)` for some $`u \in U(V)`.
  For $`V'` a line, this identifies the coset relation modulo $`U(V)` with equality of last columns.
* {forward}`TauCeti.FramedHermitianSpace.rationalEmbedding_reindex`,
  {forward}`TauCeti.FramedHermitianSpace.rationalPoints_reindex`: the rational points of the
  reindexed space.

## Attribution

The sum and the reindexing of spaces with an adelic frame are those of the source's sum construction
and the source's reindexing construction in the file
[src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean][ComponentsAndBlockSums] of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the formalization
here is independent of that code. The right-column criterion generalizes the source's last-column
lemma in
[grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean][DeepLevelPoincarePeriod] of
grh-lean (revision [72fead1][grhlean-72fead1]) to an iff and an arbitrary second summand; its code
is adapted from TauCetiProject/TauCeti#50256 by sqrt-of-2.

[ComponentsAndBlockSums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean
[DeepLevelPoincarePeriod]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Block-diagonal and reindexed elements of the adelic unitary groups -/

namespace adelicUnitaryGroup

/-- *Block-diagonal elements of $`G(\operatorname{Sum.elim}(s, s'))`.* A pair of block-diagonal
invertible matrices
$`(\operatorname{diag}(g_{\infty}, g'_{\infty}), \operatorname{diag}(g_f, g'_f))` lies in
$`G(\operatorname{Sum.elim}(s, s'))` exactly when $`(g_{\infty}, g_f) \in G(s)` and
$`(g'_{\infty}, g'_f) \in G(s')`.
-/
theorem fromBlocksGL_mem_iff {s : ι → ℤˣ} {s' : κ → ℤˣ}
    {g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]}
    {g' : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]} :
    (fromBlocksGL (g.1, g'.1), fromBlocksGL (g.2, g'.2)) ∈ adelicUnitaryGroup E (Sum.elim s s') ↔
      g ∈ adelicUnitaryGroup E s ∧ g' ∈ adelicUnitaryGroup E s' := by
  simp only [Subgroup.mem_prod, infiniteAdelicUnitaryGroup,
    diagonal_comp_sumElim (fun u : ℤˣ ↦ ((u : ℤ) : InfiniteAdeleRing E)),
    fromBlocksGL_mem_unitaryGroupOf_iff, finiteAdelicUnitaryGroup, ← unitaryGroupOf_one,
    ← fromBlocks_one]
  exact and_and_and_comm

variable (E) in
/-- The *block-diagonal embedding*
$`(g, g') \mapsto (\operatorname{diag}(g_{\infty}, g'_{\infty}), \operatorname{diag}(g_f, g'_f))` of
$`G(s) \times G(s')` in the adelic unitary group $`G(\operatorname{Sum.elim}(s, s'))` of the
concatenated signs. -/
def sumHom (s : ι → ℤˣ) (s' : κ → ℤˣ) :
    adelicUnitaryGroup E s × adelicUnitaryGroup E s' →* adelicUnitaryGroup E (Sum.elim s s') :=
  MonoidHom.codRestrict
    ((fromBlocksGL.prodMap fromBlocksGL).comp
      ((MulEquiv.prodProdProdComm (GL ι (InfiniteAdeleRing E)) (GL ι 𝔸ᶠ[E])
        (GL κ (InfiniteAdeleRing E)) (GL κ 𝔸ᶠ[E])).toMonoidHom.comp
        ((adelicUnitaryGroup E s).subtype.prodMap (adelicUnitaryGroup E s').subtype)))
    _ fun g ↦ fromBlocksGL_mem_iff.2 ⟨g.1.property, g.2.property⟩

variable {s : ι → ℤˣ} {s' : κ → ℤˣ}

/-- The block-diagonal embedding is
$`(g, g') \mapsto (\operatorname{diag}(g_{\infty}, g'_{\infty}), \operatorname{diag}(g_f, g'_f))`.
-/
@[simp]
theorem coe_sumHom (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (sumHom E s s' g : GL (ι ⊕ κ) (InfiniteAdeleRing E) × GL (ι ⊕ κ) 𝔸ᶠ[E]) =
      (fromBlocksGL ((g.1 : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1,
          (g.2 : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).1),
        fromBlocksGL ((g.1 : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2,
          (g.2 : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).2)) :=
  (rfl)

/-- The infinite component of a block-diagonal pair depends only on the infinite components of
its summands. -/
theorem infinitePart_sumHom_congr {g g' : adelicUnitaryGroup E s}
    {h h' : adelicUnitaryGroup E s'} (hg : infinitePart E s g = infinitePart E s g')
    (hh : infinitePart E s' h = infinitePart E s' h') :
    infinitePart E _ (sumHom E s s' (g, h)) = infinitePart E _ (sumHom E s s' (g', h')) := by
  apply Subtype.ext
  have hg' := congrArg Subtype.val hg
  have hh' := congrArg Subtype.val hh
  rw [coe_infinitePart, coe_infinitePart] at hg' hh'
  simp only [coe_infinitePart, coe_sumHom, hg', hh']

/-- The block-diagonal embedding $`G(s) \times G(s') \to_{*} G(\operatorname{Sum.elim}(s, s'))` is
injective. -/
theorem sumHom_injective : Function.Injective (sumHom E s s') := by
  intro g h hgh
  rw [Subtype.ext_iff, coe_sumHom, coe_sumHom, Prod.mk.injEq] at hgh
  obtain ⟨h₁₁, h₂₁⟩ := Prod.mk.inj (fromBlocksGL_injective hgh.1)
  obtain ⟨h₁₂, h₂₂⟩ := Prod.mk.inj (fromBlocksGL_injective hgh.2)
  exact Prod.ext (Subtype.ext (Prod.ext h₁₁ h₁₂)) (Subtype.ext (Prod.ext h₂₁ h₂₂))

/-- *Reindexed elements of $`G(s \circ e^{-1})`.* Reindexing a pair of invertible matrices along
$`e : \iota \simeq \kappa` gives an element of $`G(s \circ e^{-1})` exactly when the pair lies in
$`G(s)`. -/
theorem reindexGL_mem_iff (e : ι ≃ κ) {g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]} :
    (e.reindexGL _ g.1, e.reindexGL _ g.2) ∈ adelicUnitaryGroup E (s ∘ e.symm) ↔
      g ∈ adelicUnitaryGroup E s := by
  -- the sign matrix of `s ∘ e.symm` is the reindexed sign matrix of `s`
  have hs : (diagonal fun i ↦ (((s ∘ e.symm) i : ℤ) : InfiniteAdeleRing E)) =
      reindex e e (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) := by
    simp only [reindex_apply, submatrix_diagonal_equiv, Function.comp_def]
  rw [Subgroup.mem_prod, Subgroup.mem_prod, infiniteAdelicUnitaryGroup, hs,
    Equiv.reindexGL_mem_unitaryGroupOf_iff, finiteAdelicUnitaryGroup,
    ← Equiv.map_reindexGL_unitarySubgroup e, Equiv.mem_map_reindexGL_iff,
    Equiv.reindexGL_symm_apply_reindexGL]

variable (E) in
/-- The isomorphism $`G(s) \simeq_{*} G(s \circ e^{-1})` reindexing both components of an adelic
matrix along $`e : \iota \simeq \kappa`; its inverse reindexes along {lean}`e.symm`. -/
def reindexEquiv (e : ι ≃ κ) (s : ι → ℤˣ) :
    adelicUnitaryGroup E s ≃* adelicUnitaryGroup E (s ∘ e.symm) :=
  MonoidHom.toMulEquiv
    ((((e.reindexGL (InfiniteAdeleRing E)).toMonoidHom.prodMap
      (e.reindexGL 𝔸ᶠ[E]).toMonoidHom).comp (adelicUnitaryGroup E s).subtype).codRestrict _
        fun g ↦ (reindexGL_mem_iff e).2 g.property)
    ((((e.symm.reindexGL (InfiniteAdeleRing E)).toMonoidHom.prodMap
      (e.symm.reindexGL 𝔸ᶠ[E]).toMonoidHom).comp
        (adelicUnitaryGroup E (s ∘ e.symm)).subtype).codRestrict _
        fun g ↦ (reindexGL_mem_iff e).1 (by simp))
    (by ext g : 3 <;> simp) (by ext g : 3 <;> simp)

/-- {lean}`reindexEquiv E e s` reindexes both components along {lean}`e`. -/
@[simp]
theorem coe_reindexEquiv (e : ι ≃ κ) (g : adelicUnitaryGroup E s) :
    (reindexEquiv E e s g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]) =
      (e.reindexGL _ (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1,
        e.reindexGL _ (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2) :=
  (rfl)

/-- The inverse of {lean}`reindexEquiv E e s` reindexes both components along {lean}`e.symm`. -/
@[simp]
theorem coe_reindexEquiv_symm (e : ι ≃ κ) (g : adelicUnitaryGroup E (s ∘ e.symm)) :
    ((reindexEquiv E e s).symm g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      (e.symm.reindexGL _ (g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).1,
        e.symm.reindexGL _ (g : GL κ (InfiniteAdeleRing E) × GL κ 𝔸ᶠ[E]).2) :=
  (rfl)

end adelicUnitaryGroup

/-! ### Orthogonal sums of spaces -/

namespace FramedHermitianSpace

variable {s : ι → ℤˣ} {s' : κ → ℤˣ}

/-- The *orthogonal sum* $`V \oplus V'` of hermitian spaces with an adelic frame of signs {lean}`s`
on {lean}`ι` and $`s'` on {lean}`κ`: the space of signs {lean}`Sum.elim s s'` on
$`\iota \oplus \kappa` with the block-diagonal Gram matrix $`\operatorname{diag}(J, J')` and the
block-diagonal frame $`\operatorname{diag}(x, x')`. -/
def sum (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s') :
    FramedHermitianSpace E (Sum.elim s s') where
  gram := fromBlocks V.gram 0 0 V'.gram
  frame := (fromBlocksGL (V.frame.1, V'.frame.1), fromBlocksGL (V.frame.2, V'.frame.2))
  -- congruence by `diag(x, x′)` is blockwise, and the blocks are the frame equations of `V`, `V′`
  star_mul_gram_mul_fst := by
    simp only [coe_fromBlocksGL, fromBlocks_map, Matrix.map_zero _ (map_zero _),
      star_eq_conjTranspose, conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks]
    rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, V.star_mul_gram_mul_fst,
      V'.star_mul_gram_mul_fst,
      diagonal_comp_sumElim (fun u : ℤˣ ↦ ((u : ℤ) : InfiniteAdeleRing E))]
  star_mul_gram_mul_snd := by
    simp only [coe_fromBlocksGL, fromBlocks_map, Matrix.map_zero _ (map_zero _),
      star_eq_conjTranspose, conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks]
    rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, V.star_mul_gram_mul_snd,
      V'.star_mul_gram_mul_snd, fromBlocks_one]

variable (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')

/-- The Gram matrix of $`V \oplus V'` is $`\operatorname{diag}(J, J')`. -/
@[simp]
theorem gram_sum : (V.sum V').gram = fromBlocks V.gram 0 0 V'.gram :=
  (rfl)

/-- The frame of $`V \oplus V'` is $`\operatorname{diag}(x, x')`, in both components. -/
@[simp]
theorem frame_sum :
    (V.sum V').frame =
      (fromBlocksGL (V.frame.1, V'.frame.1), fromBlocksGL (V.frame.2, V'.frame.2)) :=
  (rfl)

/-- *Moving an orthogonal sum blockwise*:
$`(V \oplus V') \cdot \operatorname{diag}(g, g') = V \cdot g \oplus V' \cdot g'`. -/
theorem sum_smul (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s') :
    MulOpposite.op (adelicUnitaryGroup.sumHom E s s' (g, g')) • V.sum V' =
      (MulOpposite.op g • V).sum (MulOpposite.op g' • V') := by
  refine FramedHermitianSpace.ext rfl ?_
  simp only [frame_smul, frame_sum, MulOpposite.unop_op, adelicUnitaryGroup.coe_sumHom,
    Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, ← map_mul]

/-- *The lattice of an orthogonal sum is the product of the lattices*:
$`y \in \Lambda_{V \oplus V'}` exactly when its components on {lean}`ι` and on {lean}`κ` lie in
$`\Lambda_V` and in $`\Lambda_{V'}`. -/
theorem mem_lattice_sum_iff {y : ι ⊕ κ → E} :
    y ∈ (V.sum V').lattice ↔ y ∘ Sum.inl ∈ V.lattice ∧ y ∘ Sum.inr ∈ V'.lattice := by
  simp only [mem_lattice_iff, frame_sum, ← map_inv, Prod.inv_mk, coe_fromBlocksGL,
    fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Function.comp_assoc]

/-- *Block-diagonal rational points of an orthogonal sum*: if
$`\delta \in U(\operatorname{diag}(J, J'))` is the block-diagonal matrix
$`\operatorname{diag}(\gamma, \gamma')` of $`\gamma \in U(J)` and $`\gamma' \in U(J')`, its rational
embedding in $`G(\operatorname{Sum.elim}(s, s'))` is the block-diagonal element of the rational
embeddings of {lean}`γ` and $`\gamma'`:
$`\operatorname{diag}(x, x')^{-1} \operatorname{diag}(\gamma, \gamma') \operatorname{diag}(x, x') = \operatorname{diag}(x^{-1} \gamma x, x'^{-1} \gamma' x')`.
-/
theorem rationalEmbedding_sum {δ : unitaryGroupOf (V.sum V').gram} {γ : unitaryGroupOf V.gram}
    {γ' : unitaryGroupOf V'.gram} (hδ : (δ : GL (ι ⊕ κ) E) = fromBlocksGL ((γ : GL ι E), γ')) :
    (V.sum V').rationalEmbedding δ =
      adelicUnitaryGroup.sumHom E s s' (V.rationalEmbedding γ, V'.rationalEmbedding γ') := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
  simp only [coe_rationalEmbedding, frame_sum, hδ, RingHom.map_fromBlocksGL,
    adelicUnitaryGroup.coe_sumHom, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk]

/-- The block-diagonal elements $`\operatorname{diag}(\gamma, \gamma')` with $`\gamma \in \Gamma_V`
and $`\gamma' \in \Gamma_{V'}` are rational points of $`V \oplus V'`. -/
theorem map_sumHom_prod_rationalPoints_le :
    (V.rationalPoints.prod V'.rationalPoints).map (adelicUnitaryGroup.sumHom E s s') ≤
      (V.sum V').rationalPoints := by
  rw [rationalPoints_def, rationalPoints_def, rationalPoints_def]
  rintro _ ⟨⟨_, _⟩, ⟨⟨γ, rfl⟩, ⟨γ', rfl⟩⟩, rfl⟩
  have hδ : fromBlocksGL ((γ : GL ι E), (γ' : GL κ E)) ∈ unitaryGroupOf (V.sum V').gram := by
    rw [gram_sum]
    exact fromBlocksGL_mem_unitaryGroupOf_iff.2 ⟨γ.property, γ'.property⟩
  exact ⟨⟨_, hδ⟩, rationalEmbedding_sum V V' rfl⟩

/-- An element $`k \in U(V \oplus V')` has rational embedding
$`\operatorname{diag}(x^{-1}(u, x), x'^{-1}(u', x'))` exactly when it is the block-diagonal matrix
$`\operatorname{diag}(u, u')` of $`u \in U(V)` and $`u' \in U(V')`: the converse of
{name}`rationalEmbedding_sum`. -/
theorem rationalEmbedding_eq_sumHom_iff (k : unitaryGroupOf (V.sum V').gram)
    (u : unitaryGroupOf V.gram) (u' : unitaryGroupOf V'.gram) :
    (V.sum V').rationalEmbedding k =
        adelicUnitaryGroup.sumHom E s s' (V.rationalEmbedding u, V'.rationalEmbedding u') ↔
      (k : GL (ι ⊕ κ) E) = fromBlocksGL ((u : GL ι E), u') := by
  refine ⟨fun h ↦ ?_, rationalEmbedding_sum V V'⟩
  let k' : unitaryGroupOf (V.sum V').gram := ⟨fromBlocksGL ((u : GL ι E), u'), by
    rw [gram_sum]
    exact fromBlocksGL_mem_unitaryGroupOf_iff.mpr ⟨u.property, u'.property⟩⟩
  -- The underlying matrix of `k'` is `diag(u, u′)` by its definition.
  have hk' : (k' : GL (ι ⊕ κ) E) = fromBlocksGL ((u : GL ι E), u') := rfl
  rw [← hk', (V.sum V').rationalEmbedding_injective (h.trans (rationalEmbedding_sum V V' hk').symm)]

/-- *Right columns index the cosets of $`U(V)`*: elements $`\gamma, \delta \in U(V \oplus V')` have
the same right block of columns exactly when
$`\operatorname{diag}(x, x')^{-1} \gamma^{-1} \delta \operatorname{diag}(x, x') = \operatorname{diag}(x^{-1} u x, 1)`
for some $`u \in U(V)`. -/
theorem toCols₂_eq_iff_exists_rationalEmbedding_inv_mul_eq_sumHom
    (γ δ : unitaryGroupOf (V.sum V').gram) :
    ((γ : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ =
        ((δ : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ ↔
      ∃ u : unitaryGroupOf V.gram,
        ((V.sum V').rationalEmbedding γ)⁻¹ * (V.sum V').rationalEmbedding δ =
          adelicUnitaryGroup.sumHom E s s' (V.rationalEmbedding u, 1) := by
  -- View elements of `U(V ⊕ V′)` in `U(diag(J_V, J_{V′}))`; only the membership proof changes.
  let j (k : unitaryGroupOf (V.sum V').gram) :
      unitaryGroupOf (fromBlocks V.gram 0 0 V'.gram) :=
    ⟨k, by simpa only [gram_sum] using k.property⟩
  rw [unitaryGroupOf.toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl
      V'.isUnit_gram.isRegular.left (j γ) (j δ), MonoidHom.mem_range]
  refine exists_congr fun u ↦ ?_
  rw [← map_inv, ← map_mul, ← map_one V'.rationalEmbedding, rationalEmbedding_eq_sumHom_iff,
    Subtype.ext_iff,
    unitaryGroupOf.coe_fromBlocksInl, eq_comm]
  -- The underlying matrices of `j γ` and `j δ` are those of `γ` and `δ` by definition of `j`.
  rfl

/-! ### Reindexing spaces -/

/-- The *reindexing* of a hermitian space with an adelic frame along $`e : \iota \simeq \kappa`: the
space of signs {lean}`s ∘ e.symm` on {lean}`κ` whose Gram matrix and frame are those of {lean}`V`
with rows and columns reindexed along {lean}`e`. -/
def reindex (e : ι ≃ κ) (V : FramedHermitianSpace E s) : FramedHermitianSpace E (s ∘ e.symm) where
  gram := Matrix.reindex e e V.gram
  frame := (e.reindexGL _ V.frame.1, e.reindexGL _ V.frame.2)
  -- congruence commutes with reindexing, and the reindexed frame equations are those of `V`
  star_mul_gram_mul_fst := by
    rw [← reindex_map, Equiv.star_reindexGL_mul_reindex_mul_reindexGL, V.star_mul_gram_mul_fst,
      reindex_apply, submatrix_diagonal_equiv]
    simp only [Function.comp_def]
  star_mul_gram_mul_snd := by
    rw [← reindex_map, Equiv.star_reindexGL_mul_reindex_mul_reindexGL, V.star_mul_gram_mul_snd,
      reindex_apply, submatrix_one_equiv]

variable (e : ι ≃ κ)

/-- The Gram matrix of the reindexed space is the reindexed Gram matrix. -/
@[simp]
theorem gram_reindex : (V.reindex e).gram = Matrix.reindex e e V.gram :=
  (rfl)

/-- The frame of the reindexed space is the reindexed frame, in both components. -/
@[simp]
theorem frame_reindex : (V.reindex e).frame = (e.reindexGL _ V.frame.1, e.reindexGL _ V.frame.2) :=
  (rfl)

/-- *Reindexing commutes with moving spaces*: the reindexing of $`V \cdot g` is the reindexing of
{lean}`V` moved by the reindexing of {lean}`g`. -/
theorem reindex_smul (g : adelicUnitaryGroup E s) :
    MulOpposite.op (adelicUnitaryGroup.reindexEquiv E e s g) • V.reindex e =
      (MulOpposite.op g • V).reindex e := by
  refine FramedHermitianSpace.ext rfl ?_
  simp only [frame_smul, frame_reindex, MulOpposite.unop_op, adelicUnitaryGroup.coe_reindexEquiv,
    Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, map_mul]

/-- *The lattice of a reindexed space*: $`y \in \Lambda_{\operatorname{reindex}(e, V)}` exactly when
$`y \circ e \in \Lambda_V`. -/
theorem mem_lattice_reindex_iff {y : κ → E} : y ∈ (V.reindex e).lattice ↔ y ∘ e ∈ V.lattice := by
  simp only [mem_lattice_iff, frame_reindex, ← map_inv, Equiv.coe_reindexGL,
    submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply, Function.comp_assoc]
  exact ⟨fun h i ↦ by simpa using h (e i), fun h i ↦ h _⟩

/-- *Rational points of a reindexed space*: if $`\delta \in U(\operatorname{reindex}(e, e, J))` is
the reindexing of $`\gamma \in U(J)`, its rational embedding is the reindexing of the rational
embedding of {lean}`γ`. -/
theorem rationalEmbedding_reindex {δ : unitaryGroupOf (V.reindex e).gram}
    {γ : unitaryGroupOf V.gram} (hδ : (δ : GL κ E) = e.reindexGL E γ) :
    (V.reindex e).rationalEmbedding δ =
      adelicUnitaryGroup.reindexEquiv E e s (V.rationalEmbedding γ) := by
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_)) <;>
  simp [coe_rationalEmbedding, frame_reindex, hδ, Equiv.coe_reindexGL,
    adelicUnitaryGroup.coe_reindexEquiv, submatrix_map]

/-- *The rational points of a reindexed space* are the reindexed rational points:
$`\Gamma_{\operatorname{reindex}(e, V)}` is the image of $`\Gamma_V` under the reindexing
$`G(s) \simeq_{*} G(s \circ e^{-1})`. -/
theorem rationalPoints_reindex :
    (V.reindex e).rationalPoints =
      V.rationalPoints.map (adelicUnitaryGroup.reindexEquiv E e s).toMonoidHom := by
  rw [rationalPoints_def, rationalPoints_def]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨δ, rfl⟩
    -- `δ` is the reindexing of `γ = (e.symm).reindexGL δ ∈ U(J)`
    have hγ : e.symm.reindexGL E δ ∈ unitaryGroupOf V.gram := by
      rw [← Equiv.reindexGL_mem_unitaryGroupOf_iff (e := e), Equiv.reindexGL_apply_symm_reindexGL,
        ← gram_reindex]
      exact δ.property
    exact ⟨V.rationalEmbedding ⟨_, hγ⟩, ⟨_, rfl⟩,
      (V.rationalEmbedding_reindex e (Equiv.reindexGL_apply_symm_reindexGL e E δ).symm).symm⟩
  · rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    have hδ : e.reindexGL E γ ∈ unitaryGroupOf (V.reindex e).gram := by
      rw [gram_reindex, Equiv.reindexGL_mem_unitaryGroupOf_iff]
      exact γ.property
    exact ⟨⟨_, hδ⟩, V.rationalEmbedding_reindex e rfl⟩

end FramedHermitianSpace

end TauCeti
