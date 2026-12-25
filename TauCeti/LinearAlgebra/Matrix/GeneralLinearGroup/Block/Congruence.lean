/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.upperTriangularCongruenceSubgroup`, `TauCeti.parahoricSubgroup`,
-- `TauCeti.unitriangularSubgroup`, and `Matrix.GeneralLinearGroup.map_surjective`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
-- `TauCeti.BlockTriangularGroup.diagBlocks` reads off the diagonal blocks, and
-- `TauCeti.sumIsRightLeviEquiv` splits them for two blocks.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Two-depth block congruence subgroups and their Levi quotients

Let $`R` be a commutative ring, $`\operatorname{lev} : m \to \alpha` a ranking of the indices of
square matrices by a linear order, and $`J`, $`K` ideals of $`R`. The *block congruence subgroup*
$`P_{\operatorname{lev}}(J, K) \subseteq \operatorname{GL}_m(R)` consists of the invertible matrices
that are block upper triangular for $`\operatorname{lev}` modulo $`K` and block upper unitriangular
for $`\operatorname{lev}` modulo $`J`: the entries below the diagonal blocks lie in $`K \sqcap J`,
and the diagonal blocks are congruent to identity matrices modulo $`J`.

Over the valuation ring $`O` of a nonarchimedean local field with uniformizer $`\varpi`, and for
$`c \ge b \ge 0`, $`c \ge 1`, these are the standard deep levels at $`p` of the theory of ordinary
parts:

* for the identity ranking of a linearly ordered $`m`, $`P_{\operatorname{id}}(\varpi^b, \varpi^c)`
  is the Iwahori level $`\operatorname{Iw}(b, c)` of matrices upper triangular modulo $`\varpi^c`
  with diagonal congruent to $`1` modulo $`\varpi^b`
  ({forward}`TauCeti.blockCongruenceSubgroup_id_eq_inf`);
* for the two blocks of $`m \oplus n` ranked by {name}`Sum.isRight`, so that
  $`g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}`, $`P(\varpi^b, \varpi^c)` consists of the $`g`
  with $`C \equiv 0 \bmod \varpi^c` and $`A \equiv 1`, $`D \equiv 1 \bmod \varpi^b`
  ({forward}`TauCeti.mem_blockCongruenceSubgroup_isRight_iff`); for $`m = n` it is the Siegel level
  $`P(b, c)` of $`\operatorname{GL}_{2n}(O)`, and $`P(0, 1)`, with $`J = \top` and $`K = (\varpi)`,
  is the Siegel parahoric.

The membership condition only involves $`K \sqcap J`, so one may always assume $`K \le J`
({forward}`TauCeti.blockCongruenceSubgroup_inf_right`). Then reducing modulo $`J` and reading off
the diagonal blocks is a homomorphism from $`P_{\operatorname{lev}}(\top, K)` to the Levi factor
$`\prod_a \operatorname{GL}(\{i \mid \operatorname{lev}(i) = a\}, R / J)` whose kernel is
$`P_{\operatorname{lev}}(J, K)`. When $`J` lies in the Jacobson radical, for instance when $`R` is
local and $`J` is proper, invertible matrices lift modulo $`J`, so it is surjective, and

$`P_{\operatorname{lev}}(\top, K) / P_{\operatorname{lev}}(J, K) \simeq_{*} \prod_a \operatorname{GL}(\{i \mid \operatorname{lev}(i) = a\}, R / J)`.

For the two blocks of $`m \oplus n` this reads
$`P(\top, K) / P(J, K) \simeq_{*} \operatorname{GL}_m(R / J) \times \operatorname{GL}_n(R / J)`, the
diamond quotient
$`P(0, c) / P(b, c) \simeq \operatorname{GL}_n(O / \varpi^b) \times \operatorname{GL}_n(O / \varpi^b)`
of the Siegel levels.

## Main declarations

* {forward}`TauCeti.blockCongruenceSubgroup` lev J K: the subgroup $`P_{\operatorname{lev}}(J, K)`
  of $`\operatorname{GL}_m(R)`.
* {forward}`TauCeti.mem_blockCongruenceSubgroup_iff`: membership through the entries.
* {forward}`TauCeti.blockCongruenceSubgroup_mono`: the subgroups grow with both ideals.
* {forward}`TauCeti.finiteIndex_blockCongruenceSubgroup`: $`P_{\operatorname{lev}}(J, K)` has finite
  index when $`R / (K \sqcap J)` is finite.
* {forward}`TauCeti.blockCongruenceSubgroup_top_left_eq_parahoricSubgroup`:
  $`P_{\operatorname{lev}}(\top, K)` is the parahoric congruence subgroup
  {name}`TauCeti.parahoricSubgroup` of the dual ranking.
* {forward}`TauCeti.blockCongruenceSubgroup_id_eq_inf`: the identity ranking gives the Iwahori
  levels.
* {forward}`TauCeti.BlockCongruenceSubgroup.exists_blockUDL`: the Iwahori decomposition of
  $`P_{\operatorname{lev}}(\top, K)` for $`K` in the Jacobson radical, as block upper unitriangular,
  block diagonal, and block lower unitriangular factors, the last one congruent to the identity
  modulo $`K`.
* {forward}`TauCeti.BlockCongruenceSubgroup.diagBlocks`: the diagonal blocks modulo $`J`, with
  kernel $`P_{\operatorname{lev}}(J, K)`
  ({forward}`TauCeti.BlockCongruenceSubgroup.ker_diagBlocks`), surjective for $`J` in the Jacobson
  radical ({forward}`TauCeti.BlockCongruenceSubgroup.diagBlocks_surjective`).
* {forward}`TauCeti.BlockCongruenceSubgroup.quotientEquiv`:
  $`P_{\operatorname{lev}}(\top, K) / P_{\operatorname{lev}}(J, K)` is the Levi factor modulo $`J`.
* {forward}`TauCeti.mem_blockCongruenceSubgroup_isRight_iff`: membership for two blocks, in terms of
  the blocks $`A`, $`C` and $`D`.
* {forward}`TauCeti.BlockCongruenceSubgroup.sumQuotientEquiv`: for two blocks,
  $`P(\top, K) / P(J, K) \simeq_{*} \operatorname{GL}_m(R / J) \times \operatorname{GL}_n(R / J)`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13 (the Siegel levels $`P(b, c)`).
* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, _Potential automorphy over CM fields_, Ann. of Math. 197 (2023), §5.1
  (the Iwahori levels $`\operatorname{Iw}(b, c)`).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

section Ranking

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (lev : m → α)

/-- The *block congruence subgroup* $`P_{\operatorname{lev}}(J, K)` of $`\operatorname{GL}_m(R)`:
the invertible matrices that are block upper triangular for the ranking {lean}`lev` modulo {lean}`K`
and block upper unitriangular for {lean}`lev` modulo {lean}`J`, that is, the intersection of the
preimages of {lean}`blockTriangularGroup (R ⧸ K) lev` and of
{lean}`unitriangularSubgroup lev (R ⧸ J)` under reduction. -/
def blockCongruenceSubgroup (J K : Ideal R) : Subgroup (GL m R) :=
  (blockTriangularGroup (R ⧸ K) lev).comap (GeneralLinearGroup.map (Ideal.Quotient.mk K)) ⊓
    (unitriangularSubgroup lev (R ⧸ J)).comap (GeneralLinearGroup.map (Ideal.Quotient.mk J))

variable {lev} {J J' K K' : Ideal R}

/-- Membership in the block congruence subgroup $`P_{\operatorname{lev}}(J, K)`: the entries below
the diagonal blocks lie in $`K \sqcap J`, and the diagonal blocks are congruent to identity matrices
modulo {lean}`J`.
-/
@[simp]
theorem mem_blockCongruenceSubgroup_iff {g : GL m R} :
    g ∈ blockCongruenceSubgroup lev J K ↔
      (∀ ⦃i j⦄, lev j < lev i → (g : Matrix m m R) i j ∈ K ⊓ J) ∧
        ∀ ⦃i j⦄, lev i = lev j → (g : Matrix m m R) i j - (1 : Matrix m m R) i j ∈ J := by
  simp only [blockCongruenceSubgroup, Subgroup.mem_inf, Subgroup.mem_comap,
    mem_blockTriangularGroup_iff, mem_unitriangularSubgroup, blockUnitriangular_iff,
    BlockTriangular, GeneralLinearGroup.map_apply, Ideal.Quotient.eq_zero_iff_mem,
    ← Matrix.map_one (Ideal.Quotient.mk J) (map_zero _) (map_one _), Matrix.map_apply,
    Ideal.Quotient.eq, Submodule.mem_inf]
  grind

/-- Membership in the block congruence subgroup $`P_{\operatorname{lev}}(J, K)` for $`K \le J`: the
entries below the diagonal blocks lie in {lean}`K`, and the diagonal blocks are congruent to
identity matrices modulo {lean}`J`. -/
theorem mem_blockCongruenceSubgroup_iff_of_le (hKJ : K ≤ J) {g : GL m R} :
    g ∈ blockCongruenceSubgroup lev J K ↔
      (∀ ⦃i j⦄, lev j < lev i → (g : Matrix m m R) i j ∈ K) ∧
        ∀ ⦃i j⦄, lev i = lev j → (g : Matrix m m R) i j - (1 : Matrix m m R) i j ∈ J := by
  rw [mem_blockCongruenceSubgroup_iff, inf_eq_left.mpr hKJ]

/-- The block congruence subgroup only depends on {lean}`K` through $`K \sqcap J`. -/
@[simp]
theorem blockCongruenceSubgroup_inf_right :
    blockCongruenceSubgroup lev J (K ⊓ J) = blockCongruenceSubgroup lev J K := by
  ext g
  simp only [mem_blockCongruenceSubgroup_iff, inf_assoc, inf_idem]

/-- The block congruence subgroup grows with both ideals. -/
theorem blockCongruenceSubgroup_mono (hJ : J ≤ J') (hK : K ≤ K') :
    blockCongruenceSubgroup lev J K ≤ blockCongruenceSubgroup lev J' K' := fun _ hg ↦ by
  rw [mem_blockCongruenceSubgroup_iff] at hg ⊢
  exact ⟨fun _ _ h ↦ inf_le_inf hK hJ (hg.1 h), fun _ _ h ↦ hJ (hg.2 h)⟩

/-- Modulo the unit ideal for the diagonal blocks, the block congruence subgroup is the parahoric
congruence subgroup of the dual ranking: the invertible matrices that are block upper triangular
for {lean}`lev` modulo {lean}`K`. -/
theorem blockCongruenceSubgroup_top_left_eq_parahoricSubgroup :
    blockCongruenceSubgroup lev ⊤ K = parahoricSubgroup (OrderDual.toDual ∘ lev) K := by
  ext g
  simp

/-- Modulo the unit ideal, every invertible matrix lies in the block congruence subgroup. -/
@[simp]
theorem blockCongruenceSubgroup_top_top : blockCongruenceSubgroup lev (⊤ : Ideal R) ⊤ = ⊤ := by
  ext g
  simp

/-- Every invertible block upper triangular matrix lies in $`P_{\operatorname{lev}}(\top, K)`. -/
theorem blockTriangularGroup_le_blockCongruenceSubgroup :
    blockTriangularGroup R lev ≤ blockCongruenceSubgroup lev ⊤ K := fun _ hg ↦
  (mem_blockCongruenceSubgroup_iff_of_le le_top).mpr
    ⟨fun _ _ h ↦ by
      rw [mem_blockTriangularGroup_iff.mp hg h]
      exact zero_mem K, fun _ _ _ ↦ Submodule.mem_top⟩

/-- The block congruence subgroup $`P_{\operatorname{lev}}(J, K)` has finite index in
$`\operatorname{GL}_m(R)` when $`R / (K \sqcap J)` is finite: it contains the kernel of reduction
modulo $`K \sqcap J`. -/
instance finiteIndex_blockCongruenceSubgroup [Finite (R ⧸ K ⊓ J)] :
    (blockCongruenceSubgroup lev J K).FiniteIndex := by
  refine Subgroup.finiteIndex_of_le (H := (GeneralLinearGroup.map (n := m)
    (Ideal.Quotient.mk (K ⊓ J))).ker) fun g hg ↦ ?_
  have hgij (i j : m) : (g : Matrix m m R) i j - (1 : Matrix m m R) i j ∈ K ⊓ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    simpa [Matrix.one_apply, apply_ite] using congr($(MonoidHom.mem_ker.mp hg) i j)
  rw [mem_blockCongruenceSubgroup_iff]
  refine ⟨fun i j h ↦ ?_, fun i j _ ↦ (hgij i j).2⟩
  simpa [Matrix.one_apply_ne (ne_of_apply_ne lev h.ne')] using hgij i j

/-! ### The diagonal blocks modulo $`J` -/

namespace BlockCongruenceSubgroup

/-- For $`K \le J`, the reduction modulo {lean}`J` of an element of
$`P_{\operatorname{lev}}(\top, K)` is block upper triangular for {lean}`lev`. -/
theorem blockTriangular_map_mk (hKJ : K ≤ J) {g : GL m R}
    (hg : g ∈ blockCongruenceSubgroup lev ⊤ K) :
    ((g : Matrix m m R).map (Ideal.Quotient.mk J)).BlockTriangular lev := fun i j h ↦ by
  simpa [Ideal.Quotient.eq_zero_iff_mem] using
    hKJ ((mem_blockCongruenceSubgroup_iff_of_le le_top).mp hg |>.1 h)

/-- For $`K \le J`, reduction modulo {lean}`J` maps $`P_{\operatorname{lev}}(\top, K)` into the
block triangular matrices over $`R / J`. -/
private theorem map_mem_blockTriangularGroup (hKJ : K ≤ J)
    (g : blockCongruenceSubgroup lev ⊤ K) :
    GeneralLinearGroup.map (Ideal.Quotient.mk J) (g : GL m R) ∈
      blockTriangularGroup (R ⧸ J) lev :=
  mem_blockTriangularGroup_iff.mpr (blockTriangular_map_mk hKJ g.property)

variable (lev) in
/-- The *diagonal blocks modulo {lean}`J`* of an element of $`P_{\operatorname{lev}}(\top, K)`, for
$`K \le J`: the projection onto the Levi factor
$`\prod_a \operatorname{GL}(\{i \mid \operatorname{lev}(i) = a\}, R / J)`, through reduction modulo
{lean}`J`. -/
def diagBlocks (hKJ : K ≤ J) :
    blockCongruenceSubgroup lev ⊤ K →* ((a : α) → GL {i // lev i = a} (R ⧸ J)) :=
  (BlockTriangularGroup.diagBlocks (R ⧸ J) lev).comp
    (((GeneralLinearGroup.map (Ideal.Quotient.mk J)).domRestrict
      (blockCongruenceSubgroup lev ⊤ K)).codRestrict _ fun g ↦ by
        simpa only [MonoidHom.domRestrict_apply] using map_mem_blockTriangularGroup hKJ g)

/-- The diagonal block {lean}`a` modulo {lean}`J` is the diagonal block {lean}`a`, reduced modulo
{lean}`J`. -/
@[simp]
theorem coe_diagBlocks_apply (hKJ : K ≤ J) (g : blockCongruenceSubgroup lev ⊤ K) (a : α) :
    (diagBlocks lev hKJ g a : Matrix {i // lev i = a} {i // lev i = a} (R ⧸ J)) =
      (((g : GL m R) : Matrix m m R).toSquareBlock lev a).map (Ideal.Quotient.mk J) := by
  rw [diagBlocks, MonoidHom.comp_apply, BlockTriangularGroup.diagBlocks_apply,
    BlockTriangularGroup.coe_diagBlock]
  ext i j
  simp [toSquareBlock_def]

/-- The kernel of the diagonal blocks modulo {lean}`J` is $`P_{\operatorname{lev}}(J, K)`. -/
theorem ker_diagBlocks (hKJ : K ≤ J) :
    (diagBlocks lev hKJ).ker =
      (blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K) := by
  ext g
  have hg := (mem_blockCongruenceSubgroup_iff_of_le le_top).mp g.property
  rw [diagBlocks, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    BlockTriangularGroup.mem_ker_diagBlocks_iff, Subgroup.mem_subgroupOf,
    mem_blockCongruenceSubgroup_iff_of_le hKJ]
  simp only [MonoidHom.codRestrict_apply, MonoidHom.domRestrict_apply,
    GeneralLinearGroup.map_apply,
    ← Matrix.map_one (Ideal.Quotient.mk J) (map_zero _) (map_one _), Matrix.map_apply,
    Ideal.Quotient.eq]
  exact ⟨fun h ↦ ⟨hg.1, h⟩, fun h ↦ h.2⟩

/-- For $`K \le J`, the block congruence subgroup $`P_{\operatorname{lev}}(J, K)` is normal in
$`P_{\operatorname{lev}}(\top, K)`. -/
theorem normal_subgroupOf (hKJ : K ≤ J) :
    ((blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K)).Normal :=
  ker_diagBlocks (lev := lev) hKJ ▸ (diagBlocks lev hKJ).normal_ker

/-- If {lean}`J` lies in the Jacobson radical, the diagonal blocks modulo {lean}`J` are arbitrary:
every element of the Levi factor over $`R / J` is the diagonal blocks modulo {lean}`J` of some
element of $`P_{\operatorname{lev}}(\top, K)`. -/
theorem diagBlocks_surjective [Finite α] (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R) :
    Function.Surjective (diagBlocks lev hKJ) := by
  have := Fintype.ofFinite α
  have := isLocalHom_of_le_jacobson hJ
  intro h
  choose l hl using fun a ↦
    GeneralLinearGroup.map_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (h a)
  set x := BlockTriangularGroup.blockDiagonalHom R lev l
  have hx : (x : GL m R) ∈ blockCongruenceSubgroup lev ⊤ K :=
    blockTriangularGroup_le_blockCongruenceSubgroup x.property
  refine ⟨⟨x, hx⟩, funext fun a ↦ Units.ext ?_⟩
  have hxa := congrFun (BlockTriangularGroup.diagBlocks_blockDiagonalHom l) a
  rw [BlockTriangularGroup.diagBlocks_apply] at hxa
  rw [coe_diagBlocks_apply, ← hl a, ← hxa]
  ext i j
  simp [x]

/-- If $`K \le J` and {lean}`J` lies in the Jacobson radical, the diagonal blocks modulo {lean}`J`
identify the quotient of $`P_{\operatorname{lev}}(\top, K)` by $`P_{\operatorname{lev}}(J, K)` with
the Levi factor $`\prod_a \operatorname{GL}(\{i \mid \operatorname{lev}(i) = a\}, R / J)`. The
normality of $`P_{\operatorname{lev}}(J, K)` is
{name}`TauCeti.BlockCongruenceSubgroup.normal_subgroupOf`. -/
noncomputable def quotientEquiv [Finite α] (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R)
    [((blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K)).Normal] :
    blockCongruenceSubgroup lev ⊤ K ⧸
        (blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K) ≃*
      ((a : α) → GL {i // lev i = a} (R ⧸ J)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_diagBlocks hKJ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (diagBlocks_surjective hKJ hJ))

/-- The identification of the quotient sends a class to the diagonal blocks modulo {lean}`J` of a
representative. -/
@[simp]
theorem quotientEquiv_mk [Finite α] (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R)
    [((blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K)).Normal]
    (g : blockCongruenceSubgroup lev ⊤ K) :
    quotientEquiv hKJ hJ (g : blockCongruenceSubgroup lev ⊤ K ⧸
        (blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K)) =
      diagBlocks lev hKJ g :=
  (rfl)

end BlockCongruenceSubgroup

open BlockCongruenceSubgroup in
/-- If $`K \le J` and {lean}`J` lies in the Jacobson radical, the index of
$`P_{\operatorname{lev}}(J, K)` in $`P_{\operatorname{lev}}(\top, K)` is the order of the Levi
factor $`\prod_a \operatorname{GL}(\{i \mid \operatorname{lev}(i) = a\}, R / J)`. -/
theorem relIndex_blockCongruenceSubgroup [Finite α] (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R) :
    (blockCongruenceSubgroup lev J K).relIndex (blockCongruenceSubgroup lev ⊤ K) =
      Nat.card ((a : α) → GL {i // lev i = a} (R ⧸ J)) := by
  rw [Subgroup.relIndex, ← ker_diagBlocks hKJ, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (diagBlocks_surjective hKJ hJ), Subgroup.card_top]

/-! ### The Iwahori decomposition -/

namespace BlockCongruenceSubgroup

/-- *Iwahori decomposition of $`P_{\operatorname{lev}}(\top, K)`.* If {lean}`K` lies in the Jacobson
radical, every element of $`P_{\operatorname{lev}}(\top, K)` is a product $`U \cdot D \cdot N` of a
block upper unitriangular matrix $`U`, a block diagonal matrix $`D` with unit determinant, and a
block lower unitriangular matrix $`N` whose entries below the diagonal blocks lie in {lean}`K`. For
the identity ranking, this refines the two-factor Iwahori factorization
{name}`TauCeti.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul`. -/
theorem exists_blockUDL (hK : K ≤ Ring.jacobson R) {q : GL m R}
    (hq : q ∈ blockCongruenceSubgroup lev ⊤ K) :
    ∃ U D N : Matrix m m R, U.BlockUnitriangular lev ∧ D.BlockTriangular lev ∧
      D.BlockTriangular (OrderDual.toDual ∘ lev) ∧ N.BlockUnitriangular (OrderDual.toDual ∘ lev) ∧
      (∀ ⦃i j⦄, lev j < lev i → N i j ∈ K) ∧ IsUnit D.det ∧ (q : Matrix m m R) = U * D * N := by
  have := isLocalHom_of_le_jacobson hK
  set f := (Ideal.Quotient.mk K).mapMatrix (m := m)
  -- Modulo `K`, `q` is block upper triangular for `lev`, with unit determinant.
  have hqK : (f q).BlockTriangular lev := blockTriangular_map_mk le_rfl hq
  have hqdet : IsUnit (f q).det := by
    rw [← RingHom.map_det]
    exact (isUnits_det_units q).map _
  -- The ranking `toDual ∘ toDual ∘ lev` orders blocks as `lev` does.
  have hlt {i j : m} :
      (OrderDual.toDual ∘ OrderDual.toDual ∘ lev) j <
        (OrderDual.toDual ∘ OrderDual.toDual ∘ lev) i ↔ lev j < lev i :=
    OrderDual.toDual_lt_toDual.trans OrderDual.toDual_lt_toDual
  -- The block `LDU` factorization for the dual ranking is a `UDN` factorization for `lev`. Its
  -- trailing blocks are units modulo `K`, hence units, since `K` is in the Jacobson radical.
  obtain ⟨U, D, N, hU, hD, hD', hN, hUDN⟩ :=
    exists_blockLDU (b := OrderDual.toDual ∘ lev) (q : Matrix m m R) fun i ↦ by
      refine isUnit_of_map_unit (Ideal.Quotient.mk K) _ ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← map_toSquareBlockProp]
      exact BlockTriangular.isUnit_det_toSquareBlockProp_of_toDual
        (b := OrderDual.toDual ∘ lev) (fun _ _ h ↦ hqK (hlt.mp h)) hqdet
        fun _ _ h₁ h₂ ↦ h₁.trans_lt h₂
  have hU' : U.BlockUnitriangular lev := blockUnitriangular_iff.mpr
    ⟨fun _ _ h ↦ hU.blockTriangular (hlt.mpr h), fun _ _ h ↦ hU.apply_of_eq (by simp [h])⟩
  have hDlev : D.BlockTriangular lev := fun _ _ h ↦ hD' (hlt.mpr h)
  have hDdet : IsUnit D.det := by
    have := isUnits_det_units q
    rwa [hUDN, det_mul, det_mul, hU'.det_eq_one, hN.det_eq_one, one_mul, mul_one] at this
  refine ⟨U, D, N, hU', hDlev, hD, hN, fun i j hij ↦ ?_, hDdet, hUDN⟩
  -- Modulo `K`, `N = (U * D)⁻¹ * q` is block upper triangular for `lev`.
  have hX : (f (U * D)).BlockTriangular lev := by
    rw [map_mul]
    exact (hU'.map (Ideal.Quotient.mk K)).blockTriangular.mul fun _ _ h ↦ by simp [f, hDlev h]
  have hXdet : IsUnit (f (U * D)).det := by
    rw [← RingHom.map_det, det_mul, hU'.det_eq_one, one_mul]
    exact hDdet.map _
  have hfN : f N = (f (U * D))⁻¹ * f q := by
    rw [hUDN, map_mul (f := f) (U * D), nonsing_inv_mul_cancel_left _ _ hXdet]
  let := (f (U * D)).invertibleOfIsUnitDet hXdet
  have hNij := congrFun (congrFun hfN i) j
  rw [((blockTriangular_inv_of_blockTriangular hX).mul hqK) hij] at hNij
  simpa [f, Ideal.Quotient.eq_zero_iff_mem] using hNij

end BlockCongruenceSubgroup

end Ranking

/-! ### The Iwahori levels -/

section Iwahori

variable {m : Type*} [Fintype m] [LinearOrder m] {J K : Ideal R}

/-- For the identity ranking of a linearly ordered index type, the block congruence subgroup
$`P_{\operatorname{id}}(J, K)` is the Iwahori level: the invertible matrices that are upper
triangular modulo {lean}`K` and upper unitriangular modulo {lean}`J`. -/
theorem blockCongruenceSubgroup_id_eq_inf :
    blockCongruenceSubgroup (id : m → m) J K =
      upperTriangularCongruenceSubgroup m K ⊓ upperUnitriangularCongruenceSubgroup m J := by
  ext g
  simp only [mem_blockCongruenceSubgroup_iff, id, Submodule.mem_inf, Subgroup.mem_inf,
    mem_upperTriangularCongruenceSubgroup_iff, mem_upperUnitriangularCongruenceSubgroup_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i j h ↦ (h₁ h).1, fun i j h ↦ (h₁ h).2, fun i ↦ by simpa using h₂ (rfl : i = i)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun i j h ↦ ⟨h₁ h, h₂ h⟩, fun i j h ↦ ?_⟩
    subst h
    simpa using h₃ i

end Iwahori

/-! ### Two blocks -/

section Sum

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {J K : Ideal R}

/-- Membership in the block congruence subgroup of $`m \oplus n` ranked by {name}`Sum.isRight`, for
$`K \le J`: writing $`g = \begin{pmatrix} A & B \\ C & D \end{pmatrix}` in blocks, $`C \equiv 0`
modulo {lean}`K`, and $`A \equiv 1`, $`D \equiv 1` modulo {lean}`J`. -/
theorem mem_blockCongruenceSubgroup_isRight_iff (hKJ : K ≤ J) {g : GL (m ⊕ n) R} :
    g ∈ blockCongruenceSubgroup Sum.isRight J K ↔
      (∀ i j, (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ i j ∈ K) ∧
        (∀ i j, ((g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ - 1) i j ∈ J) ∧
          ∀ i j, ((g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ - 1) i j ∈ J := by
  rw [mem_blockCongruenceSubgroup_iff_of_le hKJ]
  simp [Sum.forall, toBlocks₁₁, toBlocks₂₁, toBlocks₂₂, Matrix.one_apply]

namespace BlockCongruenceSubgroup

/-- The *diagonal blocks modulo {lean}`J`* for the two blocks of $`m \oplus n`, for $`K \le J`: the
homomorphism from $`P(\top, K)` to $`\operatorname{GL}_m(R / J) \times \operatorname{GL}_n(R / J)`
sending $`\begin{pmatrix} A & B \\ C & D \end{pmatrix}` to $`A` and $`D` modulo {lean}`J`. -/
def sumDiagBlocks (hKJ : K ≤ J) :
    blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K →* GL m (R ⧸ J) × GL n (R ⧸ J) :=
  (sumIsRightLeviEquiv m n (R ⧸ J) : _ →* GL m (R ⧸ J) × GL n (R ⧸ J)).comp
    (diagBlocks Sum.isRight hKJ)

/-- The first component of {name}`sumDiagBlocks` is the upper-left block, reduced modulo {lean}`J`.
-/
@[simp]
theorem coe_sumDiagBlocks_fst (hKJ : K ≤ J)
    (g : blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K) :
    ((sumDiagBlocks hKJ g).1 : Matrix m m (R ⧸ J)) =
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁.map (Ideal.Quotient.mk J) := by
  ext i j
  simp [sumDiagBlocks, toSquareBlock_def, toBlocks₁₁]

/-- The second component of {name}`sumDiagBlocks` is the lower-right block, reduced modulo
{lean}`J`. -/
@[simp]
theorem coe_sumDiagBlocks_snd (hKJ : K ≤ J)
    (g : blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K) :
    ((sumDiagBlocks hKJ g).2 : Matrix n n (R ⧸ J)) =
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂.map (Ideal.Quotient.mk J) := by
  ext i j
  simp [sumDiagBlocks, toSquareBlock_def, toBlocks₂₂]

/-- The kernel of {name}`sumDiagBlocks` is $`P(J, K)`. -/
theorem ker_sumDiagBlocks (hKJ : K ≤ J) :
    (sumDiagBlocks (m := m) (n := n) hKJ).ker =
      (blockCongruenceSubgroup Sum.isRight J K).subgroupOf
        (blockCongruenceSubgroup Sum.isRight ⊤ K) := by
  rw [sumDiagBlocks, MonoidHom.ker_mulEquiv_comp, ker_diagBlocks]

/-- If {lean}`J` lies in the Jacobson radical, {name}`sumDiagBlocks` is surjective. -/
theorem sumDiagBlocks_surjective (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R) :
    Function.Surjective (sumDiagBlocks (m := m) (n := n) hKJ) :=
  (sumIsRightLeviEquiv m n (R ⧸ J)).surjective.comp (diagBlocks_surjective hKJ hJ)

/-- If $`K \le J` and {lean}`J` lies in the Jacobson radical, the upper-left and lower-right blocks
modulo {lean}`J` identify the quotient of $`P(\top, K)` by $`P(J, K)` with
$`\operatorname{GL}_m(R / J) \times \operatorname{GL}_n(R / J)`. For $`m = n`, $`J = \mathfrak{p}^b`
and $`K = \mathfrak{p}^c` this is the diamond quotient $`P(0, c) / P(b, c)` of the Siegel levels. -/
noncomputable def sumQuotientEquiv (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R)
    [((blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) J K).subgroupOf
      (blockCongruenceSubgroup Sum.isRight ⊤ K)).Normal] :
    blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K ⧸
        (blockCongruenceSubgroup Sum.isRight J K).subgroupOf
          (blockCongruenceSubgroup Sum.isRight ⊤ K) ≃*
      GL m (R ⧸ J) × GL n (R ⧸ J) :=
  (quotientEquiv hKJ hJ).trans (sumIsRightLeviEquiv m n (R ⧸ J))

/-- The identification of the quotient sends a class to the upper-left and lower-right blocks
modulo {lean}`J` of a representative. -/
@[simp]
theorem sumQuotientEquiv_mk (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R)
    [((blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) J K).subgroupOf
      (blockCongruenceSubgroup Sum.isRight ⊤ K)).Normal]
    (g : blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K) :
    sumQuotientEquiv hKJ hJ (g : blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K ⧸
        (blockCongruenceSubgroup Sum.isRight J K).subgroupOf
          (blockCongruenceSubgroup Sum.isRight ⊤ K)) =
      sumDiagBlocks hKJ g :=
  (rfl)

end BlockCongruenceSubgroup

open BlockCongruenceSubgroup in
/-- If $`K \le J` and {lean}`J` lies in the Jacobson radical, the index of $`P(J, K)` in
$`P(\top, K)` for the two blocks of $`m \oplus n` is
$`\#\operatorname{GL}_m(R / J) \cdot \#\operatorname{GL}_n(R / J)`. -/
theorem relIndex_blockCongruenceSubgroup_isRight (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R) :
    (blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) J K).relIndex
        (blockCongruenceSubgroup Sum.isRight ⊤ K) =
      Nat.card (GL m (R ⧸ J)) * Nat.card (GL n (R ⧸ J)) := by
  rw [Subgroup.relIndex, ← ker_sumDiagBlocks hKJ, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (sumDiagBlocks_surjective hKJ hJ), Subgroup.card_top,
    Nat.card_prod]

end Sum

end TauCeti
