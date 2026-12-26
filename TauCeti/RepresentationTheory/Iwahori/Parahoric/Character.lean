/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Parahoric determinant-product eigenvectors and Iwahori character descent

Let $`R` be a commutative local ring with residue field {name}`IsLocalRing.ResidueField` $`R`,
denoted $`k`, and residue map {name (full := IsLocalRing.residue)}`residue` $`R`, a ring
homomorphism from $`R` to $`k`, let $`m` and $`\alpha` be finite index types with
{forward_lean}`[LinearOrder α]`, let $`b : m \to \alpha` be a level function, and let $`\chi`,
assigning to each $`a : \alpha` a monoid homomorphism $`\chi(a)` from $`k^\times` to $`A`, be a
family of multiplicative characters into a commutative semiring $`A`.

Consider an $`A`-linear representation $`\rho` of $`\operatorname{GL}(m, R)` on $`V` and a vector
$`y : V` on which every $`g : \operatorname{GL}(m, R)` whose residue reduction lies in the block
upper-triangular subgroup {name}`TauCeti.blockTriangularGroup` for $`k` and $`b` acts by the
determinant-product character $`\operatorname{detProdChar}(b, \chi)`. This file establishes the
consequent action of the Iwahori subgroup, the pro-$`p` Iwahori subgroup, the diagonal torus, and
level-preserving permutation matrices on $`y`:

* {forward}`Representation.apply_iwahori_of_parahoric_detProd`: when $`b` is monotone, every
  $`g \in \operatorname{iwahori}(m, R)` acts on $`y` by the product of $`\chi(b(i))` evaluated on
  the residue diagonal entries of $`g`.
* {forward}`Representation.apply_iwahoriOne_of_parahoric_detProd`: when $`b` is monotone, $`y` is
  fixed by the pro-$`p` Iwahori subgroup {name}`TauCeti.iwahoriOne` of $`m` and $`R`.
* {forward}`Representation.apply_diagGL_of_parahoric_detProd`: without monotonicity on $`b`, every
  diagonal matrix {name (full := Matrix.GeneralLinearGroup.diagonal)}`GeneralLinearGroup.diagonal`
  $`t` ($`t : m \to R^x`) acts on $`y` by $`\prod_i \chi(b(i))(\operatorname{residue}(t(i)))`.
* {forward}`Representation.apply_permutationGL_of_parahoric_detProd`: without monotonicity on $`b`,
  every permutation matrix $`\operatorname{permutationGL}(\sigma)` with
  $`\forall i, b(\sigma(i)) = b(i)` acts on $`y` by the product of $`\chi a` evaluated on the signs
  of the restricted permutations $`\sigma` on the fibers $`\{i \mid b(i) = a\}`.
* {forward}`Representation.exists_apply_permutationGL_eq_smul_of_forall_comp_residue_eq`: when
  $`\chi` is injective, every permutation preserving the residue-unit diagonal character acts on
  $`y` by some scalar $`c : A`.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups. I. The spherical function_,
  Compositio Math. *40* (1980), 387–406.
* Adapted from
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
  in grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC): the source's lemma on block-triangularity of reindexed integral matrices with off-block
  valuations less than one, the source's lemma on the action of reindexed block-triangular matrices
  by a product of scalars, the source's lemma on membership in the pro-Iwahori level space, the
  source's lemma on the action of matrices with valuations less than one by a product of scalars,
  and the source's lemma on equality from agreement of multiplicative characters on residues,
  generalized here to an arbitrary commutative local ring $`R` and arbitrary commutative coefficient
  semiring $`A`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix IsLocalRing TauCeti

namespace Representation

section MonotoneIwahori

variable {m α R A V : Type*} [Fintype m] [LinearOrder m] [Fintype α] [LinearOrder α]
  [CommRing R] [IsLocalRing R] [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- Let $`b : m \to \alpha` be monotone, and suppose every element of {lean}`GL m R` whose residue
reduction lies in {lean}`blockTriangularGroup (ResidueField R) b` acts on {lean}`y` by
{lean}`BlockTriangularGroup.detProdChar b χ`. Then every $`g \in \operatorname{iwahori}(m, R)` acts
on {lean}`y` by the product of $`\chi(b(i))` on the residue diagonal entries of {lean}`g`. -/
theorem apply_iwahori_of_parahoric_detProd (ρ : Representation A (GL m R) V) {b : m → α}
    (hb : Monotone b) (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    (g : iwahori m R) :
    ρ g.val y = (∏ i : m, χ (b i) (iwahoriQuotientEquiv m R
      (g : iwahori m R ⧸ (iwahoriOne m R).subgroupOf (iwahori m R)) i)) • y := by
  have hg_ut : GeneralLinearGroup.map (residue R) g.val ∈
      upperTriangularGroup m (ResidueField R) :=
    map_mem_upperTriangularGroup_iff.mpr g.property
  rw [hy g.val (upperTriangularGroup_le_blockTriangularGroup hb hg_ut),
    BlockTriangularGroup.detProdChar_of_mem_upperTriangularGroup hb χ hg_ut]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  ext
  rw [UpperTriangularGroup.diag_apply_val, iwahoriQuotientEquiv_mk_apply_val,
    Matrix.GeneralLinearGroup.map_apply]

/-- Under the hypotheses of {name}`apply_iwahori_of_parahoric_detProd`, the vector {lean}`y` is
fixed by the pro-$`p` Iwahori subgroup {lean}`iwahoriOne m R`. -/
theorem apply_iwahoriOne_of_parahoric_detProd (ρ : Representation A (GL m R) V) {b : m → α}
    (hb : Monotone b) (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    {g : GL m R} (hg : g ∈ iwahoriOne m R) :
    ρ g y = y := by
  have hg_uu : GeneralLinearGroup.map (residue R) g ∈
      upperUnitriangularGroup m (ResidueField R) := by
    rwa [← comap_generalLinearGroupMap_residue_upperUnitriangularGroup] at hg
  rw [hy g (upperTriangularGroup_le_blockTriangularGroup hb
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg_uu)),
    BlockTriangularGroup.detProdChar_eq_one_of_mem_upperUnitriangularGroup hb χ hg_uu,
    one_smul]

end MonotoneIwahori

section DiagonalAndPermutation

variable {m α R A V : Type*} [Fintype m] [DecidableEq m] [Fintype α] [LinearOrder α]
  [CommRing R] [IsLocalRing R] [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- Every diagonal matrix {lean}`GeneralLinearGroup.diagonal t` ($`t : m \to R^x`) acts on a
parahoric determinant-product eigenvector {lean}`y` by
$`\prod_i \chi(b(i))(\operatorname{residue}(t(i)))`, without monotonicity on {lean}`b`. -/
theorem apply_diagGL_of_parahoric_detProd (ρ : Representation A (GL m R) V) (b : m → α)
    (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    (t : m → Rˣ) :
    ρ (GeneralLinearGroup.diagonal t) y = (∏ i : m, χ (b i) (Units.map (residue R).toMonoidHom
        (t i))) • y := by
  have ht_bt : GeneralLinearGroup.map (residue R) (GeneralLinearGroup.diagonal t) ∈
      blockTriangularGroup (ResidueField R) b := by
    rw [map_diagGL]
    exact leviSubgroup_le_blockTriangularGroup (diagGL_mem_leviSubgroup b _)
  have hsub : (⟨GeneralLinearGroup.map (residue R) (GeneralLinearGroup.diagonal t), ht_bt⟩ :
      blockTriangularGroup (ResidueField R) b) =
      ⟨GeneralLinearGroup.diagonal (fun i ↦ Units.map (residue R).toMonoidHom (t i)),
        leviSubgroup_le_blockTriangularGroup (diagGL_mem_leviSubgroup b _)⟩ :=
    Subtype.ext (map_diagGL (residue R) t)
  rw [hy (GeneralLinearGroup.diagonal t) ht_bt, hsub, BlockTriangularGroup.detProdChar_diagGL]

/-- Every permutation matrix $`\operatorname{permutationGL}(\sigma)` whose permutation {lean}`σ`
preserves the level function {lean}`b` ({lean}`∀ i, b (σ i) = b i`) acts on a parahoric
determinant-product eigenvector {lean}`y` by the product of $`\chi a` evaluated on the signs of the
restricted permutations on the fibers $`\{i \mid b(i) = a\}`. -/
theorem apply_permutationGL_of_parahoric_detProd (ρ : Representation A (GL m R) V) (b : m → α)
    (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    {σ : Equiv.Perm m} (hσ : ∀ i, b (σ i) = b i) :
    ρ (permutationGL σ) y =
      (∏ a : α, χ a (Units.map (Int.castRingHom (ResidueField R)).toMonoidHom
        (Equiv.Perm.sign (σ.subtypePerm (p := fun i ↦ b i = a) fun i ↦ by rw [hσ])))) • y := by
  have hσ_bt : GeneralLinearGroup.map (residue R) (permutationGL σ) ∈
      blockTriangularGroup (ResidueField R) b := by
    rw [map_permutationGL]
    exact leviSubgroup_le_blockTriangularGroup (permutationGL_mem_leviSubgroup hσ)
  have hsub : (⟨GeneralLinearGroup.map (residue R) (permutationGL σ), hσ_bt⟩ :
      blockTriangularGroup (ResidueField R) b) =
      ⟨permutationGL σ,
        leviSubgroup_le_blockTriangularGroup (permutationGL_mem_leviSubgroup hσ)⟩ :=
    Subtype.ext (map_permutationGL (residue R) σ)
  rw [hy (permutationGL σ) hσ_bt, hsub, BlockTriangularGroup.detProdChar_permutationGL χ hσ]

/-- When {lean}`χ` is injective, any permutation {lean}`σ : Equiv.Perm m` preserving the
residue-unit diagonal character $`i \mapsto \chi(b(i)) \circ \operatorname{residue}` acts on a
parahoric determinant-product eigenvector {lean}`y` by some scalar $`c : A`. -/
theorem exists_apply_permutationGL_eq_smul_of_forall_comp_residue_eq
    (ρ : Representation A (GL m R) V) (b : m → α) {χ : α → (ResidueField R)ˣ →* A}
    (hχ : Function.Injective χ) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    {σ : Equiv.Perm m}
    (hσ : ∀ (i : m) (u : Rˣ), χ (b (σ i)) (Units.map (residue R).toMonoidHom u) =
      χ (b i) (Units.map (residue R).toMonoidHom u)) :
    ∃ c : A, ρ (permutationGL σ) y = c • y :=
  -- By surjectivity of `Units.map (residue R)` and injectivity of `χ`, `σ` preserves `b`,
  -- so `apply_permutationGL_of_parahoric_detProd` applies.
  ⟨_, apply_permutationGL_of_parahoric_detProd ρ b χ hy fun i ↦
    hχ ((MonoidHom.cancel_right
      (IsLocalRing.surjective_units_map_of_local_ringHom (residue R) residue_surjective
        inferInstance)).mp (MonoidHom.ext (hσ i)))⟩

end DiagonalAndPermutation

end Representation
