/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `isLocalHom_of_le_jacobson` makes reduction modulo `I ≤ jacobson` reflect units.
public import Mathlib.RingTheory.Jacobson.Ideal
-- `Subgroup.index_comap_of_surjective` and `Subgroup.index_ker`.
public import Mathlib.GroupTheory.Index
-- `Matrix.GeneralLinearGroup.map_surjective` lifts invertible matrices modulo `I`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
-- `TauCeti.parahoricSubgroup` gives the general parahoric congruence subgroup.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
-- `TauCeti.UpperTriangularGroup.map_surjective` lifts invertible upper-triangular matrices.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Lift
-- `Matrix.exists_blockUnitriangular_mul_blockTriangular` is block row reduction.
public import TauCeti.LinearAlgebra.Matrix.LDU

import Mathlib.LinearAlgebra.Matrix.Adjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Upper-triangular congruence subgroups

For an ideal $`I` of a commutative ring $`R`, the *upper-triangular congruence subgroup*
$`B(I) \subseteq \operatorname{GL}_m(R)` consists of the invertible matrices that are upper
triangular modulo $`I`, and the *upper-unitriangular congruence subgroup* $`U(I) \subseteq B(I)` of
those that are upper unitriangular modulo $`I`. They are the preimages, under reduction
$`\operatorname{GL}_m(R) \to \operatorname{GL}_m(R / I)`, of the upper-triangular and
upper-unitriangular subgroups of $`\operatorname{GL}_m(R / I)`.

Over the valuation ring of a nonarchimedean local field, with $`I` the maximal ideal, these are the
Iwahori subgroup and the pro-$`p` Iwahori subgroup
({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic")}`TauCeti.iwahori`,
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic")}`TauCeti.iwahoriOne`);
for $`m = 2` and $`R = \mathbb{Z}`, their determinant-one parts are the classical $`\Gamma_0(N)` and
$`\Gamma_1(N)`. They are the standard level subgroups at a finite place.

Reading off the diagonal modulo $`I` is a homomorphism $`B(I) \to (m \to (R / I)^x)` with kernel
$`U(I)`, so $`U(I)` is normal in $`B(I)`. When $`I` lies in the Jacobson radical, units and
invertible matrices lift modulo $`I`; then the diagonal map is surjective, so
$`B(I) / U(I) \simeq_{*} (m \to (R / I)^\times)`, and the indices of $`B(I)` and $`U(I)` in
$`\operatorname{GL}_m(R)` are those of the upper-triangular and upper-unitriangular subgroups of
$`\operatorname{GL}_m(R / I)`.

When $`I` lies in the Jacobson radical, every $`g \in B(I)` also has an *Iwahori factorization*
$`g = u \cdot l`, with $`u` upper unitriangular and $`l` lower triangular (both then lie in
$`B(I)`). Indeed the trailing principal blocks of $`g`, on the indices above a given one, are upper
triangular with unit diagonal modulo $`I`, so their determinants are units, and block row reduction
({name}`Matrix.exists_blockUnitriangular_mul_blockTriangular`, for the reversed order of the
indices) clears the entries of $`g` above the diagonal by an upper-unitriangular matrix acting on
the left.

## Main declarations

* {forward}`TauCeti.upperTriangularCongruenceSubgroup`,
  {forward}`TauCeti.upperUnitriangularCongruenceSubgroup`: the subgroups $`B(I)` and $`U(I)` of
  $`\operatorname{GL}_m(R)`.
* {forward}`TauCeti.mem_upperTriangularCongruenceSubgroup_iff`,
  {forward}`TauCeti.mem_upperUnitriangularCongruenceSubgroup_iff`: membership through the entries
  below the diagonal and the diagonal congruences.
* {forward}`TauCeti.comap_generalLinearGroupMap_upperTriangularGroup`: the preimage of the
  upper-triangular group under any ring homomorphism $`f` is $`B(\ker f)`.
* {forward}`TauCeti.map_mem_upperUnitriangularCongruenceSubgroup`: a ring homomorphism $`f` with
  $`I \le \operatorname{comap}(f, J)` maps $`U(I)` into $`U(J)`.
* {forward}`TauCeti.exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq`: for $`I` in the
  Jacobson radical, a matrix that is upper unitriangular modulo $`I` is invertible and lies in
  $`U(I)`.
* {forward}`TauCeti.exists_mem_upperTriangularCongruenceSubgroup_updateCol_one`: replacing column
  $`j` of the identity matrix by a column $`c` with a unit at $`j` and entries in $`I` below $`j`
  gives an element of $`B(I)`.
* {forward}`TauCeti.UpperTriangularCongruenceSubgroup.diag`: the diagonal modulo $`I`, with kernel
  $`U(I)` ({forward}`TauCeti.UpperTriangularCongruenceSubgroup.ker_diag`).
* {forward}`TauCeti.UpperTriangularCongruenceSubgroup.quotientEquiv`:
  $`B(I) / U(I) \simeq_{*} (m \to (R / I)^\times)` for $`I` in the Jacobson radical.
* {forward}`TauCeti.relIndex_upperUnitriangularCongruenceSubgroup_upperTriangularCongruenceSubgroup`:
  $`[B(I) : U(I)] = \#((R / I)^\times)^{\#m}`.
* {forward}`TauCeti.index_upperTriangularCongruenceSubgroup`: $`[\operatorname{GL}_m(R) : B(I)]` is
  the index of the upper-triangular subgroup of $`\operatorname{GL}_m(R / I)`.
* {forward}`TauCeti.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul`: the Iwahori
  factorization of $`B(I)` for $`I` in the Jacobson radical.
* {forward}`TauCeti.diagGL_mem_upperTriangularCongruenceSubgroup`,
  {forward}`TauCeti.isUnit_diag_of_mem_upperTriangularCongruenceSubgroup`,
  {forward}`TauCeti.inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff`: every diagonal
  matrix of units lies in $`B(I)`, the diagonal entries of $`g \in B(I)` are units when $`I` is
  contained in {name}`Ring.jacobson` of $`R`, and
  $`\operatorname{diagonal}(d)^{-1} g \in U(I)` iff the diagonal of $`g`
  is congruent to $`d` modulo $`I`.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), §5.2.1 and §9.0.1.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
-/

public section

namespace TauCeti

open Matrix

variable (m : Type*) [Fintype m] [LinearOrder m] {R : Type*} [CommRing R]

/-- The *upper-triangular congruence subgroup* of $`\operatorname{GL}_m(R)` modulo an ideal
{lean}`I`: the invertible matrices that are upper triangular modulo {lean}`I`, that is, the preimage
of the upper-triangular subgroup of $`\operatorname{GL}_m(R / I)` under reduction modulo {lean}`I`.
-/
def upperTriangularCongruenceSubgroup (I : Ideal R) : Subgroup (GL m R) :=
  (upperTriangularGroup m (R ⧸ I)).comap (GeneralLinearGroup.map (Ideal.Quotient.mk I))

/-- The *upper-unitriangular congruence subgroup* of $`\operatorname{GL}_m(R)` modulo an ideal
{lean}`I`: the invertible matrices that are upper unitriangular modulo {lean}`I`, that is, the
preimage of the upper-unitriangular subgroup of $`\operatorname{GL}_m(R / I)` under reduction modulo
{lean}`I`. -/
def upperUnitriangularCongruenceSubgroup (I : Ideal R) : Subgroup (GL m R) :=
  (upperUnitriangularGroup m (R ⧸ I)).comap (GeneralLinearGroup.map (Ideal.Quotient.mk I))

variable {m} {I J : Ideal R}

/-- An invertible matrix lies in the upper-triangular congruence subgroup modulo {lean}`I` exactly
when its reduction modulo {lean}`I` is upper triangular. -/
theorem map_mem_upperTriangularGroup_iff {g : GL m R} :
    GeneralLinearGroup.map (Ideal.Quotient.mk I) g ∈ upperTriangularGroup m (R ⧸ I) ↔
      g ∈ upperTriangularCongruenceSubgroup m I :=
  Iff.rfl

/-- An invertible matrix lies in the upper-unitriangular congruence subgroup modulo {lean}`I`
exactly when its reduction modulo {lean}`I` is upper unitriangular. -/
theorem map_mem_upperUnitriangularGroup_iff {g : GL m R} :
    GeneralLinearGroup.map (Ideal.Quotient.mk I) g ∈ upperUnitriangularGroup m (R ⧸ I) ↔
      g ∈ upperUnitriangularCongruenceSubgroup m I :=
  Iff.rfl

/-- Membership in the upper-triangular congruence subgroup modulo {lean}`I`: every entry below the
diagonal lies in {lean}`I`. -/
@[simp]
theorem mem_upperTriangularCongruenceSubgroup_iff {g : GL m R} :
    g ∈ upperTriangularCongruenceSubgroup m I ↔
      ∀ ⦃i j : m⦄, j < i → (g : Matrix m m R) i j ∈ I := by
  simp only [← map_mem_upperTriangularGroup_iff, UpperTriangularGroup.mem_iff,
    Matrix.IsUpperTriangular, Matrix.BlockTriangular, id, GeneralLinearGroup.map_apply,
    Ideal.Quotient.eq_zero_iff_mem]

/-- The upper-triangular congruence subgroup modulo {lean}`I` coincides with
{name}`parahoricSubgroup` for the dual order {lean}`OrderDual.toDual : m → mᵒᵈ`. -/
theorem parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup (I : Ideal R) :
    parahoricSubgroup (OrderDual.toDual : m → mᵒᵈ) I = upperTriangularCongruenceSubgroup m I := by
  ext g
  simp [mem_parahoricSubgroup, mem_upperTriangularCongruenceSubgroup_iff]

/-- For any antitone labelling $`\tau : m \to \alpha` and ideal {lean}`I` of a commutative ring
{lean}`R`, the upper-triangular congruence subgroup {lean}`upperTriangularCongruenceSubgroup m I` is
contained in {lean}`parahoricSubgroup τ I`.

Adapted from the source's lemma comparing the pro-Iwahori subgroup with block parahoric subgroups in
[grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean][QuadraticRelation] of lsernau/grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
PBC).

[QuadraticRelation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/
theorem _root_.Antitone.upperTriangularCongruenceSubgroup_le_parahoricSubgroup {α : Type*}
    [LinearOrder α] {τ : m → α} (hτ : Antitone τ) (I : Ideal R) :
    upperTriangularCongruenceSubgroup m I ≤ parahoricSubgroup τ I := by
  intro g hg
  rw [mem_parahoricSubgroup]
  intro i j hij
  exact (mem_upperTriangularCongruenceSubgroup_iff.mp hg) (hτ.reflect_lt hij)

/-- Membership in the upper-unitriangular congruence subgroup modulo {lean}`I`: every entry below
the diagonal lies in {lean}`I`, and every diagonal entry is congruent to $`1` modulo {lean}`I`. -/
@[simp]
theorem mem_upperUnitriangularCongruenceSubgroup_iff {g : GL m R} :
    g ∈ upperUnitriangularCongruenceSubgroup m I ↔
      (∀ ⦃i j : m⦄, j < i → (g : Matrix m m R) i j ∈ I) ∧
        ∀ i, (g : Matrix m m R) i i - 1 ∈ I := by
  simp only [← map_mem_upperUnitriangularGroup_iff, UpperUnitriangularGroup.mem_iff,
    Matrix.isUpperUnitriangular_def, ← map_mem_upperTriangularGroup_iff.trans
      mem_upperTriangularCongruenceSubgroup_iff, UpperTriangularGroup.mem_iff,
    GeneralLinearGroup.map_apply, ← Ideal.Quotient.eq, map_one]

/-- The upper-unitriangular congruence subgroup lies in the upper-triangular one. -/
theorem upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup :
    upperUnitriangularCongruenceSubgroup m I ≤ upperTriangularCongruenceSubgroup m I :=
  Subgroup.comap_mono UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup

/-- The upper-triangular congruence subgroup grows with the ideal. -/
theorem upperTriangularCongruenceSubgroup_mono (h : I ≤ J) :
    upperTriangularCongruenceSubgroup m I ≤ upperTriangularCongruenceSubgroup m J := fun _ hg ↦
  mem_upperTriangularCongruenceSubgroup_iff.mpr fun _ _ hji ↦
    h (mem_upperTriangularCongruenceSubgroup_iff.mp hg hji)

/-- The upper-unitriangular congruence subgroup grows with the ideal. -/
theorem upperUnitriangularCongruenceSubgroup_mono (h : I ≤ J) :
    upperUnitriangularCongruenceSubgroup m I ≤ upperUnitriangularCongruenceSubgroup m J :=
  fun _ hg ↦
    have hg := mem_upperUnitriangularCongruenceSubgroup_iff.mp hg
    mem_upperUnitriangularCongruenceSubgroup_iff.mpr
      ⟨fun _ _ hji ↦ h (hg.1 hji), fun i ↦ h (hg.2 i)⟩

/-- The preimage of the upper-triangular subgroup under entrywise application of a ring
homomorphism {lean}`f` is the upper-triangular congruence subgroup modulo $`\ker f`. -/
theorem comap_generalLinearGroupMap_upperTriangularGroup {S : Type*} [CommRing S] (f : R →+* S) :
    (upperTriangularGroup m S).comap (GeneralLinearGroup.map f) =
      upperTriangularCongruenceSubgroup m (RingHom.ker f) := by
  ext g
  simp only [Subgroup.mem_comap, UpperTriangularGroup.mem_iff, Matrix.IsUpperTriangular,
    Matrix.BlockTriangular, id, GeneralLinearGroup.map_apply,
    mem_upperTriangularCongruenceSubgroup_iff, RingHom.mem_ker]

/-- The preimage of the upper-unitriangular subgroup under entrywise application of a ring
homomorphism {lean}`f` is the upper-unitriangular congruence subgroup modulo $`\ker f`. -/
theorem comap_generalLinearGroupMap_upperUnitriangularGroup {S : Type*} [CommRing S]
    (f : R →+* S) :
    (upperUnitriangularGroup m S).comap (GeneralLinearGroup.map f) =
      upperUnitriangularCongruenceSubgroup m (RingHom.ker f) := by
  ext g
  simp only [Subgroup.mem_comap, UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    Matrix.IsUpperTriangular, Matrix.BlockTriangular, id, GeneralLinearGroup.map_apply,
    mem_upperUnitriangularCongruenceSubgroup_iff, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

/-- A ring homomorphism {lean}`f : R →+* S` with {lean}`I ≤ J.comap f` maps the upper-unitriangular
congruence subgroup modulo {lean}`I` into the one modulo {lean}`J`. -/
theorem map_mem_upperUnitriangularCongruenceSubgroup {S : Type*} [CommRing S] {f : R →+* S}
    {J : Ideal S} (hf : I ≤ J.comap f) {g : GL m R}
    (hg : g ∈ upperUnitriangularCongruenceSubgroup m I) :
    GeneralLinearGroup.map f g ∈ upperUnitriangularCongruenceSubgroup m J := by
  -- `U(I) ≤ U(ker (f mod J))`, and `U(ker (f mod J))` is the preimage of `U` over `S ⧸ J`.
  have hker : I ≤ RingHom.ker ((Ideal.Quotient.mk J).comp f) := by
    simpa only [← RingHom.comap_ker, Ideal.mk_ker] using hf
  have hg' := upperUnitriangularCongruenceSubgroup_mono hker hg
  rw [← comap_generalLinearGroupMap_upperUnitriangularGroup, Subgroup.mem_comap,
    GeneralLinearGroup.map_comp, MonoidHom.comp_apply] at hg'
  exact map_mem_upperUnitriangularGroup_iff.mp hg'

/-- Modulo the zero ideal, the upper-triangular congruence subgroup is the upper-triangular
subgroup. -/
@[simp]
theorem upperTriangularCongruenceSubgroup_bot :
    upperTriangularCongruenceSubgroup m (⊥ : Ideal R) = upperTriangularGroup m R := by
  ext g
  simp [Matrix.IsUpperTriangular, Matrix.BlockTriangular]

/-- Modulo the zero ideal, the upper-unitriangular congruence subgroup is the upper-unitriangular
subgroup. -/
@[simp]
theorem upperUnitriangularCongruenceSubgroup_bot :
    upperUnitriangularCongruenceSubgroup m (⊥ : Ideal R) = upperUnitriangularGroup m R := by
  ext g
  simp [Matrix.isUpperUnitriangular_def, Matrix.IsUpperTriangular, Matrix.BlockTriangular,
    sub_eq_zero]

/-- Every upper-unitriangular matrix lies in {lean}`upperUnitriangularCongruenceSubgroup m I`. -/
theorem upperUnitriangularGroup_le_upperUnitriangularCongruenceSubgroup :
    upperUnitriangularGroup m R ≤ upperUnitriangularCongruenceSubgroup m I :=
  upperUnitriangularCongruenceSubgroup_bot (m := m) (R := R) ▸
    upperUnitriangularCongruenceSubgroup_mono bot_le

/-- Modulo the unit ideal, every invertible matrix is upper triangular. -/
@[simp]
theorem upperTriangularCongruenceSubgroup_top :
    upperTriangularCongruenceSubgroup m (⊤ : Ideal R) = ⊤ := by
  ext g
  simp

/-- Modulo the unit ideal, every invertible matrix is upper unitriangular. -/
@[simp]
theorem upperUnitriangularCongruenceSubgroup_top :
    upperUnitriangularCongruenceSubgroup m (⊤ : Ideal R) = ⊤ := by
  ext g
  simp

namespace UpperTriangularCongruenceSubgroup

variable (I) in
/-- Reduction modulo {lean}`I`, from the upper-triangular congruence subgroup to the
upper-triangular subgroup of $`\operatorname{GL}_m(R / I)`. -/
def reduction : upperTriangularCongruenceSubgroup m I →* upperTriangularGroup m (R ⧸ I) :=
  ((GeneralLinearGroup.map (Ideal.Quotient.mk I)).domRestrict
      (upperTriangularCongruenceSubgroup m I)).codRestrict
    (upperTriangularGroup m (R ⧸ I)) fun g ↦ map_mem_upperTriangularGroup_iff.mpr g.property

/-- The matrix underlying the reduction modulo {lean}`I` is the entrywise reduction. -/
@[simp]
theorem coe_reduction (g : upperTriangularCongruenceSubgroup m I) :
    ((reduction I g : upperTriangularGroup m (R ⧸ I)) : GL m (R ⧸ I)) =
      GeneralLinearGroup.map (Ideal.Quotient.mk I) (g : GL m R) :=
  (rfl)

/-- If {lean}`I` lies in the Jacobson radical, every invertible upper-triangular matrix modulo
{lean}`I` is the reduction of an element of the upper-triangular congruence subgroup. -/
theorem reduction_surjective (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (reduction (m := m) I) := by
  have := isLocalHom_of_le_jacobson hI
  intro b
  obtain ⟨a, ha⟩ := UpperTriangularGroup.map_surjective (n := m) (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective b
  have hmem : (a : GL m R) ∈ upperTriangularCongruenceSubgroup m I := by
    rw [← map_mem_upperTriangularGroup_iff, ← UpperTriangularGroup.coe_map, ha]
    exact b.property
  refine ⟨⟨a, hmem⟩, Subtype.ext ?_⟩
  rw [coe_reduction, ← ha, UpperTriangularGroup.coe_map]

variable (I) in
/-- The *diagonal modulo {lean}`I`* of an element of the upper-triangular congruence subgroup, as a
homomorphism to the coordinatewise units of $`R / I`. -/
def diag : upperTriangularCongruenceSubgroup m I →* (m → (R ⧸ I)ˣ) :=
  UpperTriangularGroup.diag.comp (reduction I)

/-- The {lean}`i`-th coordinate of the diagonal modulo {lean}`I` is the {lean}`i`-th diagonal entry
reduced modulo {lean}`I`. -/
@[simp]
theorem diag_apply_val (g : upperTriangularCongruenceSubgroup m I) (i : m) :
    ((diag I g i : (R ⧸ I)ˣ) : R ⧸ I) =
      Ideal.Quotient.mk I (((g : GL m R) : Matrix m m R) i i) := by
  simp [diag]

/-- The kernel of the diagonal modulo {lean}`I` is the upper-unitriangular congruence subgroup. -/
theorem ker_diag :
    (diag (m := m) I).ker =
      (upperUnitriangularCongruenceSubgroup m I).subgroupOf
        (upperTriangularCongruenceSubgroup m I) := by
  ext g
  rw [MonoidHom.mem_ker, diag, MonoidHom.comp_apply, UpperTriangularGroup.diag_eq_one_iff,
    Subgroup.mem_subgroupOf, coe_reduction, map_mem_upperUnitriangularGroup_iff]

/-- The upper-unitriangular congruence subgroup is normal in the upper-triangular one. -/
instance normal_upperUnitriangularCongruenceSubgroup_subgroupOf :
    ((upperUnitriangularCongruenceSubgroup m I).subgroupOf
      (upperTriangularCongruenceSubgroup m I)).Normal :=
  ker_diag (m := m) (I := I) ▸ MonoidHom.normal_ker _

/-- If {lean}`I` lies in the Jacobson radical, the diagonal modulo {lean}`I` is surjective. -/
theorem diag_surjective (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (diag (m := m) I) :=
  UpperTriangularGroup.diag_surjective.comp (reduction_surjective hI)

/-- If {lean}`I` lies in the Jacobson radical, the diagonal modulo {lean}`I` identifies the quotient
of the upper-triangular congruence subgroup by the upper-unitriangular one with $`m \to (R / I)^x`.
-/
noncomputable def quotientEquiv (hI : I ≤ Ring.jacobson R) :
    upperTriangularCongruenceSubgroup m I ⧸
        (upperUnitriangularCongruenceSubgroup m I).subgroupOf
          (upperTriangularCongruenceSubgroup m I) ≃*
      (m → (R ⧸ I)ˣ) :=
  (QuotientGroup.quotientMulEquivOfEq ker_diag.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (diag_surjective hI))

/-- The identification of the quotient sends a class to the diagonal modulo {lean}`I` of a
representative. -/
@[simp]
theorem quotientEquiv_mk (hI : I ≤ Ring.jacobson R) (g : upperTriangularCongruenceSubgroup m I) :
    quotientEquiv hI (g : upperTriangularCongruenceSubgroup m I ⧸
        (upperUnitriangularCongruenceSubgroup m I).subgroupOf
          (upperTriangularCongruenceSubgroup m I)) = diag I g :=
  (rfl)

end UpperTriangularCongruenceSubgroup

open UpperTriangularCongruenceSubgroup in
/-- If {lean}`I` lies in the Jacobson radical, the index of the upper-unitriangular congruence
subgroup in the upper-triangular one is $`\#((R / I)^\times)^{\#m}`. -/
theorem relIndex_upperUnitriangularCongruenceSubgroup_upperTriangularCongruenceSubgroup
    (hI : I ≤ Ring.jacobson R) :
    (upperUnitriangularCongruenceSubgroup m I).relIndex (upperTriangularCongruenceSubgroup m I) =
      Nat.card (R ⧸ I)ˣ ^ Fintype.card m := by
  rw [Subgroup.relIndex, ← ker_diag, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (diag_surjective hI), Subgroup.card_top, Nat.card_fun,
    Nat.card_eq_fintype_card (α := m)]

/-- If {lean}`I` lies in the Jacobson radical, the index of the upper-triangular congruence subgroup
modulo {lean}`I` in $`\operatorname{GL}_m(R)` is the index of the upper-triangular subgroup in
$`\operatorname{GL}_m(R / I)`. -/
theorem index_upperTriangularCongruenceSubgroup (hI : I ≤ Ring.jacobson R) :
    (upperTriangularCongruenceSubgroup m I).index = (upperTriangularGroup m (R ⧸ I)).index :=
  have := isLocalHom_of_le_jacobson hI
  Subgroup.index_comap_of_surjective _
    (GeneralLinearGroup.map_surjective _ Ideal.Quotient.mk_surjective)

/-- If {lean}`I` lies in the Jacobson radical, the index of the upper-unitriangular congruence
subgroup modulo {lean}`I` in $`\operatorname{GL}_m(R)` is the index of the upper-unitriangular
subgroup in $`\operatorname{GL}_m(R / I)`. -/
theorem index_upperUnitriangularCongruenceSubgroup (hI : I ≤ Ring.jacobson R) :
    (upperUnitriangularCongruenceSubgroup m I).index =
      (upperUnitriangularGroup m (R ⧸ I)).index :=
  have := isLocalHom_of_le_jacobson hI
  Subgroup.index_comap_of_surjective _
    (GeneralLinearGroup.map_surjective _ Ideal.Quotient.mk_surjective)

/-- If {lean}`I` lies in the Jacobson radical, a matrix whose entries below the diagonal lie in
{lean}`I` and whose diagonal entries are $`\equiv 1` modulo {lean}`I` is invertible, and lies in the
upper-unitriangular congruence subgroup modulo {lean}`I`. -/
theorem exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq (hI : I ≤ Ring.jacobson R)
    {M : Matrix m m R} (hlow : ∀ ⦃i j : m⦄, j < i → M i j ∈ I) (hdiag : ∀ i, M i i - 1 ∈ I) :
    ∃ t ∈ upperUnitriangularCongruenceSubgroup m I, (t : Matrix m m R) = M := by
  have := isLocalHom_of_le_jacobson hI
  have hdiag' (i : m) : Ideal.Quotient.mk I (M i i) = 1 :=
    (Ideal.Quotient.mk_eq_one_iff_sub_mem (M i i)).mpr (hdiag i)
  have hunit : IsUnit M.det :=
    isUnit_det_of_isUpperTriangular_map (f := Ideal.Quotient.mk I)
      (fun i j hji ↦ by rw [map_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hlow hji)
      fun i ↦ by rw [hdiag']; exact isUnit_one
  have hval : (GeneralLinearGroup.mk'' M hunit : Matrix m m R) = M :=
    GeneralLinearGroup.val_mk'' M hunit
  refine ⟨GeneralLinearGroup.mk'' M hunit, ?_, hval⟩
  rw [mem_upperUnitriangularCongruenceSubgroup_iff, hval]
  exact ⟨hlow, hdiag⟩

/-- Over a commutative ring {lean}`R` with an ideal {lean}`I`, replacing column {lean}`j` of the
identity matrix by a column {lean}`c` whose {lean}`j`-th entry is a unit and whose entries below
{lean}`j` lie in {lean}`I` produces an element of {lean}`upperTriangularCongruenceSubgroup m I`.

Adapted from the file src/Lib/LocalGL/Iwahori/SphericalExponents.lean in lsernau/grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC). -/
theorem exists_mem_upperTriangularCongruenceSubgroup_updateCol_one {c : m → R} {j : m}
    (hcj : IsUnit (c j)) (hc_below : ∀ r > j, c r ∈ I) :
    ∃ u ∈ upperTriangularCongruenceSubgroup m I, (u : Matrix m m R) = Matrix.updateCol 1 j c := by
  have hdet : IsUnit (Matrix.updateCol (1 : Matrix m m R) j c).det := by
    simpa [← Matrix.cramer_apply, Matrix.one_apply] using hcj
  refine ⟨GeneralLinearGroup.mk'' (Matrix.updateCol 1 j c) hdet, ?_, rfl⟩
  rw [mem_upperTriangularCongruenceSubgroup_iff]
  intro i l hli
  by_cases hlj : l = j
  · subst hlj; simpa [Matrix.updateCol_self] using hc_below i hli
  · simp [Matrix.updateCol_ne hlj, Matrix.one_apply_ne hli.ne']

open OrderDual in
/-- *The Iwahori factorization.* If {lean}`I` lies in the Jacobson radical, every element {lean}`g`
of the upper-triangular congruence subgroup modulo {lean}`I` is $`u \cdot l` with $`u` upper
unitriangular and $`l = u^{-1} \cdot g` lower triangular. For the Iwahori subgroup of
$`\operatorname{GL}_m` over the valuation ring of a nonarchimedean local field this writes it as the
product of its upper-unitriangular and its lower-triangular parts. -/
theorem exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul (hI : I ≤ Ring.jacobson R)
    {g : GL m R} (hg : g ∈ upperTriangularCongruenceSubgroup m I) :
    ∃ u ∈ upperUnitriangularGroup m R, ((u⁻¹ * g : GL m R) : Matrix m m R).IsLowerTriangular := by
  have := isLocalHom_of_le_jacobson hI
  -- The trailing principal blocks of `g` have unit determinants: modulo `I` they are upper
  -- triangular, with the units `diag I g j` on the diagonal.
  have hblock (i : m) :
      IsUnit ((g : Matrix m m R).toBlock (fun j ↦ toDual j < toDual i)
        (fun j ↦ toDual j < toDual i)).det :=
    isUnit_det_of_isUpperTriangular_map (f := Ideal.Quotient.mk I) (fun a b hab ↦ by
      rw [map_apply, toBlock_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact mem_upperTriangularCongruenceSubgroup_iff.mp hg hab) fun a ↦ by
      rw [toBlock_apply,
        ← UpperTriangularCongruenceSubgroup.diag_apply_val ⟨g, hg⟩]
      exact Units.isUnit _
  obtain ⟨P, hP, hPg⟩ :=
    exists_blockUnitriangular_mul_blockTriangular (b := toDual) (g : Matrix m m R) hblock
  have hPU : P.IsUpperUnitriangular := (isUpperUnitriangular_iff P).mpr
    ⟨fun _ _ hji ↦ hP.blockTriangular (toDual_lt_toDual.mpr (toDual_lt_toDual.mpr hji)),
      fun i ↦ (hP.apply_of_eq rfl).trans (one_apply_eq i)⟩
  refine ⟨hPU.toGL⁻¹, inv_mem (UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hPU), ?_⟩
  rwa [inv_inv, Units.val_mul, hPU.coe_toGL]

/-- Every diagonal matrix of units lies in the upper-triangular congruence subgroup modulo
{lean}`I`. -/
theorem diagGL_mem_upperTriangularCongruenceSubgroup (d : m → Rˣ) :
    GeneralLinearGroup.diagonal d ∈ upperTriangularCongruenceSubgroup m I :=
  mem_upperTriangularCongruenceSubgroup_iff.mpr fun _ _ hji ↦ by simp [hji.ne']

/-- Every invertible scalar matrix is upper triangular modulo {lean}`I`. -/
theorem scalar_mem_upperTriangularCongruenceSubgroup (u : Rˣ) :
    GeneralLinearGroup.scalar m u ∈ upperTriangularCongruenceSubgroup m I := by
  rw [← diagGL_const]
  exact diagGL_mem_upperTriangularCongruenceSubgroup _

/-- The diagonal of a scalar matrix modulo {lean}`I` is constant at the reduced unit. -/
@[simp]
theorem UpperTriangularCongruenceSubgroup.diag_scalar (u : Rˣ) :
    diag I ⟨GeneralLinearGroup.scalar m u, scalar_mem_upperTriangularCongruenceSubgroup u⟩ =
      fun _ ↦ Units.map (Ideal.Quotient.mk I).toMonoidHom u := by
  ext i
  simp [GeneralLinearGroup.coe_scalar]

/-- If {lean}`I` lies in the Jacobson radical, every diagonal entry of an element of the
upper-triangular congruence subgroup modulo {lean}`I` is a unit. -/
theorem isUnit_diag_of_mem_upperTriangularCongruenceSubgroup (hI : I ≤ Ring.jacobson R)
    {g : GL m R} (hg : g ∈ upperTriangularCongruenceSubgroup m I) (i : m) :
    IsUnit ((g : Matrix m m R) i i) :=
  have := isLocalHom_of_le_jacobson hI
  isUnit_of_map_unit (Ideal.Quotient.mk I) _ <| by
    rw [← UpperTriangularCongruenceSubgroup.diag_apply_val ⟨g, hg⟩]
    exact Units.isUnit _

/-- Dividing an element {lean}`g` of the upper-triangular congruence subgroup modulo {lean}`I` on
the left by {lean}`GeneralLinearGroup.diagonal d` lands in the upper-unitriangular congruence
subgroup modulo {lean}`I` iff the diagonal of {lean}`g` is congruent to {lean}`d` modulo {lean}`I`.
-/
theorem inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff {g : GL m R}
    (hg : g ∈ upperTriangularCongruenceSubgroup m I) {d : m → Rˣ} :
    (GeneralLinearGroup.diagonal d)⁻¹ * g ∈ upperUnitriangularCongruenceSubgroup m I ↔
      ∀ i, (g : Matrix m m R) i i - (d i : R) ∈ I := by
  rw [mem_upperUnitriangularCongruenceSubgroup_iff]
  have hlow : ∀ ⦃i j : m⦄, j < i → (((GeneralLinearGroup.diagonal d)⁻¹ *
      g : GL m R) : Matrix m m R) i j ∈ I := by
    intro i j hji
    rw [Units.val_mul, ← map_inv, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_mul]
    exact Ideal.mul_mem_left _ _ (mem_upperTriangularCongruenceSubgroup_iff.mp hg hji)
  refine ⟨fun ⟨_, hdiag⟩ i ↦ ?_, fun hd ↦ ⟨hlow, fun i ↦ ?_⟩⟩
  · have h := Ideal.mul_mem_left I (d i : R) (hdiag i)
    simpa [← map_inv, Matrix.diagonal_mul, mul_sub, ← mul_assoc] using h
  · have h := Ideal.mul_mem_left I ((d i)⁻¹ : Rˣ) (hd i)
    simpa [← map_inv, Matrix.diagonal_mul, mul_sub] using h

end TauCeti
