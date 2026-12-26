/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Filtration
import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilizer of the lattice of a diagonal cocharacter

Let $`B` be a commutative ring and $`\xi \in B`; the motivating case is $`B = B^+_{\mathrm{dR}}`
with $`\xi` a generator of the kernel of $`\theta`. For a cocharacter $`\mu = (k_i)` of the diagonal
torus of $`\operatorname{GL}_n`, the positive loop group $`\operatorname{GL}_n(B)` meets its
conjugate $`\mu(\xi) \operatorname{GL}_n(B) \mu(\xi)^{-1}` in the stabilizer of the lattice
$`\mu(\xi) B^n`. This file computes that stabilizer: a matrix over $`B` preserves $`\mu(\xi) B^n`
exactly when its $`(i, j)` entry is divisible by $`\xi^{k i - k j}` whenever $`k(j) < k(i)`.

The matrices with this divisibility form a subalgebra of
{forward_lean}`Matrix n n B`, {forward}`TauCeti.diagonalLatticeSubalgebra` applied to $`k` and
$`\xi`, defined for every $`\xi`, and its invertible elements form the subgroup
{forward}`TauCeti.diagonalLatticeStabilizer` applied to $`k` and $`\xi` of
$`\operatorname{GL}(n, B)`. When $`B \to K` is
injective and $`\xi` becomes a unit in $`K`, these are the matrices $`A` with
$`\mu(\xi)^{-1} A \mu(\xi)` integral, equivalently those with
$`A \mu(\xi) B^n \subseteq \mu(\xi) B^n`; for $`g \in \operatorname{GL}_n(B)` the inclusion
$`g \mu(\xi) B^n \subseteq \mu(\xi) B^n` is then an equality.

At $`\xi = 0` the divisibility says that the entries with $`k(j) < k(i)` vanish, i.e. that the
matrix is block triangular for $`k` ({name}`Matrix.BlockTriangular`); in $`\operatorname{GL}_n` this
is the parabolic $`P^-_{\mu}` of the nonpositive weights of $`\mu`. Reducing modulo $`\xi` maps the
stabilizer into $`P^-_{\mu}(B / \xi)`, and onto it when $`\xi` lies in the Jacobson radical. More
generally, for $`\xi` regular, on the congruence subgroup of level $`m`, whose elements are
$`1 + \xi^m X`, the stabilizer is cut out by $`\xi^{k i - k j - m} \mid X i j`; so, when moreover
$`\xi` lies in the Jacobson radical and $`m \ge 1`, its image in the graded piece $`X \bmod \xi`
consists of the matrices supported on the weights $`k i - k j \le m` of $`\mu`.

## Main definitions

* {forward}`TauCeti.diagonalLatticeSubalgebra` of k and ξ: the matrices whose $`(i, j)` entry is
  divisible by $`\xi^{k i - k j}` whenever $`k(j) < k(i)`.
* {forward}`TauCeti.diagonalLatticeStabilizer` of k and ξ: its group of units, a subgroup of
  $`\operatorname{GL}(n, B)`.

## Main results

* {forward}`TauCeti.mem_diagonalLatticeSubalgebra_iff_map_le`:
  $`A \in \operatorname{diagonalLatticeSubalgebra}(k, \xi)` iff
  $`A \mu(\xi) B^n \subseteq \mu(\xi) B^n`.
* {forward}`TauCeti.mem_diagonalLatticeSubalgebra_iff_exists_map_mul_diagonal_eq`: the same
  condition says that $`\mu(\xi)^{-1} A \mu(\xi)` has entries in $`B`.
* {forward}`TauCeti.mem_diagonalLatticeStabilizer_iff_map_eq`: $`g \in \operatorname{GL}_n(B)` lies
  in the stabilizer iff $`g \mu(\xi) B^n = \mu(\xi) B^n`.
* {forward}`TauCeti.diagonalLatticeSubalgebra_zero`: at $`\xi = 0` the subalgebra is Mathlib's
  {name}`Matrix.blockTriangularSubalgebra` of the block-triangular matrices.
* {forward}`TauCeti.map_diagonalLatticeStabilizer`: if $`\xi` lies in the Jacobson radical,
  reduction modulo $`\xi` maps the stabilizer onto the block-triangular subgroup of
  $`\operatorname{GL}_n(B / \xi)`.
* {forward}`TauCeti.pow_smul_mem_diagonalLatticeSubalgebra_iff`: for $`\xi` regular,
  $`\xi^m X` lies in the subalgebra iff $`\xi^{k i - k j - m} \mid X i j` for all $`i, j`.
* {forward}`TauCeti.exists_mem_diagonalLatticeStabilizer_eq_one_add_pow_smul_iff`: for $`\xi`
  regular and in the Jacobson radical and $`m \ge 1`, the reductions modulo $`\xi` of the $`X` with
  $`1 + \xi^m X` in the stabilizer are the matrices vanishing at the weights $`k(i) - k(j) > m`.

## References

* L. Fargues, P. Scholze, _Geometrization of the local Langlands correspondence_, Proposition
  VI.2.4 and its proof.
* A. Caraiani, P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), proof of Proposition 3.4.3.
-/

public section

variable {B : Type*} [CommRing B] {n : Type*} [Fintype n] [DecidableEq n]

namespace TauCeti

open Matrix

/-- *The matrices preserving the lattice of a diagonal cocharacter.* For $`k : n \to \mathbb{Z}` and
$`\xi \in B`, the subalgebra of matrices $`A` whose $`(i, j)` entry is divisible by
$`\xi^{k i - k j}` whenever $`k(j) < k(i)`. When $`B \to K` is injective and {lean}`ξ` becomes a
unit in $`K`, these are the matrices $`A` with $`\mu(\xi)^{-1} A \mu(\xi)` integral, for
$`\mu = (k_i)`, equivalently those preserving the lattice $`\mu(\xi) B^n`
({forward}`mem_diagonalLatticeSubalgebra_iff_map_le`). -/
def diagonalLatticeSubalgebra (k : n → ℤ) (ξ : B) : Subalgebra B (Matrix n n B) where
  carrier := {A | ∀ i j, ξ ^ (k i - k j).toNat ∣ A i j}
  mul_mem' {A A'} hA hA' i j := by
    rw [Matrix.mul_apply]
    -- `k i - k j ≤ (k i - k l)⁺ + (k l - k j)⁺` for every intermediate index `l`.
    exact Finset.dvd_sum fun l _ ↦ (pow_dvd_pow ξ (by omega)).trans
      ((pow_add ξ _ _).symm ▸ mul_dvd_mul (hA i l) (hA' l j))
  add_mem' hA hA' i j := dvd_add (hA i j) (hA' i j)
  algebraMap_mem' r i j := by
    rw [algebraMap_matrix_apply]
    split_ifs with h
    · simp [h]
    · exact dvd_zero _

/-- A matrix lies in the subalgebra iff $`\xi^{(k(i) - k(j))^+}` divides its $`(i, j)` entry for all
$`i, j`. -/
@[simp]
theorem mem_diagonalLatticeSubalgebra {k : n → ℤ} {ξ : B} {A : Matrix n n B} :
    A ∈ diagonalLatticeSubalgebra k ξ ↔ ∀ i j, ξ ^ (k i - k j).toNat ∣ A i j :=
  Iff.rfl

/-- Only the entries with $`k(j) < k(i)` are constrained: the others are divisible by
$`\xi^0 = 1`. -/
theorem mem_diagonalLatticeSubalgebra_iff_forall_lt {k : n → ℤ} {ξ : B} {A : Matrix n n B} :
    A ∈ diagonalLatticeSubalgebra k ξ ↔ ∀ i j, k j < k i → ξ ^ (k i - k j).toNat ∣ A i j := by
  refine ⟨fun hA i j _ ↦ hA i j, fun hA i j ↦ ?_⟩
  by_cases h : k j < k i
  · exact hA i j h
  · rw [show (k i - k j).toNat = 0 by omega, pow_zero]
    exact one_dvd _

/-- A ring map {lean}`φ` takes the subalgebra for {lean}`ξ` into the subalgebra for {lean}`φ ξ`. -/
theorem map_mem_diagonalLatticeSubalgebra {B' : Type*} [CommRing B'] (φ : B →+* B')
    {k : n → ℤ} {ξ : B} {A : Matrix n n B} (hA : A ∈ diagonalLatticeSubalgebra k ξ) :
    A.map φ ∈ diagonalLatticeSubalgebra k (φ ξ) :=
  mem_diagonalLatticeSubalgebra.2 fun i j ↦ by
    simpa only [map_apply, map_pow] using map_dvd φ (hA i j)

/-- *At $`\xi = 0` the subalgebra consists of the block-triangular matrices*: those whose entries
with $`k(j) < k(i)` vanish. -/
@[simp]
theorem diagonalLatticeSubalgebra_zero (k : n → ℤ) :
    diagonalLatticeSubalgebra k (0 : B) = blockTriangularSubalgebra B B k := by
  ext A
  rw [mem_diagonalLatticeSubalgebra_iff_forall_lt, mem_blockTriangularSubalgebra]
  refine ⟨fun hA i j h ↦ ?_, fun hA i j h ↦ by rw [hA h]; exact dvd_zero _⟩
  have := hA i j h
  rwa [zero_pow (by omega), zero_dvd_iff] at this

/-- *Reduction modulo {lean}`ξ` is block triangular.* A matrix in the subalgebra for {lean}`ξ`
reduces modulo {lean}`ξ` to a block-triangular matrix: its entries with {lean}`k j < k i` vanish. -/
theorem blockTriangular_map_mk_of_mem_diagonalLatticeSubalgebra {k : n → ℤ} {ξ : B}
    {A : Matrix n n B} (hA : A ∈ diagonalLatticeSubalgebra k ξ) :
    (A.map (Ideal.Quotient.mk (Ideal.span {ξ}))).BlockTriangular k := by
  rw [← mem_blockTriangularSubalgebra (R := B ⧸ Ideal.span {ξ}), ← diagonalLatticeSubalgebra_zero,
    ← Ideal.Quotient.mk_singleton_self ξ]
  exact map_mem_diagonalLatticeSubalgebra _ hA

/-- *Multiples of a power of a regular {lean}`ξ`.* If {lean}`ξ` is regular, $`\xi^m X` lies in the
subalgebra exactly when $`\xi^{k i - k j - m}` divides $`X(i, j)` for all $`i, j`; so only the
entries at the weights $`k(i) - k(j) > m` are constrained. -/
theorem pow_smul_mem_diagonalLatticeSubalgebra_iff {ξ : B} (hξ : IsLeftRegular ξ) (m : ℕ)
    {k : n → ℤ} {X : Matrix n n B} :
    ξ ^ m • X ∈ diagonalLatticeSubalgebra k ξ ↔ ∀ i j, ξ ^ (k i - k j - m).toNat ∣ X i j := by
  simp only [mem_diagonalLatticeSubalgebra, Matrix.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rcases le_total (k i - k j) m with h | h
  · rw [show (k i - k j - m).toNat = 0 by omega, pow_zero]
    exact iff_of_true ((pow_dvd_pow ξ (by omega)).trans (dvd_mul_right _ _)) (one_dvd _)
  · rw [show (k i - k j).toNat = m + (k i - k j - m).toNat by omega, pow_add]
    exact (hξ.pow m).dvd_cancel_left

/-- *The stabilizer of the lattice of a diagonal cocharacter.* The units of
{lean}`diagonalLatticeSubalgebra k ξ`, as a subgroup of {lean}`GL n B`. When $`B \to K` is injective
and {lean}`ξ` becomes a unit in $`K`, this is the stabilizer of $`\mu(\xi) B^n` in
$`\operatorname{GL}_n(B)` ({forward}`mem_diagonalLatticeStabilizer_iff_map_eq`), i.e.
$`\operatorname{GL}_n(B) \cap \mu(\xi) \operatorname{GL}_n(B) \mu(\xi)^{-1}`. -/
def diagonalLatticeStabilizer (k : n → ℤ) (ξ : B) : Subgroup (GL n B) :=
  (diagonalLatticeSubalgebra k ξ).toSubmonoid.units

/-- An element of {lean}`GL n B` lies in {lean}`diagonalLatticeStabilizer k ξ` iff its matrix lies
in {lean}`diagonalLatticeSubalgebra k ξ`. -/
@[simp]
theorem mem_diagonalLatticeStabilizer {k : n → ℤ} {ξ : B} {g : GL n B} :
    g ∈ diagonalLatticeStabilizer k ξ ↔ (g : Matrix n n B) ∈ diagonalLatticeSubalgebra k ξ := by
  rw [diagonalLatticeStabilizer, Submonoid.mem_units_iff, coe_units_inv]
  exact ⟨And.left, fun h ↦ ⟨h, nonsing_inv_mem h⟩⟩

/-- *Reduction of the stabilizer modulo {lean}`ξ`.* If {lean}`ξ` lies in the Jacobson radical of
{lean}`B`, the reduction modulo {lean}`ξ` maps the stabilizer for {lean}`ξ` onto the
block-triangular subgroup of $`\operatorname{GL}_n(B / \xi)`, the stabilizer for $`0` (see
{name}`diagonalLatticeSubalgebra_zero`). -/
theorem map_diagonalLatticeStabilizer {ξ : B} (hξ : ξ ∈ Ring.jacobson B) (k : n → ℤ) :
    (diagonalLatticeStabilizer k ξ).map
        (GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {ξ}))) =
      diagonalLatticeStabilizer k 0 := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨g, hg, rfl⟩
    rw [mem_diagonalLatticeStabilizer, ← Ideal.Quotient.mk_singleton_self ξ]
    exact map_mem_diagonalLatticeSubalgebra _ (mem_diagonalLatticeStabilizer.1 hg)
  · -- Lift `g` entrywise, choosing the lift `0` at the entries forced to vanish.
    rw [mem_diagonalLatticeStabilizer, diagonalLatticeSubalgebra_zero,
      mem_blockTriangularSubalgebra] at hg
    obtain ⟨A, hA, hA0⟩ := exists_map_eq_and_apply_eq_zero Ideal.Quotient.mk_surjective
      (g : Matrix n n (B ⧸ Ideal.span {ξ})) (fun i j ↦ k j < k i) fun i j h ↦ hg h
    have hAmem : A ∈ diagonalLatticeSubalgebra k ξ :=
      mem_diagonalLatticeSubalgebra_iff_forall_lt.2 fun i j h ↦ by
        rw [hA0 i j h]
        exact dvd_zero _
    -- The determinant of `A` is a unit modulo the Jacobson radical, hence a unit.
    have hdet : IsUnit A.det := by
      have := isLocalHom_of_le_jacobson ((Ideal.span_singleton_le_iff_mem _).2 hξ)
      refine IsUnit.of_map (Ideal.Quotient.mk (Ideal.span {ξ})) _ ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hA]
      exact (g.isUnit).map detMonoidHom
    refine ⟨GeneralLinearGroup.mk'' A hdet, mem_diagonalLatticeStabilizer.2 hAmem, ?_⟩
    ext : 1
    simpa using hA

/-- *The graded pieces of the stabilizer.* Let {lean}`ξ` be regular and in the Jacobson radical, and
$`1 \le m`. A matrix {lean}`Y` over $`B / \xi` is $`X \bmod \xi` for an element $`1 + \xi^m X` of
the stabilizer iff {lean}`Y` vanishes at every entry of weight $`k(i) - k(j) > m`. So the image of
the intersection of the stabilizer with the {lean}`m`-th congruence subgroup in the {lean}`m`-th
graded piece consists of the matrices supported on the weights $`\le m` of $`\mu`. -/
theorem exists_mem_diagonalLatticeStabilizer_eq_one_add_pow_smul_iff {ξ : B}
    (hreg : IsLeftRegular ξ) (hξ : ξ ∈ Ring.jacobson B) {m : ℕ} (hm : 1 ≤ m) (k : n → ℤ)
    {Y : Matrix n n (B ⧸ Ideal.span {ξ})} :
    (∃ g ∈ diagonalLatticeStabilizer k ξ, ∃ X : Matrix n n B,
      (g : Matrix n n B) = 1 + ξ ^ m • X ∧ X.map (Ideal.Quotient.mk (Ideal.span {ξ})) = Y) ↔
      ∀ i j, (m : ℤ) < k i - k j → Y i j = 0 := by
  constructor
  · rintro ⟨g, hg, X, hgX, rfl⟩ i j h
    -- `ξ ^ m X = g - 1` lies in the subalgebra, so `ξ ∣ ξ ^ (k i - k j - m) ∣ X i j`.
    have hX : ξ ^ m • X ∈ diagonalLatticeSubalgebra k ξ := by
      rw [← add_mem_cancel_left (one_mem _), ← hgX]
      exact mem_diagonalLatticeStabilizer.1 hg
    have := (pow_smul_mem_diagonalLatticeSubalgebra_iff hreg m).1 hX i j
    rw [map_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (dvd_pow_self ξ (by omega)).trans this
  · intro hY
    -- Lift `Y` entrywise, choosing the lift `0` at the entries of weight `> m`.
    obtain ⟨X, hX, hX0⟩ := exists_map_eq_and_apply_eq_zero Ideal.Quotient.mk_surjective Y _ hY
    have hXmem : 1 + ξ ^ m • X ∈ diagonalLatticeSubalgebra k ξ := by
      refine add_mem (one_mem _) ((pow_smul_mem_diagonalLatticeSubalgebra_iff hreg m).2
        fun i j ↦ ?_)
      by_cases h : (m : ℤ) < k i - k j
      · rw [hX0 i j h]
        exact dvd_zero _
      · rw [show (k i - k j - m).toNat = 0 by omega, pow_zero]
        exact one_dvd _
    have hdet : IsUnit (1 + ξ ^ m • X).det :=
      isUnit_det_one_add_smul (Ideal.pow_mem_of_mem _ hξ m (by omega)) X
    exact ⟨GeneralLinearGroup.mk'' _ hdet, mem_diagonalLatticeStabilizer.2 hXmem, X, rfl, hX⟩

section Lattice

variable {K : Type*} [CommRing K] [Algebra B K] {ξ : B}

/-- Entrywise form of $`\mu(\xi)^{-1} A \mu(\xi)` being integral: $`A i j \xi^{k j} = \xi^{k i} a`
in {lean}`K` for some $`a \in B`. -/
private theorem mem_diagonalLatticeSubalgebra_iff_forall_exists
    (hinj : Function.Injective (algebraMap B K)) (hξ : IsUnit (algebraMap B K ξ)) {k : n → ℤ}
    {A : Matrix n n B} :
    A ∈ diagonalLatticeSubalgebra k ξ ↔ ∀ i j, ∃ a : B,
      algebraMap B K (A i j) * (hξ.unit ^ k j : Kˣ) = (hξ.unit ^ k i : Kˣ) * algebraMap B K a := by
  rw [mem_diagonalLatticeSubalgebra]
  refine ⟨fun hA i j ↦ ?_, fun h i j ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hA i j
    rcases le_total (k j) (k i) with hle | hle
    · refine ⟨b, ?_⟩
      rw [hξ.val_unit_zpow_eq_mul_algebraMap_pow_of_le hle, hb, map_mul]
      ring
    · refine ⟨A i j * ξ ^ (k j - k i).toNat, ?_⟩
      rw [hξ.val_unit_zpow_eq_mul_algebraMap_pow_of_le hle, map_mul]
      ring
  · obtain ⟨a, ha⟩ := h i j
    rcases le_total (k j) (k i) with hle | hle
    · -- Cancel the unit `ξ ^ k j` in `A i j ξ ^ k j = ξ ^ k j ξ ^ (k i - k j) a`.
      refine ⟨a, hinj ((Units.mul_right_inj (hξ.unit ^ k j)).1 ?_)⟩
      rw [map_mul, ← mul_assoc, ← hξ.val_unit_zpow_eq_mul_algebraMap_pow_of_le hle, ← ha]
      exact mul_comm _ _
    · rw [show (k i - k j).toNat = 0 by omega, pow_zero]
      exact one_dvd _

/-- *The subalgebra is the intersection with the conjugate.* If $`B \to K` is injective and
{lean}`ξ` becomes a unit in {lean}`K`, a matrix {lean}`A` over {lean}`B` lies in
{lean}`diagonalLatticeSubalgebra k ξ` iff $`\mu(\xi)^{-1} A \mu(\xi)` has entries in {lean}`B`, i.e.
$`A \mu(\xi) = \mu(\xi) A'` for a matrix $`A'` over {lean}`B`. -/
theorem mem_diagonalLatticeSubalgebra_iff_exists_map_mul_diagonal_eq
    (hinj : Function.Injective (algebraMap B K)) (hξ : IsUnit (algebraMap B K ξ)) {k : n → ℤ}
    {A : Matrix n n B} :
    A ∈ diagonalLatticeSubalgebra k ξ ↔ ∃ A' : Matrix n n B,
      A.map (algebraMap B K) * diagonal (fun i ↦ ((hξ.unit ^ k i : Kˣ) : K)) =
        diagonal (fun i ↦ ((hξ.unit ^ k i : Kˣ) : K)) * A'.map (algebraMap B K) := by
  rw [mem_diagonalLatticeSubalgebra_iff_forall_exists hinj hξ]
  constructor
  · intro h
    choose A' hA' using h
    exact ⟨of A', by ext i j; simp [mul_diagonal, diagonal_mul, hA']⟩
  · rintro ⟨A', hA'⟩ i j
    exact ⟨A' i j, by simpa [mul_diagonal, diagonal_mul] using congrFun (congrFun hA' i) j⟩

/-- *The subalgebra preserves the lattice.* If $`B \to K` is injective and {lean}`ξ` becomes a unit
in {lean}`K`, a matrix {lean}`A` over {lean}`B` lies in {lean}`diagonalLatticeSubalgebra k ξ` iff it
maps the lattice $`\mu(\xi) B^n` of $`\mu = (k_i)` into itself. -/
theorem mem_diagonalLatticeSubalgebra_iff_map_le (hinj : Function.Injective (algebraMap B K))
    (hξ : IsUnit (algebraMap B K ξ)) {k : n → ℤ} {A : Matrix n n B} :
    A ∈ diagonalLatticeSubalgebra k ξ ↔
      (diagonalLattice k hξ).map ((A.map (algebraMap B K)).mulVecLin.restrictScalars B) ≤
        diagonalLattice k hξ := by
  rw [mem_diagonalLatticeSubalgebra_iff_forall_exists hinj hξ]
  constructor
  · intro h
    choose a ha using h
    rintro _ ⟨v, hv, rfl⟩
    choose c hc using mem_diagonalLattice.1 hv
    -- `(A v)_i = ∑ j, A i j ξ ^ k j c j = ξ ^ k i ∑ j, a i j c j`.
    refine mem_diagonalLattice.2 fun i ↦ ⟨∑ j, a i j * c j, ?_⟩
    simp only [LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec, dotProduct, map_apply, hc,
      map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ha, mul_assoc]
  · intro h i j
    -- Test the inclusion on the basis vector `ξ ^ k j e_j` of the lattice.
    have hv : Pi.single j ((hξ.unit ^ k j : Kˣ) : K) ∈ diagonalLattice k hξ := by
      refine mem_diagonalLattice.2 fun i' ↦ ?_
      rcases eq_or_ne i' j with rfl | hne
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hne]⟩
    obtain ⟨b, hb⟩ := mem_diagonalLattice.1 (h (Submodule.mem_map_of_mem hv)) i
    exact ⟨b, by simpa [mulVec, dotProduct, Pi.single_apply] using hb⟩

/-- *The stabilizer of the lattice of a diagonal cocharacter.* If $`B \to K` is injective and
{lean}`ξ` becomes a unit in {lean}`K`, an element $`g \in \operatorname{GL}_n(B)` lies in
{lean}`diagonalLatticeStabilizer k ξ` iff $`g \mu(\xi) B^n = \mu(\xi) B^n`. -/
theorem mem_diagonalLatticeStabilizer_iff_map_eq (hinj : Function.Injective (algebraMap B K))
    (hξ : IsUnit (algebraMap B K ξ)) {k : n → ℤ} {g : GL n B} :
    g ∈ diagonalLatticeStabilizer k ξ ↔
      (diagonalLattice k hξ).map
        (((g : Matrix n n B).map (algebraMap B K)).mulVecLin.restrictScalars B) =
          diagonalLattice k hξ := by
  rw [mem_diagonalLatticeStabilizer]
  refine ⟨fun hg ↦ le_antisymm ((mem_diagonalLatticeSubalgebra_iff_map_le hinj hξ).1 hg) ?_,
    fun h ↦ (mem_diagonalLatticeSubalgebra_iff_map_le hinj hξ).2 h.le⟩
  -- The inverse matrix maps the lattice into itself, so `v = g (g⁻¹ v)` lies in `g μ(ξ) Bⁿ`.
  have hinv := (mem_diagonalLatticeSubalgebra_iff_map_le hinj hξ).1 (nonsing_inv_mem hg)
  intro v hv
  refine ⟨_, hinv (Submodule.mem_map_of_mem hv), ?_⟩
  simp [mulVec_mulVec, GeneralLinearGroup.coe_map_mul_map_inv]

end Lattice

end TauCeti
