/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid
public import TauCeti.NumberTheory.HeckeRing.Normalizer
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Integral
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup

import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.NumberTheory.Padics.Matrix
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The local $`p`-adic Hecke rings of $`\operatorname{GL}_n`

Inside $`\operatorname{GL}_n(\mathbb{Q}_p)` consider the compact open subgroup
$`K = \operatorname{GL}_n(\mathbb{Z}_p)` ({name}`TauCeti.GLPadicInt`) and the submonoid
$`\Delta_p = M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p)` of invertible matrices with
entries in $`\mathbb{Z}_p`. This file shows that $`(K, \Delta_p)` and
$`(K, \operatorname{GL}_n(\mathbb{Q}_p))` are Hecke pairs, which founds the _integral_ local Hecke
ring $`H(\operatorname{GL}_n(\mathbb{Z}_p), \Delta_p)` and the _rational_ local Hecke ring
$`H(\operatorname{GL}_n(\mathbb{Z}_p), \operatorname{GL}_n(\mathbb{Q}_p))`, and embeds the first
into the second by enlarging the submonoid.

These are the local counterparts of the global rings
{name (full := HeckeRing.GLn.IntegralHeckeRing) (scope := "TauCeti.NumberTheory.HeckeRing.GLn.Basic")}`IntegralHeckeRing`
and
{name (full := HeckeRing.GLn.FullHeckeRing) (scope := "TauCeti.NumberTheory.HeckeRing.GLn.Rational")}`FullHeckeRing`.
Rhodes and Shemanske compare the $`p`-primary part of the integral Hecke ring of
$`\operatorname{GL}_n` over $`\mathbb{Z}` with the integral local ring, by sending a $`p`-primary
lattice to its $`\mathbb{Z}_p`-completion; that comparison is made in
{module -checked}`TauCeti.NumberTheory.HeckeRing.GLn.Padic.Comparison`. The central scalar
$`p I` lies in $`\Delta_p` while, in positive rank, $`p^{-1} I` does not, and its double coset
becomes a unit of the rational local ring ({forward}`HeckeRing.GLn.padicScalarUnit`).

The heart is that *every element of $`\operatorname{GL}_n(\mathbb{Q}_p)` commensurates
$`\operatorname{GL}_n(\mathbb{Z}_p)`* ({forward}`HeckeRing.GLn.commensurator_glPadicInt_eq_top`).
Since $`\operatorname{GL}_n(\mathbb{Z}_p)` is the subgroup
$`\operatorname{integralGL}(\mathbb{Z}_p, \mathbb{Q}_p, \iota)` ({name}`HeckeRing.GLn.integralGL`)
of integral points ({forward}`HeckeRing.GLn.glPadicInt_eq_integralGL`) and the quotients of
$`\mathbb{Z}_p` by nonzero ideals are finite, this is the case $`\mathbb{Z}_p \subset \mathbb{Q}_p`
of {name}`HeckeRing.GLn.commensurator_integralGL_eq_top`, the congruence-subgroup argument for the
fraction field of a ring with finite quotients. Made explicit, every conjugate
$`g \operatorname{GL}_n(\mathbb{Z}_p) g^{-1}` contains the principal congruence subgroup of some
level $`p^N` ({forward}`HeckeRing.GLn.exists_map_mem_conjAct_of_mem_ker`).

## Main definitions

* {forward}`HeckeRing.GLn.padicIntEntries` of $`\iota` and $`p`: the submonoid
  $`M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p)` of
  $`\operatorname{GL}_n(\mathbb{Q}_p)`, for any finite index type $`\iota`.
* {forward}`HeckeRing.GLn.PadicIntegralHeckeRing` and
  {forward}`HeckeRing.GLn.PadicRationalHeckeRing` of $`n` and $`p`: the Hecke rings of
  $`(\operatorname{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p))`
  and $`(\operatorname{GL}_n(\mathbb{Z}_p), \operatorname{GL}_n(\mathbb{Q}_p))` over $`\mathbb{Z}`.
* {forward}`HeckeRing.GLn.padicIntegralToRationalRingHom`: the injective ring homomorphism between
  them, over any coefficient semiring.
* {forward}`HeckeRing.GLn.padicScalarElem`: the central coset $`[K (p I) K]` in the integral local
  Hecke ring, over any coefficient semiring.
* {name}`TauCeti.GLPadicInt.openSubgroup` of $`p`: the subgroup
  $`\operatorname{GL}_n(\mathbb{Z}_p)` of $`\operatorname{GL}_n(\mathbb{Q}_p)`, packaged as an open
  subgroup, and {name}`TauCeti.GLPadicInt.compactOpenSubgroup` of $`p`: the same subgroup packaged
  as a compact open subgroup; both are defined in
  {module}`TauCeti.NumberTheory.Padics.GeneralLinearGroup.Integral`, next to
  {name}`TauCeti.GLPadicInt.isOpen` and {name}`TauCeti.GLPadicInt.isCompact`. Membership in
  {name}`TauCeti.GLPadicInt.openSubgroup` of $`p` is membership in
  $`\operatorname{integralGL}(\mathbb{Z}_p, \mathbb{Q}_p, n)`
  ({forward}`TauCeti.GLPadicInt.mem_openSubgroup`), as is membership in
  {name}`TauCeti.GLPadicInt.compactOpenSubgroup` of $`p`
  ({forward}`TauCeti.GLPadicInt.mem_compactOpenSubgroup`), and its underlying subgroup is
  $`\operatorname{integralGL}(\mathbb{Z}_p, \mathbb{Q}_p, n)`
  ({forward}`TauCeti.GLPadicInt.toSubgroup_openSubgroup_eq_integralGL`).
* {forward}`HeckeRing.GLn.integralGL_valuationSubring_normedFieldValuation_eq`: the integral
  points at the norm valuation subring of $`\mathbb{Q}_p` are the integral points at
  $`\mathbb{Z}_p`.

## Main results

* {forward}`HeckeRing.GLn.mem_padicIntEntries_iff` and
  {forward}`HeckeRing.GLn.mem_padicIntEntries_iff_norm_le_one`: membership in $`\Delta_p` is
  integrality of the entries.
* {forward}`HeckeRing.GLn.mem_glPadicInt_iff_mem_padicIntEntries_and_inv_mem`:
  $`g \in \operatorname{GL}_n(\mathbb{Z}_p)` exactly when $`g` and $`g^{-1}` lie in $`\Delta_p`.
* {forward}`HeckeRing.GLn.glPadicInt_eq_integralGL`: $`\operatorname{GL}_n(\mathbb{Z}_p)` is the
  subgroup of integral points $`\operatorname{integralGL}(\mathbb{Z}_p, \mathbb{Q}_p, \iota)`.
* {forward}`HeckeRing.GLn.commensurator_glPadicInt_eq_top`: the commensurator of
  $`\operatorname{GL}_n(\mathbb{Z}_p)` in $`\operatorname{GL}_n(\mathbb{Q}_p)` is the whole group.
* {forward}`HeckeRing.GLn.exists_map_mem_conjAct_of_mem_ker`: every conjugate
  $`g \operatorname{GL}_n(\mathbb{Z}_p) g^{-1}` contains the elements of
  $`\operatorname{GL}_n(\mathbb{Z}_p)` congruent to $`1` modulo some power of $`p`.
* the {name}`IsHeckeTriple` instances for $`(\Delta_p, \operatorname{GL}_n(\mathbb{Z}_p))` and
  $`(\operatorname{GL}_n(\mathbb{Q}_p), \operatorname{GL}_n(\mathbb{Z}_p))`.
* {forward}`HeckeRing.GLn.padicScalar_mem_padicIntEntries` and
  {forward}`HeckeRing.GLn.padicScalar_inv_notMem_padicIntEntries`: $`p I \in \Delta_p`, and
  $`p^{-1} I \notin \Delta_p` in positive rank.
* {forward}`HeckeRing.GLn.padicScalarUnit`, {forward}`HeckeRing.GLn.val_padicScalarUnit` and
  {forward}`HeckeRing.GLn.val_inv_padicScalarUnit`: the central coset $`[K (p I) K]` of the
  integral local ring is a unit of the rational one, with inverse $`[K (p^{-1} I) K]`.
* {forward}`HeckeRing.GLn.val_padicScalarUnit_pow`: its powers are the cosets $`[K (p^k I) K]`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1.
* {cite "rhodes1999"}[J. A. Rhodes and T. R. Shemanske,
  _Rationality theorems for Hecke operators on GLₙ_], §3.
-/

public section

open Matrix Subgroup Subgroup.Commensurable TauCeti
open scoped Pointwise HeckeCosetModule

namespace HeckeRing.GLn

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n p : ℕ) [Fact p.Prime]

section Subgroups

/-- The submonoid $`M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p)` of
$`\operatorname{GL}_n(\mathbb{Q}_p)`: invertible matrices over $`\mathbb{Q}_p` whose entries are
{lean}`p`-adic integers. Membership is characterized by {forward}`mem_padicIntEntries_iff` and
{forward}`mem_padicIntEntries_iff_norm_le_one`. -/
noncomputable def padicIntEntries : Submonoid (GL ι ℚ_[p]) :=
  ((PadicInt.Coe.ringHom (p := p)).mapMatrix (m := ι)).range.toSubmonoid.comap
    (Units.coeHom _)

variable {ι p}

/-- The entrywise image of a matrix over $`\mathbb{Z}_p` is its image under the ring homomorphism
$`M_n(\mathbb{Z}_p) \to M_n(\mathbb{Q}_p)`, through which it is multiplicative. -/
private lemma map_coe_eq_mapMatrix (A : Matrix ι ι ℤ_[p]) :
    A.map ((↑) : ℤ_[p] → ℚ_[p]) = (PadicInt.Coe.ringHom (p := p)).mapMatrix A :=
  (rfl)

/-- Membership in $`M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p)`: {lean}`g` is the
entrywise image of a matrix over $`\mathbb{Z}_p`. -/
theorem mem_padicIntEntries_iff {g : GL ι ℚ_[p]} :
    g ∈ padicIntEntries ι p ↔
      ∃ A : Matrix ι ι ℤ_[p], A.map ((↑) : ℤ_[p] → ℚ_[p]) = g := by
  simp_rw [padicIntEntries, Submonoid.mem_comap, Subring.mem_toSubmonoid, RingHom.mem_range,
    map_coe_eq_mapMatrix, Units.coeHom_apply]

/-- Membership in $`M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p)`: every entry has
{lean}`p`-adic norm at most $`1`. -/
theorem mem_padicIntEntries_iff_norm_le_one {g : GL ι ℚ_[p]} :
    g ∈ padicIntEntries ι p ↔ ∀ i j, ‖(g : Matrix ι ι ℚ_[p]) i j‖ ≤ 1 := by
  rw [mem_padicIntEntries_iff]
  refine ⟨?_, fun h ↦ ⟨Matrix.of fun i j ↦ ⟨_, h i j⟩, by ext; rfl⟩⟩
  rintro ⟨A, hA⟩ i j
  rw [← hA]
  exact (A i j).property

/-- *$`\operatorname{GL}_n(\mathbb{Z}_p)` inside $`\operatorname{GL}_n(\mathbb{Q}_p)`*: an
invertible {lean}`p`-adic matrix lies in $`\operatorname{GL}_n(\mathbb{Z}_p)` exactly when both it
and its inverse have entries in $`\mathbb{Z}_p`. -/
theorem mem_glPadicInt_iff_mem_padicIntEntries_and_inv_mem {g : GL ι ℚ_[p]} :
    g ∈ GLPadicInt ι p ↔ g ∈ padicIntEntries ι p ∧ g⁻¹ ∈ padicIntEntries ι p := by
  simp_rw [mem_padicIntEntries_iff_norm_le_one]
  exact GLPadicInt.mem_iff_inv

/--
$`\operatorname{GL}_n(\mathbb{Z}_p) \le M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p)`.
-/
theorem glPadicInt_le_padicIntEntries :
    (GLPadicInt ι p).toSubmonoid ≤ padicIntEntries ι p :=
  fun _ hg ↦ (mem_glPadicInt_iff_mem_padicIntEntries_and_inv_mem.mp hg).1

end Subgroups

section Commensurator

variable {ι p}

/-- $`\operatorname{GL}_n(\mathbb{Z}_p)` is the subgroup {lean}`integralGL ℤ_[p] ℚ_[p] ι` of
integral points of $`\operatorname{GL}_n(\mathbb{Q}_p)`. -/
theorem glPadicInt_eq_integralGL : GLPadicInt ι p = integralGL ℤ_[p] ℚ_[p] ι := by
  ext g
  exact GLPadicInt.mem_iff_exists_map

/-- *Every element of $`\operatorname{GL}_n(\mathbb{Q}_p)` commensurates
$`\operatorname{GL}_n(\mathbb{Z}_p)`*: the case $`\mathbb{Z}_p \subset \mathbb{Q}_p` of
{name}`commensurator_integralGL_eq_top`. -/
theorem commensurator_glPadicInt_eq_top : commensurator (GLPadicInt ι p) = ⊤ := by
  rw [glPadicInt_eq_integralGL]
  exact commensurator_integralGL_eq_top

/-- The integral local Hecke pair
$`(\operatorname{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p))`. -/
instance instIsHeckeTriplePadicIntEntriesGLPadicInt :
    IsHeckeTriple (padicIntEntries ι p) (GLPadicInt ι p) (GLPadicInt ι p) :=
  IsHeckeTriple.of_diagonal glPadicInt_le_padicIntEntries
    (by rw [commensurator_glPadicInt_eq_top]; exact le_top)

/-- The rational local Hecke pair
$`(\operatorname{GL}_n(\mathbb{Z}_p), \operatorname{GL}_n(\mathbb{Q}_p))`. -/
instance instIsHeckeTripleTopGLPadicInt :
    IsHeckeTriple (⊤ : Submonoid (GL ι ℚ_[p])) (GLPadicInt ι p) (GLPadicInt ι p) :=
  IsHeckeTriple.of_diagonal le_top (by rw [commensurator_glPadicInt_eq_top]; exact le_top)

end Commensurator

section Congruence

variable {ι p}

/-- *Every conjugate of $`\operatorname{GL}_n(\mathbb{Z}_p)` contains a principal congruence
subgroup*: for $`g \in \operatorname{GL}_n(\mathbb{Q}_p)` there is $`N` such that every element of
$`\operatorname{GL}_n(\mathbb{Z}_p)` congruent to $`1` modulo $`p^N` lies in
$`g \operatorname{GL}_n(\mathbb{Z}_p) g^{-1}`. -/
theorem exists_map_mem_conjAct_of_mem_ker (g : GL ι ℚ_[p]) :
    ∃ N : ℕ, ∀ γ ∈ (GeneralLinearGroup.map (PadicInt.toZModPow (p := p) N)).ker,
      GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) γ ∈
        ConjAct.toConjAct g • GLPadicInt ι p := by
  obtain ⟨m, A, hA⟩ := exists_map_padicInt_eq_pow_smul (p := p) (g : Matrix ι ι ℚ_[p])
  obtain ⟨k, B, hB⟩ := exists_map_padicInt_eq_pow_smul (p := p) (↑g⁻¹ : Matrix ι ι ℚ_[p])
  refine ⟨m + k, fun γ hγ ↦ ?_⟩
  obtain ⟨C, hC⟩ := PadicInt.exists_eq_one_add_pow_smul_of_mem_ker hγ
  rw [mem_conjAct_smul_iff, glPadicInt_eq_integralGL]
  refine inv_mul_map_mul_mem_integralGL_of_eq_one_add_smul (IsFractionRing.injective ℤ_[p] ℚ_[p])
    (b := (p : ℤ_[p]) ^ m) (c := (p : ℤ_[p]) ^ k) (A := A) (B := B) ?_ ?_ (by rw [hC, pow_add])
  · rw [← algebraMap_smul ℚ_[p], map_pow, map_natCast]
    exact hA
  · rw [← algebraMap_smul ℚ_[p], map_pow, map_natCast]
    exact hB

end Congruence

section Rings

/-- The integral local Hecke ring
$`H(\operatorname{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p))`
over $`\mathbb{Z}`. -/
abbrev PadicIntegralHeckeRing := 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) ℤ

/-- The rational local Hecke ring
$`H(\operatorname{GL}_n(\mathbb{Z}_p), \operatorname{GL}_n(\mathbb{Q}_p))` over $`\mathbb{Z}`. -/
abbrev PadicRationalHeckeRing := 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) ℤ

/-- *The integral local Hecke ring inside the rational one*: enlarging
$`M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p)` to $`\operatorname{GL}_n(\mathbb{Q}_p)`
embeds
$`H(\operatorname{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p))`
into $`H(\operatorname{GL}_n(\mathbb{Z}_p), \operatorname{GL}_n(\mathbb{Q}_p))`, over any
coefficient semiring {lean}`R`. -/
noncomputable def padicIntegralToRationalRingHom (R : Type*) [Semiring R] :
    𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) R →+*
      𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) R :=
  HeckeCosetModule.mapSubmonoidRingHom R le_top

/-- {name}`padicIntegralToRationalRingHom` sends a basis element to the basis element of the same
double coset. -/
@[simp]
theorem padicIntegralToRationalRingHom_single (R : Type*) [Semiring R]
    (D : HeckeCoset (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p))
    (b : R) :
    padicIntegralToRationalRingHom n p R (HeckeCosetModule.single R D b) =
      HeckeCosetModule.single R (D.map le_top le_rfl le_rfl) b :=
  HeckeCosetModule.mapSubmonoidRingHom_single R le_top D b

/-- {name}`padicIntegralToRationalRingHom` is injective. -/
theorem padicIntegralToRationalRingHom_injective (R : Type*) [Semiring R] :
    Function.Injective (padicIntegralToRationalRingHom n p R) :=
  HeckeCosetModule.mapSubmonoidRingHom_injective R le_top

end Rings

section Scalar

/-- The central scalar matrix $`p I` in $`\operatorname{GL}_n(\mathbb{Q}_p)`. -/
noncomputable def padicScalar : GL (Fin n) ℚ_[p] :=
  GeneralLinearGroup.scalar (Fin n)
    (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- Defining equation for {name}`padicScalar`: the scalar element of the unit {lean}`p` of
$`\mathbb{Q}_p`. -/
theorem padicScalar_def :
    padicScalar n p = GeneralLinearGroup.scalar (Fin n)
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) :=
  (rfl)

/-- The underlying matrix of {name}`padicScalar` is the scalar matrix $`p I`. -/
@[simp]
theorem coe_padicScalar :
    (padicScalar n p : Matrix (Fin n) (Fin n) ℚ_[p]) = Matrix.scalar (Fin n) (p : ℚ_[p]) :=
  (rfl)

/-- The underlying matrix of the inverse of {name}`padicScalar` is the scalar matrix $`p^{-1} I`. -/
-- Not a simp lemma: `Matrix.coe_units_inv` and `coe_padicScalar` already rewrite the left-hand
-- side to the matrix inverse of `p I`, so the simpNF linter rejects it.
theorem coe_inv_padicScalar :
    (↑(padicScalar n p)⁻¹ : Matrix (Fin n) (Fin n) ℚ_[p]) =
      Matrix.scalar (Fin n) (p : ℚ_[p])⁻¹ := by
  rw [padicScalar, ← map_inv, GeneralLinearGroup.coe_scalar, Units.val_inv_eq_inv_val,
    Units.val_mk0]

/-- $`p I` is central in $`\operatorname{GL}_n(\mathbb{Q}_p)`. -/
theorem padicScalar_mem_center : padicScalar n p ∈ center (GL (Fin n) ℚ_[p]) := by
  rw [GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨_, rfl⟩

/-- $`p I` has entries in $`\mathbb{Z}_p`. -/
theorem padicScalar_mem_padicIntEntries : padicScalar n p ∈ padicIntEntries (Fin n) p := by
  refine mem_padicIntEntries_iff_norm_le_one.mpr fun i j ↦ ?_
  rw [coe_padicScalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le)
  · simp

/-- In positive rank, $`p^{-1} I` does not have entries in $`\mathbb{Z}_p`: the coset
$`[K (p^{-1} I) K]`, the inverse of $`[K (p I) K]` in the rational local Hecke ring, is not a double
coset of the integral local Hecke pair. -/
theorem padicScalar_inv_notMem_padicIntEntries [NeZero n] :
    (padicScalar n p)⁻¹ ∉ padicIntEntries (Fin n) p := by
  rw [mem_padicIntEntries_iff_norm_le_one]
  intro h
  have h00 := h 0 0
  rw [coe_inv_padicScalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq, norm_inv, Padic.norm_p,
    inv_inv] at h00
  exact (Fact.out : p.Prime).one_lt.not_ge (mod_cast h00)

/-- Right multiplication by $`(p I)^k` multiplies a matrix by $`p^k`. -/
theorem coe_mul_padicScalar_pow (g : GL (Fin n) ℚ_[p]) (k : ℕ) :
    ((g * padicScalar n p ^ k : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) =
      (p : ℚ_[p]) ^ k • (g : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  rw [padicScalar, ← map_pow, GeneralLinearGroup.coe_mul_scalar, Units.val_pow_eq_pow_val,
    Units.val_mk0]

variable (S : Type*) [Semiring S]

/-- The central coset $`[K (p I) K]` as an element of the integral local Hecke ring over {lean}`S`.
-/
noncomputable def padicScalarElem : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S :=
  HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
    ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) 1

/-- Defining equation for the sealed definition {name}`padicScalarElem`. -/
theorem padicScalarElem_def :
    padicScalarElem n p S = HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p)
      (GLPadicInt (Fin n) p) ⟨padicScalar n p, padicScalar_mem_padicIntEntries n p⟩) 1 :=
  (rfl)

/-- *The central coset $`[K (p I) K]` is a unit of the rational local Hecke ring* over {lean}`S`,
with inverse $`[K (p^{-1} I) K]`, since $`p I` is central. -/
noncomputable def padicScalarUnit :
    (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S)ˣ :=
  HeckeCosetModule.unitOfMemNormalizer S (Submonoid.mem_top _) (Submonoid.mem_top _)
    (center_le_normalizer _ (padicScalar_mem_center n p))

/-- The underlying element of {name}`padicScalarUnit` is the basis element $`[K (p I) K]` of the
rational local Hecke ring. -/
theorem val_padicScalarUnit_eq_single :
    (padicScalarUnit n p S : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) =
      HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨padicScalar n p, Submonoid.mem_top _⟩) 1 :=
  HeckeCosetModule.val_unitOfMemNormalizer _ _ _ _

/-- The underlying element of {name}`padicScalarUnit` is the image of the central coset
{name}`padicScalarElem` of the integral local Hecke ring. -/
@[simp]
theorem val_padicScalarUnit :
    (padicScalarUnit n p S : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) =
      padicIntegralToRationalRingHom n p S (padicScalarElem n p S) := by
  rw [val_padicScalarUnit_eq_single, padicScalarElem_def]
  simp only [padicIntegralToRationalRingHom_single, HeckeCoset.map_mk]
  exact congrArg (HeckeCosetModule.single S · 1)
    (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion le_top _).symm)

/-- The inverse of {name}`padicScalarUnit` is the central coset $`[K (p^{-1} I) K]`. -/
@[simp]
theorem val_inv_padicScalarUnit :
    (↑(padicScalarUnit n p S)⁻¹ : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) =
      HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨(padicScalar n p)⁻¹, Submonoid.mem_top _⟩) 1 :=
  HeckeCosetModule.val_inv_unitOfMemNormalizer _ _ _ _

/-- The {lean}`k`-th power of the central unit $`[K (p I) K]` is the coset $`[K (p^k I) K]`. -/
theorem val_padicScalarUnit_pow (k : ℕ) :
    (↑(padicScalarUnit n p S ^ k) : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) =
      HeckeCosetModule.single S (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨padicScalar n p ^ k, Submonoid.mem_top _⟩) 1 :=
  HeckeCosetModule.val_unitOfMemNormalizer_pow _ _ _ _ k

/-- The central coset $`[K (p I) K]` of the integral local Hecke ring becomes a unit in the rational
one. -/
@[simp]
theorem isUnit_padicIntegralToRationalRingHom_padicScalarElem :
    IsUnit (padicIntegralToRationalRingHom n p S (padicScalarElem n p S)) :=
  val_padicScalarUnit n p S ▸ (padicScalarUnit n p S).isUnit

end Scalar

universe u

noncomputable section PadicInfrastructure

/-- The integral points of {lean}`GL n ℚ_[p]` at the norm valuation subring of $`\mathbb{Q}_p` are
the integral points at $`\mathbb{Z}_p`. The norm valuation subring of $`\mathbb{Q}_p` has carrier
$`\mathbb{Z}_p`. -/
theorem integralGL_valuationSubring_normedFieldValuation_eq {n : Type u} [Fintype n]
    [DecidableEq n] :
    integralGL (NormedField.valuation (K := ℚ_[p])).valuationSubring ℚ_[p] n =
      integralGL ℤ_[p] ℚ_[p] n :=
  (rfl)

end PadicInfrastructure

end HeckeRing.GLn

namespace TauCeti.GLPadicInt

/-- The subgroup underlying {lean}`GLPadicInt.openSubgroup (n := n) p` is
$`\operatorname{integralGL}(\mathbb{Z}_p, \mathbb{Q}_p, n)`. -/
@[simp]
theorem toSubgroup_openSubgroup_eq_integralGL {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    (GLPadicInt.openSubgroup (n := n) p : Subgroup (GL n ℚ_[p])) =
      HeckeRing.GLn.integralGL ℤ_[p] ℚ_[p] n :=
  (GLPadicInt.toSubgroup_openSubgroup p).trans
    HeckeRing.GLn.glPadicInt_eq_integralGL

/-- Membership in {lean}`GLPadicInt.openSubgroup (n := n) p` is membership in
$`\operatorname{integralGL}(\mathbb{Z}_p, \mathbb{Q}_p, n)`. -/
@[simp]
theorem mem_openSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] {g : GL n ℚ_[p]} :
    g ∈ GLPadicInt.openSubgroup (n := n) p ↔
      g ∈ HeckeRing.GLn.integralGL ℤ_[p] ℚ_[p] n := by
  rw [← OpenSubgroup.mem_toSubgroup, toSubgroup_openSubgroup_eq_integralGL]

/-- Membership in {lean}`GLPadicInt.compactOpenSubgroup (n := n) p` is membership in
$`\operatorname{integralGL}(\mathbb{Z}_p, \mathbb{Q}_p, n)`. -/
@[simp]
theorem mem_compactOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] {g : GL n ℚ_[p]} :
    g ∈ GLPadicInt.compactOpenSubgroup (n := n) p ↔
      g ∈ HeckeRing.GLn.integralGL ℤ_[p] ℚ_[p] n := by
  rw [← CompactOpenSubgroup.mem_toOpenSubgroup, GLPadicInt.toOpenSubgroup_compactOpenSubgroup,
    mem_openSubgroup]

end TauCeti.GLPadicInt
