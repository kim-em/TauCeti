/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.IsLocalGaloisGroup
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Input
import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
import TauCeti.NumberTheory.Cyclotomic.PlaceFrobenius
import TauCeti.RingTheory.Invariant.Profinite.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius elements, inertia and unramified characters of henselian local field data

Let $`\Gamma` act on $`\Omega` as the Galois group of $`\Omega / K` for a henselian local field
datum ({name}`TauCeti.IsLocalGaloisGroup` for $`\Gamma`, $`K` and $`A`), and let
$`q = \operatorname{residueCard}(K, A)` be the order of the residue field of $`A \cap K`.
Then $`\Gamma` acts on $`A` by ring automorphisms with ring of invariants $`A \cap K`, and the
profinite Frobenius results of {module}`TauCeti.RingTheory.Invariant.Profinite.Frobenius`, read
at the maximal ideal of $`A`, give the existence of arithmetic Frobenius elements and the
generation of $`\Gamma` by a Frobenius element and inertia. The unramified characters are built
from the mod $`N` cyclotomic character for $`N = q^m - 1`, on which a Frobenius element acts by $`q`
({module}`TauCeti.NumberTheory.Cyclotomic.PlaceFrobenius`), followed by a character of
$`(\mathbb{Z} / N)^x` taking $`q` to $`1 / m`.

Characters $`\Gamma \to \mathbb{Q} / \mathbb{Z}` are additive homomorphisms from {name}`Additive`
$`\Gamma` to {name}`AddCircle` $`1` (over $`\mathbb{Q}`) with open kernel, that is continuous for
the discrete topology on $`\mathbb{Q} / \mathbb{Z}`.

## Main results

* {forward}`TauCeti.IsLocalGaloisGroup.isArithFrobAt_iff_isFrob`: arithmetic Frobenius elements at
  the maximal ideal of $`A` over $`A \cap K` are the Frobenius elements of $`A` for $`q`.
* {forward}`TauCeti.IsLocalGaloisGroup.exists_isFrob`: an arithmetic Frobenius element exists.
* {forward}`TauCeti.IsLocalGaloisGroup.denseRange_pow_mul_inertiaGroup`: for an arithmetic Frobenius
  element $`\varphi`, the products $`\varphi^n \cdot i` ($`n : \mathbb{N}`, $`i` in the inertia
  group) are dense in $`\Gamma`.
* {forward}`TauCeti.IsLocalGaloisGroup.isIntegral_comap`: $`A` is integral over $`A \cap K`.
* {forward}`TauCeti.IsLocalGaloisGroup.existsUnique_unramifiedChar`: for every
  $`r \in \mathbb{Q} / \mathbb{Z}` there is exactly one character of $`\Gamma` trivial on inertia
  with value $`r` at an arithmetic Frobenius element.

## Provenance

Adapted from the source's Frobenius specification lemma, the source's version of
{forward}`TauCeti.IsLocalGaloisGroup.exists_isFrob`, the source's density lemma for Frobenius powers
times inertia, the source's integrality lemma over the valuation ring below, the source's lemma that
the residue cardinality has valuation less than one and the source's unique existence lemma for
unramified characters in [grh/src/Lib/ClassField/Places/LocalFields.lean][LocalFields] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), here proved from the prime-level profinite Frobenius results of
{module}`TauCeti.RingTheory.Invariant.Profinite.Frobenius` and Tau Ceti's mod $`N` cyclotomic
character at a place.

[LocalFields]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/LocalFields.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MulAction IsLocalRing
open scoped Pointwise ValuationSubring
open ValuationSubring (coe_algebraMap_comap)

namespace TauCeti.IsLocalGaloisGroup

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGaloisGroup Γ K A]

include L in
/-- The order $`q` of the residue field of $`A \cap K` is a nonunit of {lean}`A`. -/
private theorem natCast_residueCard_mem_nonunits : (residueCard K A : Ω) ∈ A.nonunits := by
  have : Fintype (ResidueField (A.comap (algebraMap K Ω))) := .ofFinite _
  rw [← map_natCast (algebraMap K Ω), ← ValuationSubring.mem_nonunits_comap]
  have h := (ValuationSubring.coe_mem_nonunits_iff (a := (residueCard K A :
    A.comap (algebraMap K Ω)))).2 (by
      rw [← residue_eq_zero_iff, map_natCast, residueCard_def, Nat.card_eq_fintype_card]
      exact Nat.cast_card_eq_zero _)
  simpa using h

variable (Γ K) in
include L in
/-- Every element of {lean}`Γ` maps {lean}`A` to itself, so {lean}`A` is a {lean}`Γ`-invariant
subring of {lean}`Ω`. Not an instance, as {lean}`K` cannot be inferred; the action of {lean}`Γ` on
{lean}`A` is the induced one. -/
theorem isInvariantSubring : IsInvariantSubring Γ A.toSubring :=
  ⟨fun g _ hx ↦ A.smul_mem_of_mem_decompositionGroup Γ (L.mem_decompositionGroup g) hx⟩

variable (K) in
include L in
/-- An element of {lean}`Γ` is an arithmetic Frobenius element at the maximal ideal of {lean}`A`
over $`A \cap K` exactly when it is a Frobenius element of {lean}`A` for the order $`q` of the
residue field of $`A \cap K`. -/
theorem isArithFrobAt_iff_isFrob [IsInvariantSubring Γ A.toSubring] {σ : Γ} :
    IsArithFrobAt (A.comap (algebraMap K Ω)) σ (maximalIdeal A) ↔
      A.IsFrob Γ (residueCard K A) σ := by
  rw [isFrob_iff K, show residueCard K A = Nat.card (A.comap (algebraMap K Ω) ⧸
    (maximalIdeal A).under (A.comap (algebraMap K Ω))) by
      rw [A.under_maximalIdeal_comap]; exact residueCard_def K A]
  exact ⟨fun h x hx ↦ ValuationSubring.coe_mem_nonunits_iff.2 (h ⟨x, hx⟩),
    fun h x ↦ ValuationSubring.coe_mem_nonunits_iff.1 (h x x.property)⟩

include L in
/-- Existence half of {forward}`existsUnique_unramifiedChar`. -/
private theorem exists_unramifiedChar {φ : Γ} (hφ : A.IsFrob Γ (residueCard K A) φ)
    (r : AddCircle (1 : ℚ)) :
    ∃ χ : Additive Γ →+ AddCircle (1 : ℚ), IsOpen (χ.ker : Set (Additive Γ)) ∧
      (∀ g ∈ A.inertiaGroup Γ, χ (.ofMul g) = 0) ∧ χ (.ofMul φ) = r := by
  -- Write `r = a / m` and take `e ∘ χ_N` for `N = q ^ m - 1`, where `χ_N` is the mod `N`
  -- cyclotomic character, trivial on inertia with `χ_N(φ) = q`, and `e(q) = a / m`.
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective r
  have hq := one_lt_residueCard K A
  set m := x.den
  have h1 : 1 ≤ residueCard K A ^ m := Nat.one_le_pow _ _ (by omega)
  set N := residueCard K A ^ m - 1
  have : NeZero N := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_pow x.den_ne_zero hq)).ne'⟩
  have hNv : A.valuation N = 1 := by
    push_cast [N, Nat.cast_sub h1]
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left] <;> simp only [map_one, map_pow]
    exact pow_lt_one₀ zero_le
      (A.mem_nonunits_iff.1 (natCast_residueCard_mem_nonunits (Γ := Γ))) x.den_ne_zero
  have hn : Nat.card (rootsOfUnity N Ω) = N := HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N
  let ψ : Γ →* (ZMod N)ˣ :=
    (modularCyclotomicCharacter Ω hn).comp (MulSemiringAction.toRingEquiv Γ Ω)
  -- The continuity lemmas are stated through `Γ → Gal(Ω/K)` (`toAlgAut`) followed by
  -- `toRingAut`; this composite is `toRingEquiv`, since both send `g` to `x ↦ g • x`.
  have hcomp : (MulSemiringAction.toRingAut Gal(Ω/K) Ω).comp
      (MulSemiringAction.toAlgAut Γ K Ω) = MulSemiringAction.toRingEquiv Γ Ω := by
    ext g x
    rfl
  have hψ : Continuous ψ := by
    have h := (modularCyclotomicCharacter.continuous (K := K) hn).comp
      (IsProfiniteGaloisGroup.continuous_toAlgAut Γ K Ω)
    rwa [← MonoidHom.coe_comp, MonoidHom.comp_assoc, hcomp] at h
  obtain ⟨e, he⟩ := CharacterModule.exists_apply_unitOfCoprime_pow_sub_one _ m hq x.den_ne_zero
  let e' : Additive (ZMod N)ˣ →+ AddCircle (1 : ℚ) := x.num • e
  refine ⟨e'.comp ψ.toAdditive, ?_, fun g hg ↦ ?_, ?_⟩
  · have ho : IsOpen ((ψ ∘ Additive.toMul) ⁻¹' {1} : Set (Additive Γ)) :=
      (isOpen_discrete _).preimage (hψ.comp continuous_toMul)
    refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0)
      (Filter.mem_of_superset (ho.mem_nhds (by simp)) fun g hg ↦ ?_)
    simp_all [AddMonoidHom.mem_ker]
  · have h : ψ g = 1 :=
      ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup hg hn hNv
    -- `(e'.comp ψ.toAdditive) (ofMul g)` is `e' (ofMul (ψ g))` by definition
    change e' (.ofMul (ψ g)) = 0
    rw [h, ofMul_one, map_zero]
  · have hφ' : ψ φ = ZMod.unitOfCoprime _
        (Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hq) x.den_ne_zero) :=
      Units.ext (hφ.coe_modularCyclotomicCharacter_eq hn hNv)
    -- unfold the composite and the scalar multiple `e' = x.num • e`, a `let`
    change x.num • e (.ofMul (ψ φ)) = _
    rw [hφ', he, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div, Rat.num_div_den]

variable (K) in
/-- *Arithmetic Frobenius elements exist.* For a henselian local field datum, some
$`\varphi : \Gamma` is a Frobenius element for the order $`q` of the residue field of $`A \cap K`:
$`\varphi \cdot x - x^q` lies in the maximal ideal of {lean}`A` for every $`x \in A`. -/
theorem exists_isFrob : ∃ φ : Γ, A.IsFrob Γ (residueCard K A) φ := by
  have := isInvariantSubring Γ K (A := A)
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have := A.continuousSMul_of_isOpen_stabilizer fun x _ ↦ L.isOpen_stabilizer x
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant_of_profinite (A.comap (algebraMap K Ω)) Γ
    (maximalIdeal A)
  exact ⟨σ, (isArithFrobAt_iff_isFrob K).1 hσ⟩

/-- *A Frobenius element and inertia are dense.* For an arithmetic Frobenius element {lean}`φ`, the
products $`\varphi^n \cdot i` with $`n : \mathbb{N}` and $`i` in the inertia group of {lean}`A` are
dense in {lean}`Γ`. -/
theorem denseRange_pow_mul_inertiaGroup {φ : Γ} (hφ : A.IsFrob Γ (residueCard K A) φ) :
    DenseRange fun p : ℕ × A.inertiaGroup Γ ↦ φ ^ p.1 * (p.2 : Γ) := by
  have := isInvariantSubring Γ K (A := A)
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have := A.continuousSMul_of_isOpen_stabilizer fun x _ ↦ L.isOpen_stabilizer x
  intro g
  -- `g` stabilizes the maximal ideal of `A`, so it is `s * i` with `s` in the closure of the
  -- powers of `φ` and `i` in the inertia group of the maximal ideal
  have hg : g ∈ stabilizer Γ (maximalIdeal A) := by
    rw [mem_stabilizer_iff, Ideal.pointwise_smul_eq_comap]
    exact eq_maximalIdeal (Ideal.comap_isMaximal_of_equiv _)
  rw [← SetLike.mem_coe,
    ← Ideal.topologicalClosure_zpowers_mul_inertia_eq_stabilizer_of_isArithFrobAt
      (R := A.comap (algebraMap K Ω)) _ ((isArithFrobAt_iff_isFrob K).2 hφ),
    Subgroup.topologicalClosure_coe] at hg
  obtain ⟨s, hs, i, hi', rfl⟩ := hg
  have hi : i ∈ A.inertiaGroup Γ := by
    rw [ValuationSubring.mem_inertiaGroup_iff, isFrob_iff K]
    exact fun x hx ↦ by rw [pow_one]; exact ValuationSubring.coe_mem_nonunits_iff.2 (hi' ⟨x, hx⟩)
  rw [Subgroup.coe_zpowers, closure_range_zpow_eq_pow] at hs
  exact closure_mono (Set.range_subset_iff.2 fun n ↦ Set.mem_range.2 ⟨(n, ⟨i, hi⟩), rfl⟩)
    (map_mem_closure (f := (· * i)) (t := Set.range fun n : ℕ ↦ φ ^ n * i)
      (continuous_mul_const i) hs (Set.forall_mem_range.2 fun n ↦ Set.mem_range_self n))

variable (Γ) in
include L in
/-- *{lean}`A` is integral over $`A \cap K`.* For a henselian local field datum, every element of
{lean}`A` is integral over the valuation subring $`A \cap K` = {lean}`A.comap (algebraMap K Ω)` of
{lean}`K`. -/
theorem isIntegral_comap {x : Ω} (hx : x ∈ A) : IsIntegral (A.comap (algebraMap K Ω)) x := by
  have := isInvariantSubring Γ K (A := A)
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have := A.continuousSMul_of_isOpen_stabilizer fun x _ ↦ L.isOpen_stabilizer x
  obtain ⟨p, hp, hpx⟩ := (Algebra.IsInvariant.isIntegral_of_profinite
    (A := A.comap (algebraMap K Ω)) (B := A) (G := Γ)).isIntegral ⟨x, hx⟩
  refine ⟨p, hp, ?_⟩
  have he : A.subtype.comp (algebraMap (A.comap (algebraMap K Ω)) A) =
      algebraMap (A.comap (algebraMap K Ω)) Ω := RingHom.ext coe_algebraMap_comap
  simpa [Polynomial.hom_eval₂, he] using congrArg A.subtype hpx

/-- *Unramified characters.* For an arithmetic Frobenius element {lean}`φ` and
$`r \in \mathbb{Q} / \mathbb{Z}`, there is exactly one character
$`\chi : \Gamma \to \mathbb{Q} / \mathbb{Z}` with open kernel (a continuous character for the
discrete topology on $`\mathbb{Q} / \mathbb{Z}`) that vanishes on the inertia group of {lean}`A` and
takes the value {lean}`r` at {lean}`φ`. -/
theorem existsUnique_unramifiedChar {φ : Γ} (hφ : A.IsFrob Γ (residueCard K A) φ)
    (r : AddCircle (1 : ℚ)) :
    ∃! χ : Additive Γ →+ AddCircle (1 : ℚ), IsOpen (χ.ker : Set (Additive Γ)) ∧
      (∀ g ∈ A.inertiaGroup Γ, χ (.ofMul g) = 0) ∧ χ (.ofMul φ) = r := by
  refine existsUnique_of_exists_of_unique (exists_unramifiedChar hφ r) ?_
  rintro χ ψ ⟨hχ, hχI, hχφ⟩ ⟨hψ, hψI, hψφ⟩
  -- `χ - ψ` has open, hence closed, kernel, which contains the dense set of the `φ ^ n * i`.
  have ho : IsOpen ((χ - ψ).ker : Set (Additive Γ)) :=
    AddSubgroup.isOpen_mono (H₁ := χ.ker ⊓ ψ.ker) (fun g hg ↦ by
      simp_all [AddMonoidHom.mem_ker]) (hχ.inter hψ)
  have hS : IsClosed {g : Γ | Additive.ofMul g ∈ (χ - ψ).ker} :=
    (AddSubgroup.isClosed_of_isOpen _ ho).preimage continuous_ofMul
  have hsub : Set.range (fun p : ℕ × A.inertiaGroup Γ ↦ φ ^ p.1 * (p.2 : Γ)) ⊆
      {g : Γ | Additive.ofMul g ∈ (χ - ψ).ker} := by
    rintro _ ⟨⟨n, i, hi⟩, rfl⟩
    simp [AddMonoidHom.mem_ker, ofMul_mul, ofMul_pow, hχI i hi, hψI i hi, hχφ, hψφ]
  refine AddMonoidHom.ext fun g ↦ sub_eq_zero.1 ?_
  exact closure_minimal hsub hS (denseRange_pow_mul_inertiaGroup hφ (Additive.toMul g))

end TauCeti.IsLocalGaloisGroup
