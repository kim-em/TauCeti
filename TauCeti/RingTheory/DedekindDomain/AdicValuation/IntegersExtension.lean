/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.Valuation.Integers
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed integer rings of an extension of Dedekind domains

Let $`R \subseteq B` be Dedekind domains with fraction fields $`K \subseteq L`, and let $`w` be a
height-one prime of $`B` lying over the height-one prime $`v` of $`R`. The canonical map
$`K_v \to L_w` restricts to a ring homomorphism
{name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension)}`adicCompletionIntegersExtension`
from $`\mathcal{O}_v` to $`\mathcal{O}_w`, the rings of integers of the two completions.

This file turns that restriction into an algebra structure of $`\mathcal{O}_w` over
$`\mathcal{O}_v`, in the AdicCompletionExtension scope where the algebra structure of $`L_w` over
$`K_v` already lives, and proves the facts needed to use the extension
$`\mathcal{O}_w / \mathcal{O}_v` as an extension of Dedekind domains: it is compatible with $`L_w`
as a $`K_v`-algebra, it is torsion-free, it is compatible with the global map $`R \to B`, the
maximal ideal of $`\mathcal{O}_w` lies over that of $`\mathcal{O}_v`, the maximal ideal of
$`\mathcal{O}_v` extends to $`\mathfrak{m}_w^e(w \mid v)`, divisibility by a uniformizer of
$`\mathcal{O}_v` and denominator clearing in $`L_w` are governed by the $`w`-adic valuation, and the
residue-field degree of $`\mathcal{O}_w / \mathcal{O}_v` equals $`f(w \mid v)`. These are the
hypotheses that ideal-theoretic constructions such as
$`\operatorname{differentIdeal}(\mathcal{O}_v, \mathcal{O}_w)`, {name}`Ideal.LiesOver`, and the
ramification index and inertia degree of $`\mathcal{O}_w / \mathcal{O}_v` take as input, and they
make the local extension comparable with the global one along $`B \to \mathcal{O}_w`.

## Main definitions

* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtensionAlgebra`: the algebra
  structure of $`\mathcal{O}_w` over $`\mathcal{O}_v` given by
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension)}`adicCompletionIntegersExtension`,
  available in the AdicCompletionExtension scope.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension_injective`: the map
  on completed integer rings is injective.
* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension_surjective_of_surjective`:
  if
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension)}`adicCompletionExtension`
  is surjective, then
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension)}`adicCompletionIntegersExtension`
  is surjective.
* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension_algebraMap` and
  {forward}`IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionExtension_algebraMap`: the
  completed integer and field maps extend the global maps $`R \to B` and $`K \to L`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers_isScalarTower`:
  $`\mathcal{O}_v`, $`\mathcal{O}_w` and $`L_w` form a scalar tower, so the two ways of letting
  $`\mathcal{O}_v` act on $`L_w` agree.
* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers_isTorsionFree`:
  $`\mathcal{O}_w` is a torsion-free $`\mathcal{O}_v`-module.
* {forward}`IsDedekindDomain.HeightOneSpectrum.isLocalHom_algebraMap_adicCompletionIntegers`: the
  canonical map $`\mathcal{O}_v \to \mathcal{O}_w` is a local ring homomorphism.
* {forward}`IsDedekindDomain.HeightOneSpectrum.maximalIdeal_adicCompletionIntegers_liesOver`: the
  maximal ideal of $`\mathcal{O}_w` lies over the maximal ideal of $`\mathcal{O}_v`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.valued_algebraMap_adicCompletion_of_irreducible` and
  {forward}`IsDedekindDomain.HeightOneSpectrum.map_maximalIdeal_adicCompletionIntegers_eq_pow`: a
  uniformizer of $`\mathcal{O}_v` has $`L_w`-valuation $`\exp (-e(w \mid v))`, so
  $`\mathfrak{m}_v \cdot \mathcal{O}_w = \mathfrak{m}_w^e(w \mid v)`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.exists_smul_eq_adicCompletionIntegers_iff_valued_le`
  and
  {forward}`IsDedekindDomain.HeightOneSpectrum.exists_forall_pow_smul_mem_adicCompletionIntegers`:
  divisibility in $`\mathcal{O}_w` by a uniformizer of $`\mathcal{O}_v` and clearing denominators in
  $`L_w` by powers of elements of $`K_v` of valuation $`< 1`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.finrank_residueField_adicCompletionIntegers`: the
  residue-field degree of $`\mathcal{O}_w / \mathcal{O}_v` equals the global inertia degree
  {name}`Ideal.inertiaDeg` of the ideal {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`w`
  over $`R`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter II, §4 and §6.
-/

public section
noncomputable section

open IsDedekindDomain
open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

section Extension

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

section ExplicitFields

variable (K L)

/-- The map $`\mathcal{O}_v \to \mathcal{O}_w` on completed integer rings is injective: it is a
restriction of a ring homomorphism out of the field $`K_v`. -/
theorem adicCompletionIntegersExtension_injective :
    Function.Injective (adicCompletionIntegersExtension K L v w) := by
  intro x y h
  apply Subtype.val_injective
  apply (adicCompletionExtension K L v w).injective
  rw [← coe_adicCompletionIntegersExtension, ← coe_adicCompletionIntegersExtension, h]

/-- If the canonical map $`K_v \to L_w` on completions is surjective, then its restriction
$`\mathcal{O}_v \to \mathcal{O}_w` to the completed integer rings is surjective. -/
theorem adicCompletionIntegersExtension_surjective_of_surjective
    (h : Function.Surjective (adicCompletionExtension K L v w)) :
    Function.Surjective (adicCompletionIntegersExtension K L v w) := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  intro y
  obtain ⟨x, hx⟩ := h y.val
  have hx_mem : x ∈ v.adicCompletionIntegers K := by
    rw [mem_adicCompletionIntegers]
    have hpow : (Valued.v x) ^ Ideal.ramificationIdx w.asIdeal R ≤ 1 := by
      rw [← valued_adicCompletionExtension K L v w x, hx]
      exact (mem_adicCompletionIntegers B L w).mp y.property
    exact (pow_le_one_iff
      (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne').mp hpow
  exact ⟨⟨x, hx_mem⟩, Subtype.ext ((coe_adicCompletionIntegersExtension K L v w
    ⟨x, hx_mem⟩).trans hx)⟩

/-- The map $`\mathcal{O}_v \to \mathcal{O}_w` on completed integer rings extends the global map
$`R \to B`. -/
@[simp]
theorem adicCompletionIntegersExtension_algebraMap (r : R) :
    adicCompletionIntegersExtension K L v w (algebraMap R (v.adicCompletionIntegers K) r) =
      algebraMap B (w.adicCompletionIntegers L) (algebraMap R B r) := by
  apply Subtype.val_injective
  rw [coe_adicCompletionIntegersExtension, algebraMap_adicCompletionIntegers_apply,
    algebraMap_adicCompletionIntegers_apply, adicCompletionExtension_coe,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R B L]

/-- The algebra structure on $`\mathcal{O}_w` over $`\mathcal{O}_v` induced by
{name}`adicCompletionIntegersExtension`, available in the AdicCompletionExtension scope. -/
@[reducible]
def adicCompletionIntegersExtensionAlgebra :
    Algebra (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) :=
  (adicCompletionIntegersExtension K L v w).toAlgebra

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtensionAlgebra

/-- The algebra map of {name}`adicCompletionIntegersExtensionAlgebra` is
{name}`adicCompletionIntegersExtension`. -/
@[simp]
theorem algebraMap_adicCompletionIntegersExtensionAlgebra :
    algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) =
      adicCompletionIntegersExtension K L v w :=
  RingHom.algebraMap_toAlgebra _

/-- The completed integer rings $`\mathcal{O}_v \subseteq \mathcal{O}_w` and the completion $`L_w`
form a scalar tower. Here $`\mathcal{O}_v` acts on $`L_w` through $`K_v`, so this says the two ways
of letting $`\mathcal{O}_v` act on $`L_w` agree. -/
theorem adicCompletionIntegers_isScalarTower :
    IsScalarTower (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)
      (w.adicCompletion L) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K) (v.adicCompletion K),
      algebraMap_adicCompletionExtensionAlgebra, algebraMap_adicCompletionIntegersExtensionAlgebra]
    exact (coe_adicCompletionIntegersExtension K L v w x).symm

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers_isScalarTower

/-- $`\mathcal{O}_w` is a torsion-free $`\mathcal{O}_v`-module. -/
theorem adicCompletionIntegers_isTorsionFree :
    Module.IsTorsionFree (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective,
    algebraMap_adicCompletionIntegersExtensionAlgebra]
  exact adicCompletionIntegersExtension_injective K L v w

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers_isTorsionFree

/-- The canonical map $`\mathcal{O}_v \to \mathcal{O}_w` of completed integer rings is a local ring
homomorphism. -/
theorem isLocalHom_algebraMap_adicCompletionIntegers :
    IsLocalHom (algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)) := by
  rw [algebraMap_adicCompletionIntegersExtensionAlgebra]
  refine ⟨fun x hx ↦ IsLocalRing.notMem_maximalIdeal.mp ?_⟩
  rw [← comap_maximalIdeal_adicCompletionIntegersExtension K L v w, Ideal.mem_comap]
  exact IsLocalRing.notMem_maximalIdeal.mpr hx

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.isLocalHom_algebraMap_adicCompletionIntegers

/-- The maximal ideal of $`\mathcal{O}_w` lies over the maximal ideal of $`\mathcal{O}_v`. -/
theorem maximalIdeal_adicCompletionIntegers_liesOver :
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L)).LiesOver
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
  ⟨by
    rw [Ideal.under_def, algebraMap_adicCompletionIntegersExtensionAlgebra,
      comap_maximalIdeal_adicCompletionIntegersExtension]⟩

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.maximalIdeal_adicCompletionIntegers_liesOver

end ExplicitFields

/-- The map $`K_v \to L_w` on completed fields extends the global map $`K \to L`. -/
theorem algebraMap_adicCompletionExtension_algebraMap (x : K) :
    algebraMap (v.adicCompletion K) (w.adicCompletion L) (algebraMap K (v.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (algebraMap K L x) := by
  simp [algebraMap_adicCompletionExtensionAlgebra, algebraMap_adicCompletion,
    adicCompletionExtension_coe]

/-- The {lean}`w`-adic valuation in $`L_w` of an irreducible element of $`\mathcal{O}_v` equals
$`\exp (-e(w \mid v))`. -/
theorem valued_algebraMap_adicCompletion_of_irreducible {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (w.adicCompletion L) π) =
      WithZero.exp (-(w.asIdeal.ramificationIdx R : ℤ)) := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  rw [IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K) (v.adicCompletion K),
    algebraMap_adicCompletionExtensionAlgebra, valued_adicCompletionExtension,
    v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ, ← WithZero.exp_nsmul]
  simp

/-- The maximal ideal of $`\mathcal{O}_v` extends to $`\mathfrak{m}_w^e(w \mid v)`. -/
theorem map_maximalIdeal_adicCompletionIntegers_eq_pow :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).map
        (algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)) =
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers L) ^ w.asIdeal.ramificationIdx R := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  refine w.span_singleton_eq_maximalIdeal_pow ?_
  rw [← IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)]
  exact v.valued_algebraMap_adicCompletion_of_irreducible (L := L) w hπ

/-- An element of $`\mathcal{O}_w` is an $`\mathcal{O}_w`-multiple of a uniformizer {lean}`π` of
$`\mathcal{O}_v` if and only if its {lean}`w`-adic valuation in $`L_w` is at most
$`\exp (-e(w \mid v))`. -/
theorem exists_smul_eq_adicCompletionIntegers_iff_valued_le {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) {z : w.adicCompletionIntegers L} :
    (∃ q : w.adicCompletionIntegers L, π • q = z) ↔
      Valued.v (z : w.adicCompletion L) ≤ WithZero.exp (-(w.asIdeal.ramificationIdx R : ℤ)) := by
  simp only [Algebra.smul_def, eq_comm (b := z), ← dvd_def,
    (adicCompletionIntegers.integers L w).dvd_iff_le,
    ← IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K) (w.adicCompletionIntegers L),
    v.valued_algebraMap_adicCompletion_of_irreducible (L := L) w hπ,
    ValuationSubring.algebraMap_apply]

/-- Multiplying any element of $`L_w` by all sufficiently high powers of an element of $`K_v` of
valuation $`< 1` lands in $`\mathcal{O}_w`. -/
theorem exists_forall_pow_smul_mem_adicCompletionIntegers {a : v.adicCompletion K}
    (ha : Valued.v a < 1) (z : w.adicCompletion L) :
    ∃ N : ℕ, ∀ m ≥ N, a ^ m • z ∈ w.adicCompletionIntegers L := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  have he : w.asIdeal.ramificationIdx R ≠ 0 :=
    (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne'
  have haw : Valued.v (algebraMap (v.adicCompletion K) (w.adicCompletion L) a) < 1 := by
    rw [algebraMap_adicCompletionExtensionAlgebra, valued_adicCompletionExtension]
    exact pow_lt_one₀ zero_le ha he
  simpa only [Filter.eventually_atTop, Algebra.smul_def, map_pow, Valuation.mem_integer_iff,
    mem_adicCompletionIntegers] using
    (Valued.v : Valuation (w.adicCompletion L) _).eventually_pow_mul_mem_integer haw z

/-- The residue-field extension degree of $`\mathcal{O}_w / \mathcal{O}_v` equals
{lean}`w.asIdeal.inertiaDeg R`. -/
@[simp]
theorem finrank_residueField_adicCompletionIntegers :
    Module.finrank (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
        (IsLocalRing.ResidueField (w.adicCompletionIntegers L)) = w.asIdeal.inertiaDeg R := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal]
  -- `IsLocalRing.ResidueField R` is defined as `R ⧸ maximalIdeal R` with the same `Module`
  -- instance, matching the codomain of `residueFieldEquivAdicCompletionIntegers`.
  refine (Algebra.finrank_eq_of_equiv_equiv
    (v.residueFieldEquivAdicCompletionIntegers (K := K))
    (w.residueFieldEquivAdicCompletionIntegers (K := L))
    (RingHom.ext fun x ↦ ?_)).symm
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    Ideal.Quotient.algebraMap_mk_of_liesOver,
    v.residueFieldEquivAdicCompletionIntegers_apply_mk,
    w.residueFieldEquivAdicCompletionIntegers_apply_mk,
    algebraMap_adicCompletionIntegersExtensionAlgebra, adicCompletionIntegersExtension_algebraMap]

end Extension

end IsDedekindDomain.HeightOneSpectrum
