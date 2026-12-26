/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.Ideal.LiesOver
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed integer rings are an integral closure

Let $`R \subseteq B` be Dedekind domains with fraction fields $`K \subseteq L`, and let $`w` be a
height-one prime of $`B` lying over the height-one prime $`v` of $`R`, both with finite residue
fields. The completions $`K_v` and $`L_w` are then nonarchimedean local fields and the canonical map
$`K_v \to L_w` makes $`L_w` a valuative extension of $`K_v`, inside which the completed integer
rings sit as $`\mathcal{O}_v \subseteq \mathcal{O}_w`.

This file proves that $`L_w` is a finite extension of $`K_v`, that $`\mathcal{O}_w` is the integral
closure of $`\mathcal{O}_v` in $`L_w`, and that $`\mathcal{O}_w` is a finite $`\mathcal{O}_v`-module
of rank $`[L_w : K_v]`. Together with the algebra structure, the scalar towers and the
torsion-freeness of $`\mathcal{O}_w` over $`\mathcal{O}_v`, and with the {name}`IsFractionRing`,
{name}`IsIntegrallyClosed` and {name}`IsDedekindDomain` instances that the valuation subring of a
complete discretely valued field already carries, these are the hypotheses that the different ideal
and the conductor of the local extension $`\mathcal{O}_w / \mathcal{O}_v` take, so that those
objects can be formed at all.

The integrality criterion is that of a complete discretely valued field: the valuation of $`L_w` is
the unique extension of the valuation of $`K_v`, so an element of $`L_w` is integral over
$`\mathcal{O}_v` exactly when its valuation is at most $`1`. The finiteness of $`\mathcal{O}_w` over
$`\mathcal{O}_v` is transported from {name}`TauCeti.integerRingModuleFinite`, which is proved for
the ring of integers of a valuative relation, rather than deduced from the integral closure by
{name}`IsIntegralClosure.finite`: the latter assumes separability of $`L_w / K_v`, which holds for a
number field but not for a local field of equal characteristic, whereas the transport is
unconditional.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletion_moduleFinite`: $`L_w` is a finite
  $`K_v`-module for the canonical algebra structure.
* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers_isIntegralClosure`:
  $`\mathcal{O}_w` is the integral closure of $`\mathcal{O}_v` in $`L_w`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.norm_mem_adicCompletionIntegers`: the norm of $`L_w`
  over $`K_v` carries $`\mathcal{O}_w` into $`\mathcal{O}_v`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers_moduleFinite` and
  {forward}`IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletionIntegers`: $`\mathcal{O}_w` is
  a finite $`\mathcal{O}_v`-module, of rank $`[L_w : K_v]`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.exists_adicCompletionExtension_norm_eq_mul`: an
  element of $`\mathcal{O}_w` divides in $`\mathcal{O}_w` the image of its norm over $`K_v`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.integerEquivAdicCompletionIntegers_algebraMap`: the
  identifications $`\mathcal{O}[K_v] = \mathcal{O}_v` and $`\mathcal{O}[L_w] = \mathcal{O}_w`
  commute with the two maps between the integer rings.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter II, §4 and §6.
* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter II, §2.
-/

public section
noncomputable section

open IsDedekindDomain ValuativeRel
open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
  [Finite (B ⧸ w.asIdeal)]

variable (K L)

/-- *A completion of an extension is a finite extension of completions.* For the canonical algebra
structure of {name}`adicCompletionExtension`, $`L_w` is a finite $`K_v`-module. Mathlib's instance
for an adic completion assumes that {lean}`K` and {lean}`L` are number fields and holds for an
arbitrary compatible algebra structure; this one is about the canonical structure over an arbitrary
Dedekind base. -/
theorem adicCompletion_moduleFinite :
    Module.Finite (v.adicCompletion K) (w.adicCompletion L) := by
  have := Ideal.finite_quotient_of_liesOver v.asIdeal w.asIdeal
  exact TauCeti.finite_of_valuativeExtension _ _

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.adicCompletion_moduleFinite

/-- *$`\mathcal{O}_w` is the integral closure of $`\mathcal{O}_v` in $`L_w`.* An element of $`L_w`
is integral over $`\mathcal{O}_v` exactly when its valuation is at most $`1`, because the valuation
of $`L_w` is the unique extension of the valuation of $`K_v`. -/
theorem adicCompletionIntegers_isIntegralClosure :
    IsIntegralClosure (w.adicCompletionIntegers L) (v.adicCompletionIntegers K)
      (w.adicCompletion L) where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff := by
    have := Ideal.finite_quotient_of_liesOver v.asIdeal w.asIdeal
    intro x
    rw [Valuation.Integers.isIntegral_iff_valuation_le_one
        (v.valuation_integers_adicCompletionIntegers (K := K)) x,
      ← w.mem_adicCompletionIntegers_iff_valuation_le_one (K := L) x]
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers_isIntegralClosure

variable {K L} in
/-- *The local norm preserves integrality.* The norm of $`L_w` over $`K_v` carries the completed
integer ring $`\mathcal{O}_w` into $`\mathcal{O}_v`: an element of $`\mathcal{O}_w` is integral over
$`\mathcal{O}_v`, hence so is its norm, and the integral elements of $`K_v` are those of valuation
at most $`1`. -/
theorem norm_mem_adicCompletionIntegers {x : w.adicCompletion L}
    (hx : x ∈ w.adicCompletionIntegers L) :
    Algebra.norm (v.adicCompletion K) x ∈ v.adicCompletionIntegers K := by
  have := Ideal.finite_quotient_of_liesOver v.asIdeal w.asIdeal
  have hint : IsIntegral (v.adicCompletionIntegers K) x :=
    (IsIntegralClosure.isIntegral_iff (A := w.adicCompletionIntegers L)).2 ⟨⟨x, hx⟩, rfl⟩
  exact (v.mem_adicCompletionIntegers_iff_valuation_le_one (K := K) _).2
    ((Valuation.Integers.isIntegral_iff_v_le_one
      (v.valuation_integers_adicCompletionIntegers (K := K))).1
      (Algebra.isIntegral_norm (v.adicCompletion K) hint))

omit [Finite (B ⧸ w.asIdeal)] in
/-- *The identifications of the integer rings are natural.* The identifications
$`\mathcal{O}[K_v] = \mathcal{O}_v` and $`\mathcal{O}[L_w] = \mathcal{O}_w` commute with the map
$`\mathcal{O}[K_v] \to \mathcal{O}[L_w]` of the valuative extension and the map
$`\mathcal{O}_v \to \mathcal{O}_w` of {name}`adicCompletionIntegersExtension`, both of which are
restrictions of the canonical map $`K_v \to L_w`. -/
@[simp]
theorem integerEquivAdicCompletionIntegers_algebraMap (x : 𝒪[v.adicCompletion K]) :
    w.integerEquivAdicCompletionIntegers (K := L)
        (algebraMap 𝒪[v.adicCompletion K] 𝒪[w.adicCompletion L] x) =
      algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)
        (v.integerEquivAdicCompletionIntegers (K := K) x) :=
  Subtype.val_injective <| by
    simp

omit [Finite (B ⧸ w.asIdeal)] in
/-- The naturality square of the previous lemma, in the composed form that
{name}`Module.Finite.of_equiv_equiv` and {name}`Algebra.finrank_eq_of_equiv_equiv` take. -/
private theorem integerEquivAdicCompletionIntegers_comp :
    (algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)).comp
        ((v.integerEquivAdicCompletionIntegers (K := K)) : _ →+* _) =
      ((w.integerEquivAdicCompletionIntegers (K := L)) : _ →+* _).comp
        (algebraMap 𝒪[v.adicCompletion K] 𝒪[w.adicCompletion L]) :=
  RingHom.ext fun x ↦ (integerEquivAdicCompletionIntegers_algebraMap K L v w x).symm

/-- *$`\mathcal{O}_w` is a finite $`\mathcal{O}_v`-module.* The identifications
$`\mathcal{O}[K_v] = \mathcal{O}_v` and $`\mathcal{O}[L_w] = \mathcal{O}_w` carry
{name}`TauCeti.integerRingModuleFinite` over to the completed integer rings. -/
theorem adicCompletionIntegers_moduleFinite :
    Module.Finite (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) := by
  have := Ideal.finite_quotient_of_liesOver v.asIdeal w.asIdeal
  exact Module.Finite.of_equiv_equiv (v.integerEquivAdicCompletionIntegers (K := K))
    (w.integerEquivAdicCompletionIntegers (K := L))
    (integerEquivAdicCompletionIntegers_comp K L v w)

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers_moduleFinite

variable {K L} in
/-- *An integral element divides its norm.* Every $`x \in \mathcal{O}_w` divides in $`\mathcal{O}_w`
the image in $`L_w` of its local norm $`N_{L_w/K_v}(x)`. -/
theorem exists_adicCompletionExtension_norm_eq_mul {x : w.adicCompletion L}
    (hx : x ∈ w.adicCompletionIntegers L) :
    ∃ t ∈ w.adicCompletionIntegers L,
      adicCompletionExtension K L v w (Algebra.norm (v.adicCompletion K) x) = x * t := by
  obtain ⟨t, ht⟩ := Algebra.dvd_algebraMap_intNorm_self (v.adicCompletionIntegers K)
    (w.adicCompletionIntegers L) ⟨x, hx⟩
  -- the norm of `x` is the image of its integral norm
  have h := Algebra.algebraMap_intNorm (A := v.adicCompletionIntegers K)
    (K := v.adicCompletion K) (L := w.adicCompletion L) (B := w.adicCompletionIntegers L) ⟨x, hx⟩
  rw [Algebra.algebraMap_ofSubsemiring_apply (w.adicCompletionIntegers L) ⟨x, hx⟩] at h
  refine ⟨t, t.property, ?_⟩
  rw [← algebraMap_adicCompletionExtensionAlgebra, ← h, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K) (w.adicCompletionIntegers L), ht,
    Algebra.algebraMap_ofSubsemiring_apply, MulMemClass.coe_mul]

/-- *$`\mathcal{O}_w` is a lattice of full rank in $`L_w`.* Its rank as an $`\mathcal{O}_v`-module
is the degree $`[L_w : K_v]` of the local extension. -/
@[simp]
theorem finrank_adicCompletionIntegers :
    Module.finrank (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) =
      Module.finrank (v.adicCompletion K) (w.adicCompletion L) := by
  have := Ideal.finite_quotient_of_liesOver v.asIdeal w.asIdeal
  rw [← TauCeti.finrank_integerRing (v.adicCompletion K) (w.adicCompletion L)]
  exact (Algebra.finrank_eq_of_equiv_equiv (v.integerEquivAdicCompletionIntegers (K := K))
    (w.integerEquivAdicCompletionIntegers (K := L))
    (integerEquivAdicCompletionIntegers_comp K L v w)).symm

end IsDedekindDomain.HeightOneSpectrum

end

end
