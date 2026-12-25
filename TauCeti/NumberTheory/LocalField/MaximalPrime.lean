/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.NumberTheory.LocalField.NatCastValuation
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal ideal of a local field as a height-one prime

Let $`L` be a nonarchimedean local field. Its valuation ring $`\mathcal{O}[L]`, packaged as the
valuation subring of $`L`, is a discrete valuation ring, so its maximal ideal is a height-one prime
{forward_lean}`TauCeti.maximalPrime L` of a Dedekind domain with fraction field $`L`. Statements
about the fraction field of a Dedekind domain at a height-one prime $`u`, phrased with the adic
valuation of $`u`, therefore apply to $`L` at {forward}`TauCeti.maximalPrime` of $`L`. This file
records the facts needed to read them back in terms of the valuation of $`L`: the adic valuation of
{forward_lean (ns := TauCeti)}`maximalPrime L` is equivalent to the valuation of $`L` and has
valuation ring $`\mathcal{O}[L]` again, the valuation ring of $`K` maps into it for an extension
$`L/K`, and an integer that is nonzero in the residue field of $`K` lies outside
{forward}`TauCeti.maximalPrime` of $`L`.

## Main definitions

* {forward}`TauCeti.maximalPrime` of $`L`: the maximal ideal of $`\mathcal{O}[L]`, as a height-one
  prime.
* {forward}`TauCeti.algebraValuationSubringMaximalPrime`: the map from $`\mathcal{O}[K]` to the
  valuation ring of the adic valuation of {forward_lean (ns := TauCeti)}`maximalPrime L`, a local
  homomorphism ({forward}`TauCeti.isLocalHom_algebraMap_valuationSubringMaximalPrime`) compatible
  with $`K \to L` ({forward}`TauCeti.coe_algebraMap_valuationSubringMaximalPrime`).

## Main results

* {forward}`TauCeti.valuationSubring_valuation_maximalPrime`: the valuation ring of the adic
  valuation of {forward_lean (ns := TauCeti)}`maximalPrime L` is $`\mathcal{O}[L]`.
* {forward}`TauCeti.isEquiv_valuation_maximalPrime`: that adic valuation is equivalent to the
  valuation of $`L`.
* {forward}`TauCeti.natCast_notMem_maximalPrime`: an integer nonzero in the residue field of $`K`
  lies outside {forward}`TauCeti.maximalPrime` of $`L`.
-/

public section

open ValuativeRel

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- $`\mathcal{O}[L]`, packaged as a valuation subring, is a discrete valuation ring. -/
instance isDiscreteValuationRing_valuationSubring :
    IsDiscreteValuationRing (valuation L).valuationSubring :=
  inferInstanceAs (IsDiscreteValuationRing 𝒪[L])

variable (L) in
/-- The maximal ideal of $`\mathcal{O}[L]`, as a height-one prime. -/
noncomputable abbrev maximalPrime :
    IsDedekindDomain.HeightOneSpectrum (valuation L).valuationSubring :=
  IsDiscreteValuationRing.maximalIdeal _

variable (L) in
/-- The valuation ring of the adic valuation of the maximal ideal of $`\mathcal{O}[L]` is
$`\mathcal{O}[L]`. -/
theorem valuationSubring_valuation_maximalPrime :
    ((maximalPrime L).valuation L).valuationSubring = (valuation L).valuationSubring :=
  Place.valuationSubring_valuation_maximalIdeal _

variable (L) in
/-- The adic valuation of the maximal ideal of $`\mathcal{O}[L]` is equivalent to the valuation of
{lean}`L`. -/
theorem isEquiv_valuation_maximalPrime :
    ((maximalPrime L).valuation L).IsEquiv (valuation L) :=
  (Valuation.isEquiv_iff_valuationSubring _ _).2 (valuationSubring_valuation_maximalPrime L)

variable [Algebra K L] [ValuativeExtension K L]

variable (K L) in
/-- $`\mathcal{O}[K]` maps into the valuation ring of the adic valuation of the maximal ideal of
$`\mathcal{O}[L]`, which is $`\mathcal{O}[L]`. -/
noncomputable instance algebraValuationSubringMaximalPrime :
    Algebra 𝒪[K] ((maximalPrime L).valuation L).valuationSubring :=
  (((algebraMap K L).comp (algebraMap 𝒪[K] K)).codRestrict _ fun r ↦
    (by
      rw [valuationSubring_valuation_maximalPrime,
        ← Valuation.HasExtension.val_algebraMap (vA := valuation L)]
      exact (algebraMap 𝒪[K] 𝒪[L] r).property :
        algebraMap K L r ∈ ((maximalPrime L).valuation L).valuationSubring)).toAlgebra

/-- The map from $`\mathcal{O}[K]` to the valuation ring of the adic valuation of the maximal ideal
of $`\mathcal{O}[L]` is the map $`K \to L` on elements. -/
@[simp]
theorem coe_algebraMap_valuationSubringMaximalPrime (r : 𝒪[K]) :
    ((algebraMap 𝒪[K] ((maximalPrime L).valuation L).valuationSubring r :
      ((maximalPrime L).valuation L).valuationSubring) : L) = algebraMap K L r :=
  (rfl)

instance isScalarTower_valuationSubringMaximalPrime :
    IsScalarTower 𝒪[K] ((maximalPrime L).valuation L).valuationSubring L :=
  .of_algebraMap_eq fun r ↦ (coe_algebraMap_valuationSubringMaximalPrime r).symm

/-- The map from $`\mathcal{O}[K]` to the valuation ring of the adic valuation of the maximal ideal
of $`\mathcal{O}[L]` is local. -/
instance isLocalHom_algebraMap_valuationSubringMaximalPrime :
    IsLocalHom (algebraMap 𝒪[K] ((maximalPrime L).valuation L).valuationSubring) :=
  ⟨fun r hr ↦ by
    by_contra hr'
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hr'
    rw [(Valuation.valuationSubring.integers _).isUnit_iff_valuation_eq_one] at hr
    have h₁ : valuation L (algebraMap K L r) < 1 :=
      (Valuation.HasExtension.val_map_lt_one_iff (vR := valuation K) (vA := valuation L) _).mpr hr'
    exact ((isEquiv_valuation_maximalPrime L).lt_one_iff_lt_one.mpr h₁).ne hr⟩

/-- An integer nonzero in the residue field of {lean}`K` is a unit of $`\mathcal{O}[L]`, so it lies
outside the maximal ideal of $`\mathcal{O}[L]`
({name}`TauCeti.valuation_natCast_eq_one_of_residueField_natCast_ne_zero`, read in
$`\mathcal{O}[L]`). -/
theorem natCast_notMem_maximalPrime {n : ℕ} (hn : (n : 𝓀[K]) ≠ 0) :
    (n : (valuation L).valuationSubring) ∉ (maximalPrime L).asIdeal := fun h ↦
  ((Valuation.mem_maximalIdeal_iff (v := valuation L)).mp h).ne
    (by simpa using valuation_natCast_eq_one_of_residueField_natCast_ne_zero (L := L) hn)

end TauCeti
