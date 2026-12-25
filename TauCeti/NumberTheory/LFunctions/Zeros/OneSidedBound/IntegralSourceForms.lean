/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Lattice
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.Analysis.Normed.Ring.IntegralScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral source forms of an admissible datum

Let $`j : \mathbb{C} \to F` be an embedding into an ultrametric normed field over $`\mathbb{Q}_p`,
for instance $`\mathbb{C} \to \mathbb{C}_p`, and let $`\mathcal{O} \subseteq \mathbb{C}` be the
valuation ring $`\{z \mid \|j(z)\| \le 1\}`. The integral source forms are the source forms whose
value at every finite adelic point $`g` has Weyl gauge at most $`1` at $`g`. The source level
consists of integral points, so it is integral at every prime. The integral source forms are
therefore the source forms whose values at representatives of the classes that are integral at the
primes induced by $`j` and the conjugates of the embeddings of the CM type have coordinates in
$`\mathcal{O}`. They are a full lattice in the source forms, so they are a free
$`\mathcal{O}`-module whose rank is the dimension of the source forms. As the source level is free,
every family of coordinate vectors over $`\mathcal{O}` occurs.

## Main definitions

* {forward}`TauCeti.OneSidedBound.AdmissibleData.integralSourceForms`: the $`\mathcal{O}`-module of
  the integral source forms.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.sourceFormOfIntegralValues`: the source form with
  given $`\mathcal{O}`-valued coordinates at representatives of the classes.

## Main results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.mem_integralSourceForms_iff_forall_rep`:
  integrality of a source form is tested on the coordinates of its values at integral
  representatives.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.isFullLattice_integralSourceForms`: the integral
  source forms are a full lattice in the source forms.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.finrank_integralSourceForms`: their rank is the
  dimension of the source forms.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.range_sourceFormOfIntegralValues`: the forms
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.sourceFormOfIntegralValues)}`sourceFormOfIntegralValues`
  at integral representatives are exactly the integral source forms.

## Provenance

This follows [New.Data.integralSourceForms][MarkedPrimes-74] of
[grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean][MarkedPrimes], and the source's construction
of a source form from its values and [New.Columns.range\_sourceFormOfValues][HeckeEdges-729] of
[grh/src/New/UpperBound/Divisibility/HeckeEdges.lean][HeckeEdges], in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1].

[MarkedPrimes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean
[HeckeEdges]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/HeckeEdges.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[MarkedPrimes-74]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L74
[HeckeEdges-729]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/HeckeEdges.lean#L729
-/

public section

open NumberField TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
  {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j
local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "Φ" => P.hostCMType (22 * D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

/-- The *integral source forms*: the $`\mathcal{O}`-module of the source forms of gauge at most $`1`
at the base point $`1`. -/
noncomputable abbrev integralSourceForms : Submodule 𝒪 D.sourceForms :=
  (Φ).integralFormsOfLevel D.sourceWeightDiagram 0 p j D.sourceLevel

/-- A source form is integral exactly when its values at representatives $`c(q)` of the classes have
coordinates in $`\mathcal{O}`, if the representatives are integral at the primes induced by
{lean}`j` and the conjugates of the embeddings of the CM type. -/
theorem mem_integralSourceForms_iff_forall_rep
    {c : DoubleCoset.Quotient ((X₀).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel →
        finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcp : ∀ q, c q ∈ finiteAdelicUnitaryGroup.integralOn E (Fin n₀) (Set.range fun τ ↦
      (j.comp (ComplexEmbedding.conjugate ((Φ).embedding τ))).padicPrime p))
    {φ : D.sourceForms} :
    φ ∈ D.integralSourceForms p j ↔ ∀ q A, (φ.val.val (c q)).coords A ∈ 𝒪 :=
  (Φ).mem_integralFormsOfLevel_iff_forall_rep D.sourceWeightDiagram 0 p j
    (D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _)) hc hcp

/-- *The integral source forms are a full lattice* in the source forms. In particular, if {name}`b`
is an $`\mathcal{O}`-basis of them, then {name}`Module.Basis.extendOfIsFullLattice` of $`b` over ℂ
is the same family as a complex basis of the source forms. -/
instance isFullLattice_integralSourceForms :
    Submodule.IsFullLattice (V := D.sourceForms) ℂ (D.integralSourceForms p j) :=
  (Φ).isFullLattice_integralFormsOfLevel D.sourceWeightDiagram 0 p j
    D.isUnitaryLevel_sourceLevel.isOpen

/-- The integral source forms are a finitely generated $`\mathcal{O}`-module. -/
instance finite_integralSourceForms : Module.Finite 𝒪 (D.integralSourceForms p j) :=
  Submodule.IsLattice.finite (V := D.sourceForms) ℂ _

/-- The integral source forms are a free $`\mathcal{O}`-module. -/
instance free_integralSourceForms : Module.Free 𝒪 (D.integralSourceForms p j) :=
  Submodule.IsLattice.free_of_valuationRing (V := D.sourceForms) ℂ _

/-- The rank of the integral source forms over $`\mathcal{O}` is the dimension of the source forms.
-/
theorem finrank_integralSourceForms :
    Module.finrank 𝒪 (D.integralSourceForms p j) = Module.finrank ℂ D.sourceForms :=
  Submodule.IsFullLattice.finrank_eq (V := D.sourceForms) ℂ _

/-- The source form whose values at the representatives $`c(q)` of the classes have the given
coordinates in $`\mathcal{O}`, as an $`\mathcal{O}`-linear map of these families. -/
noncomputable abbrev sourceFormOfIntegralValues
    {c : DoubleCoset.Quotient ((X₀).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel →
        finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q) :
    (DoubleCoset.Quotient ((X₀).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel →
        (∀ τ, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) → 𝒪) →ₗ[𝒪] D.sourceForms :=
  (Φ).formOfIntegralValues D.sourceWeightDiagram 0 j D.isUnitaryLevel_sourceLevel.isOpen hc
    fun q ↦ D.mackeySubgroup_sourceLevel_eq_bot (c q)

/-- The source forms with prescribed values in $`\mathcal{O}` at representatives of the classes that
are integral at the primes induced by {lean}`j` and the conjugates of the embeddings of the CM type
are exactly the integral source forms. -/
theorem range_sourceFormOfIntegralValues
    {c : DoubleCoset.Quotient ((X₀).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel →
        finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcp : ∀ q, c q ∈ finiteAdelicUnitaryGroup.integralOn E (Fin n₀) (Set.range fun τ ↦
      (j.comp (ComplexEmbedding.conjugate ((Φ).embedding τ))).padicPrime p)) :
    (D.sourceFormOfIntegralValues j hc).range = D.integralSourceForms p j :=
  (Φ).range_formOfIntegralValues D.sourceWeightDiagram 0 p j _ hc _
    (D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _)) hcp

end TauCeti.OneSidedBound.AdmissibleData
