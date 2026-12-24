/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Multiplication.Basic
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication von Neumann algebras of standard Borel probability spaces

Every atomless standard Borel probability space $`(\Omega, \mu)` has multiplication von Neumann
algebra unitarily conjugate to
{lean}`VonNeumannAlgebra.multiplicationAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval)`
({forward (full := VonNeumannAlgebra.exists_linearIsometryEquiv_mapLinearIsometryEquiv_multiplicationAlgebra_unitInterval)}`exists_linearIsometryEquiv_mapLinearIsometryEquiv_multiplicationAlgebra_unitInterval`),
using the mod-null measure-preserving equivalence provided by
{name}`MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval`.

## References

* M. Takesaki, _Theory of Operator Algebras I_, Springer, 2002, Chapter III, §1.
* R. V. Kadison and J. R. Ringrose, _Fundamentals of the Theory of Operator Algebras I_,
  Academic Press, 1983, Example 5.1.6.
-/

public section

open MeasureTheory
open scoped unitInterval

namespace VonNeumannAlgebra

/-- For any atomless standard Borel probability space $`(\Omega, \mu)`, there exists a unitary
equivalence $`U` of type {lean}`Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure unitInterval)` conjugating
{lean}`multiplicationAlgebra μ` onto {lean}`multiplicationAlgebra (volume : Measure unitInterval)`.
-/
theorem exists_linearIsometryEquiv_mapLinearIsometryEquiv_multiplicationAlgebra_unitInterval
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure I),
      mapLinearIsometryEquiv U (multiplicationAlgebra μ) =
        multiplicationAlgebra (volume : Measure I) := by
  obtain ⟨f, g, hf, hg, hgf, _⟩ := Measure.exists_mpModNull_equiv_unitInterval μ
  exact ⟨Lp.compMeasurePreservingₗᵢEquiv ℂ (E := ℂ) (p := 2) hg hf hgf,
    mapLinearIsometryEquiv_compMeasurePreservingₗᵢEquiv_multiplicationAlgebra hg hf hgf⟩

end VonNeumannAlgebra
