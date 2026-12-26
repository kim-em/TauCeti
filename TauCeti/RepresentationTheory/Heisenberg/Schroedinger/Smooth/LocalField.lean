/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.CharacterReflexive
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Smooth.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Module.ModuleTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth vectors of the Schrödinger model over a nonarchimedean local field

Let $`B` be a nondegenerate bilinear form on a finite-dimensional vector space $`V` over a
nonarchimedean local field $`K` with $`2` invertible, $`\psi` a nontrivial locally constant unitary
character of $`K`, and $`\mu` a translation-invariant s-finite Borel measure on $`V`, such as a Haar
measure. In the Schrödinger representation of the Heisenberg group of the polarization $`V \times V`
on $`L^p(V, \mu; E)`, an element has open stabilizer exactly when it is the class of a locally
constant function with compact support
({forward}`LinearMap.BilinForm.Nondegenerate.mem_smoothVectors_schroedingerLp_iff`). For $`p = 2`
the smooth vectors of the Hilbert Schrödinger model $`L^2(V)` are thus the Schwartz–Bruhat space
$`S(V)`.

This instantiates the abstract statement {name}`LinearMap.mem_smoothVectors_schroedingerLp_iff`:
lattices of $`V` and their dual lattices give $`B` enough character-reflexive subgroups
({name}`LinearMap.BilinForm.Nondegenerate.hasCharacterReflexiveSubgroups`), and $`V` is second
countable.

## References

* S. Kudla, _Notes on the local theta correspondence_ (1996), I.2.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

open ValuativeRel

variable {K V k E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [TopologicalSpace V] [ContinuousAdd V] [IsModuleTopology K V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [SFinite μ] [μ.IsAddRightInvariant]
  [NormedField k] [NormedAddCommGroup E] [NormedSpace k E] {B : LinearMap.BilinForm K V}
  {ψ : AddChar K k} {p : ℝ≥0∞}
  [SeparatelyContinuousMul
    (⅟(2 : K) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension]

/-- *The smooth vectors of the $`L^p` Schrödinger model over a nonarchimedean local field are the
Schwartz–Bruhat functions.* Let {lean}`B` be a nondegenerate bilinear form on a finite-dimensional
vector space {lean}`V` over a nonarchimedean local field with $`2` invertible, {lean}`ψ` a
nontrivial locally constant unitary character and {lean}`μ` a translation-invariant s-finite Borel
measure on {lean}`V`. An element of $`L^p(V, \mu; E)` has open stabilizer in the Heisenberg group of
$`V \times V` exactly when it is the class of a locally constant function with compact support. -/
theorem BilinForm.Nondegenerate.mem_smoothVectors_schroedingerLp_iff (hB : B.Nondegenerate)
    (hψ : ∀ c, ‖ψ c‖ = 1) (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (hψc : IsLocallyConstant ψ) (h1 : ψ ≠ 1) {f : Lp E p μ} :
    f ∈ (B.schroedingerLp ψ E μ p hψ hm).smoothVectors ↔
      ∃ φ : V → E, IsLocallyConstant φ ∧ HasCompactSupport φ ∧ f =ᵐ[μ] φ := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  have : SecondCountableTopology V :=
    TauCeti.ModuleTopology.secondCountableTopology (Module.finBasis K V)
  exact LinearMap.mem_smoothVectors_schroedingerLp_iff hψ hm hψc
    (IsModuleTopology.continuous_bilinear_of_finite_left B)
    (hB.hasCharacterReflexiveSubgroups ((hψc.isOpen_fiber 1).mem_nhds ψ.map_zero_eq_one) h1)

end LinearMap
