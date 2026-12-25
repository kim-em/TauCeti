/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Subgroup
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.RootString

set_option doc.verso true

/-!
# Commutators of the pinned all-root subgroups in simply-laced types

The root subgroups
{name (full := TauCeti.DynkinType.chevalleyRootSubgroup)}`DynkinType.chevalleyRootSubgroup` of a
Kostant-stable lattice satisfy Steinberg's commutator formula in types A, D and E over every
commutative value ring. If $`\gamma = \alpha + \beta` is a root, the commutator is
$`x_{\gamma}(N_{\alpha,\beta}uv)`, with the integer and sign supplied by
{name (full := TauCeti.DynkinType.structureConstant)}`DynkinType.structureConstant`. The
type-independent commuting case is
{name (scope := "TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.Basic")}`TauCeti.DynkinType.commute_chevalleyRootSubgroup`.

The root-string conditions are consequences of the pinned datum, not additional Lie-bracket
hypotheses on the representation. In a simply-laced type, a root sum has Cartan pairing $`-1`, so
neither $`2\alpha + \beta` nor $`\alpha + 2\beta` is a root or zero. The corresponding brackets
vanish, and the native relation
{name (full := TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_lie_eq)}`DynkinType.commutatorElement_chevalleyRootSubgroup_of_lie_eq`,
based on the integral exponential identity
{name (full := TauCeti.baseChangeExp_mul_baseChangeExp_of_commutator_eq)}`baseChangeExp_mul_baseChangeExp_of_commutator_eq`,
gives the formula without inverting factorials in the value ring. No faithfulness or weight basis is
required of the representation beyond the hypotheses of the existing root-subgroup construction.

The commutator convention is $`[x, y] = x y x^{-1} y^{-1}`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 15.
* R. W. Carter, _Simple Groups of Lie Type_, Theorem 5.2.2.
* J. C. Jantzen, _Representations of Algebraic Groups_, II.1.
-/

public section

namespace TauCeti.DynkinType

open TensorProduct TauCeti.UniversalEnvelopingAlgebra
open scoped commutatorElement

noncomputable section

variable {t : DynkinType} {ht : t.Valid}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm (t.lieBasis ht).rootGenerator (t.lieBasis ht).h,
  ∀ v ∈ M, ρ u v ∈ M)
variable (hnil : ∀ i, IsNilpotent
  (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator i))))

-- Match tensor products to the `ℤ`-algebra instance stored by `CommAlgCat` objects.
attribute [local instance high] Algebra.toModule

/-- *The simply-laced Chevalley commutator formula.* At every root sum $`\gamma = \alpha + \beta`,
$`[x_{\alpha}(u), x_{\beta}(v)] = x_{\gamma}(N_{\alpha,\beta}uv)`. The structure constant and both
vanishing higher brackets are determined by the pinned Chevalley system. The value ring may have
arbitrary characteristic. -/
theorem commutatorElement_chevalleyRootSubgroup_of_isSimplyLaced (hs : t.IsSimplyLaced)
    {α β γ : Fin t.numRoots}
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (A : CommAlgCat ℤ) (u v : A) :
    ⁅chevalleyRootSubgroup ρ M hM hnil α A (Multiplicative.ofAdd u),
        chevalleyRootSubgroup ρ M hM hnil β A (Multiplicative.ofAdd v)⁆ =
      chevalleyRootSubgroup ρ M hM hnil γ A
        (Multiplicative.ofAdd ((t.structureConstant ht α β : A) * (u * v))) := by
  have hcomm := t.pairing_simplyConnectedRootDatum_comm ht hs
  have hαγ := lie_chevalleySystem_eq_zero_of_add_eq hγ
    (RootPairing.root_add_notMem_of_root_eq_add hcomm hγ)
  have hγ' := hγ.trans (add_comm _ _)
  have hβγ := lie_chevalleySystem_eq_zero_of_add_eq hγ'
    (RootPairing.root_add_notMem_of_root_eq_add hcomm hγ')
  exact commutatorElement_chevalleyRootSubgroup_of_lie_eq ρ M hM hnil
    (lie_chevalleySystem_eq_structureConstant_zsmul hγ) hαγ hβγ A u v

end

end TauCeti.DynkinType
