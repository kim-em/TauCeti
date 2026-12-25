/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.RightExact
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.NatCardComparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Additivity of the local Euler characteristic

This file proves that the three-term local Euler characteristic $`\chi_F` is multiplicative in short
exact sequences: if $`0 \to A \to B \to C \to 0` is exact, then $`\chi_F(B) = \chi_F(A) \chi_F(C)`.
Thus $`\chi_F` respects the relations defining the Grothendieck group of finite smooth discrete
Galois representations, and by dévissage along a composition series the value of $`\chi_F` on any
finite representation is the product of its values on the simple constituents. This is the reduction
that underlies Tate's local Euler characteristic formula
$`\chi_F(A) = [\mathcal{O}_F : \#A \cdot \mathcal{O}_F]^{-1}`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.localEulerCharacteristic_mul_of_exact`: multiplicativity in a
  short exact sequence $`0 \to A \to B \to C \to 0` with $`B` finite and smooth discrete and $`C`
  discrete.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, Theorem 2.8.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.3.1).
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology

attribute [local instance] TopRep.distribMulAction

variable {n : ℕ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The cardinality identity of the nine-term long exact sequence $`H^0 \to H^1 \to H^2` of a short
exact sequence $`0 \to A \to B \to C \to 0`, in terms of the continuous cohomology of {lean}`A`,
{lean}`B` and {lean}`C`. -/
private theorem natCard_continuousCohomology_identity_of_exact (hn : IsUnit (n : F))
    {A B C : GalRep n F} [Finite B.V] [Fact (IsSmoothDiscrete (ZMod n) B)]
    [DiscreteTopology A.V] [DiscreteTopology B.V] [DiscreteTopology C.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) A.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) B.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) C.V]
    (f : A ⟶ B) (g : B ⟶ C) (hf : Function.Injective f.hom)
    (hfg : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom) :
    Nat.card (continuousCohomology 0 B) * Nat.card (continuousCohomology 2 B) *
        (Nat.card (continuousCohomology 1 A) * Nat.card (continuousCohomology 1 C)) =
      Nat.card (continuousCohomology 1 B) *
        (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
          (Nat.card (continuousCohomology 0 C) * Nat.card (continuousCohomology 2 C))) := by
  let S : DiscreteShortExact (Field.absoluteGaloisGroup F) A.V B.V C.V :=
    { incl := f.hom.toAddMonoidHom
      proj := g.hom.toAddMonoidHom
      incl_equivariant := fun σ a ↦ f.hom.isIntertwining σ a
      proj_equivariant := fun σ b ↦ g.hom.isIntertwining σ b
      incl_injective := hf
      proj_surjective := hg
      exact := hfg }
  have hlast := explicitCoeff2_surjective hn g hg S.projDistribMulActionHom
    S.projDistribMulActionHom_apply
  have hex := AddMonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact
    (explicitCoeff0 _ A.V S.inclDistribMulActionHom)
    (explicitCoeff0 _ B.V S.projDistribMulActionHom) S.explicitDelta0
    (explicitCoeff1 _ A.V S.inclDistribMulActionHom continuous_of_discreteTopology)
    (explicitCoeff1 _ B.V S.projDistribMulActionHom continuous_of_discreteTopology)
    S.explicitDelta1
    (explicitCoeff2 _ A.V S.inclDistribMulActionHom continuous_of_discreteTopology)
    (explicitCoeff2 _ B.V S.projDistribMulActionHom continuous_of_discreteTopology)
    S.explicitLongExact_H0A S.explicitLongExact_H0B S.explicitLongExact_H0C
    S.explicitLongExact_H1A S.explicitLongExact_H1B S.explicitLongExact_H1C
    S.explicitLongExact_H2A S.explicitLongExact_H2B hlast
  rw [A.natCard_H0_eq_natCard_continuousCohomology, B.natCard_H0_eq_natCard_continuousCohomology,
    C.natCard_H0_eq_natCard_continuousCohomology, A.natCard_H1_eq_natCard_continuousCohomology,
    B.natCard_H1_eq_natCard_continuousCohomology, C.natCard_H1_eq_natCard_continuousCohomology,
    A.natCard_H2_eq_natCard_continuousCohomology, B.natCard_H2_eq_natCard_continuousCohomology,
    C.natCard_H2_eq_natCard_continuousCohomology] at hex
  ring_nf at hex ⊢
  exact hex.symm

/-- Multiplicativity of the local Euler characteristic follows from the cardinality identity
relating the continuous cohomology of {lean}`A`, {lean}`B` and {lean}`C`. -/
private theorem localEulerCharacteristic_mul_of_natCard_identity (hn : (n : F) ≠ 0)
    {A B C : GalRep n F} [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] [Finite B.V]
    [Fact (IsSmoothDiscrete (ZMod n) B)] [Finite C.V] [Fact (IsSmoothDiscrete (ZMod n) C)]
    (h : Nat.card (continuousCohomology 0 B) * Nat.card (continuousCohomology 2 B) *
        (Nat.card (continuousCohomology 1 A) * Nat.card (continuousCohomology 1 C)) =
      Nat.card (continuousCohomology 1 B) *
        (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
          (Nat.card (continuousCohomology 0 C) * Nat.card (continuousCohomology 2 C)))) :
    localEulerCharacteristic hn B =
      localEulerCharacteristic hn A * localEulerCharacteristic hn C := by
  apply Subtype.ext
  apply Units.ext
  simp only [localEulerCharacteristic_coe, Subgroup.coe_mul, Units.val_mul]
  have hhex : (Nat.card (continuousCohomology 0 B) : ℚ) *
          Nat.card (continuousCohomology 2 B) *
          (Nat.card (continuousCohomology 1 A) * Nat.card (continuousCohomology 1 C)) =
        Nat.card (continuousCohomology 1 B) *
          (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
            (Nat.card (continuousCohomology 0 C) * Nat.card (continuousCohomology 2 C))) := by
    exact_mod_cast h
  have hA₁ : Finite (continuousCohomology 1 A) := finite_H hn A Fact.out (by omega)
  have hB₁ : Finite (continuousCohomology 1 B) := finite_H hn B Fact.out (by omega)
  have hC₁ : Finite (continuousCohomology 1 C) := finite_H hn C Fact.out (by omega)
  have hA₁ne : (Nat.card (continuousCohomology 1 A) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos (continuousCohomology 1 A) inferInstance hA₁).ne'
  have hB₁ne : (Nat.card (continuousCohomology 1 B) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos (continuousCohomology 1 B) inferInstance hB₁).ne'
  have hC₁ne : (Nat.card (continuousCohomology 1 C) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos (continuousCohomology 1 C) inferInstance hC₁).ne'
  field_simp [hA₁ne, hB₁ne, hC₁ne]
  ring_nf at hhex ⊢
  exact hhex

/-- *Additivity of the local Euler characteristic.* If $`0 \to A \to B \to C \to 0` is an exact
sequence of representations with {lean}`B` finite and smooth discrete and {lean}`C` discrete, then
$`\chi_F(B) = \chi_F(A) \chi_F(C)`. Finiteness of {lean}`A` and {lean}`C` and smoothness of
{lean}`A` and {lean}`C` follow from the sequence ({name}`TauCeti.IsSmoothDiscrete.of_injective`,
{name}`TauCeti.IsSmoothDiscrete.of_surjective`). Discreteness of {lean}`C` is assumed: the topology
of {lean}`C` is part of its data, and a continuous surjection from a discrete module need not have
discrete target. -/
theorem localEulerCharacteristic_mul_of_exact (hn : IsUnit (n : F)) {A B C : GalRep n F}
    [Finite B.V] [Fact (IsSmoothDiscrete (ZMod n) B)] [DiscreteTopology C.V]
    (f : A ⟶ B) (g : B ⟶ C) (hf : Function.Injective f.hom)
    (hfg : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom) :
    haveI : Finite A.V := .of_injective _ hf
    haveI : Finite C.V := .of_surjective _ hg
    haveI : Fact (IsSmoothDiscrete (ZMod n) A) := ⟨.of_injective f hf Fact.out⟩
    haveI : Fact (IsSmoothDiscrete (ZMod n) C) :=
      ⟨.of_surjective g hg (IsSmoothDiscrete.stabilizer_isOpen Fact.out)⟩
    localEulerCharacteristic hn.ne_zero B =
      localEulerCharacteristic hn.ne_zero A * localEulerCharacteristic hn.ne_zero C := by
  have : Finite A.V := .of_injective _ hf
  have : Finite C.V := .of_surjective _ hg
  have : Fact (IsSmoothDiscrete (ZMod n) A) := ⟨.of_injective f hf Fact.out⟩
  have : Fact (IsSmoothDiscrete (ZMod n) C) :=
    ⟨.of_surjective g hg (IsSmoothDiscrete.stabilizer_isOpen Fact.out)⟩
  let _ : DiscreteTopology A.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) A).discreteTopology
  let _ : DiscreteTopology B.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) B).discreteTopology
  let _ : ContinuousSMul (Field.absoluteGaloisGroup F) A.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) A).continuousSMul
  let _ : ContinuousSMul (Field.absoluteGaloisGroup F) B.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) B).continuousSMul
  let _ : ContinuousSMul (Field.absoluteGaloisGroup F) C.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) C).continuousSMul
  exact localEulerCharacteristic_mul_of_natCard_identity hn.ne_zero
    (natCard_continuousCohomology_identity_of_exact hn f g hf hfg hg)

end TauCeti.ClassFieldTheory
