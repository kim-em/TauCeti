/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Simple
import TauCeti.Algebra.Lie.Presentation.Serre.Injective
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivation algebra of the split octonions is the split Lie algebra of type $`G_2`

{module}`TauCeti.Algebra.Octonion.Serre` builds the $`R`-Lie algebra homomorphism
{name}`TauCeti.Octonion.g₂ToDerivationLieAlgebra` from {name}`LieAlgebra.g₂`, the Lie algebra
presented by Serre's relations for {name}`CartanMatrix.G₂`, to the derivation algebra
$`\operatorname{Der} \mathbb{O}` of the split octonions, sending the Serre generators to Chevalley
generators of $`\operatorname{Der} \mathbb{O}`, and shows that it is surjective once $`2` and $`3`
are invertible. This file shows that over a field of characteristic zero it is also injective, so it
identifies the split Lie algebra {name}`LieAlgebra.g₂` with $`\operatorname{Der} \mathbb{O}`.

By {module}`TauCeti.Algebra.Octonion.Simple`, the Chevalley generators of
$`\operatorname{Der} \mathbb{O}` form a {name}`LieAlgebra.Basis` with transposed Cartan matrix
{name}`CartanMatrix.G₂`, and $`\operatorname{Der} \mathbb{O}` has nondegenerate Killing form in
characteristic zero. Serre's theorem for a Lie algebra basis,
{name}`LieAlgebra.Basis.serreLiftEquiv`, then identifies the Serre presentation with
$`\operatorname{Der} \mathbb{O}`, and the identification agrees with
{name}`TauCeti.Octonion.g₂ToDerivationLieAlgebra` on the Serre generators.

Through this isomorphism the split {name}`LieAlgebra.g₂` inherits the dimension $`14` of
$`\operatorname{Der} \mathbb{O}` and its nondegenerate Killing form.

## Main definitions

* {forward}`TauCeti.Octonion.g₂EquivDerivationLieAlgebra`: the isomorphism
  of $`K`-Lie algebras from {name}`LieAlgebra.g₂` to $`\operatorname{Der} \mathbb{O}`.

## Main results

* {forward}`TauCeti.Octonion.g₂ToDerivationLieAlgebra_injective`: the homomorphism from the split
  Lie algebra of type $`G_2` to $`\operatorname{Der} \mathbb{O}` is injective in characteristic
  zero.
* {forward}`TauCeti.Octonion.finrank_g₂`: the split Lie algebra of type $`G_2` has dimension $`14`.
* {forward}`TauCeti.Octonion.instIsKillingG₂`: its Killing form is nondegenerate.

## References

* J.P. Serre, _Complex Semisimple Lie Algebras_, chapter VI, appendix, for the presentation.
* R. D. Schafer, _An Introduction to Nonassociative Algebras_, Ch. III, §8, for the derivation
  algebra of a Cayley algebra as the simple Lie algebra of type $`G_2`.
* W. Fulton and J. Harris, _Representation Theory: A First Course_, Lecture 22.
-/

public section

namespace TauCeti

namespace Octonion

open LieAlgebra

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- *The derivation algebra of the split octonions is the split Lie algebra of type $`G_2`*: over a
field of characteristic zero, the Lie algebra presented by Serre's relations for
{name}`CartanMatrix.G₂` is isomorphic to $`\operatorname{Der} \mathbb{O}`, by the isomorphism that
Serre's theorem attaches to the Chevalley generators {name}`TauCeti.Octonion.lieBasis`. As a map it
is {name}`TauCeti.Octonion.g₂ToDerivationLieAlgebra`
({forward}`TauCeti.Octonion.coe_g₂EquivDerivationLieAlgebra`). -/
noncomputable def g₂EquivDerivationLieAlgebra :
    LieAlgebra.g₂ (R := K) ≃ₗ⁅K⁆ derivationLieAlgebra K (Octonion K) :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  lieBasis.serreLiftEquiv (by simp)

/-- The isomorphism of {name}`LieAlgebra.g₂` with $`\operatorname{Der} \mathbb{O}` is the
homomorphism determined by the Chevalley generators. -/
@[simp]
theorem coe_g₂EquivDerivationLieAlgebra :
    ⇑(g₂EquivDerivationLieAlgebra K) = g₂ToDerivationLieAlgebra := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  -- Both homomorphisms send the Serre generators to the Chevalley generators of `Der 𝕆`.
  refine congrArg DFunLike.coe (serre_hom_ext (g₁ := (g₂EquivDerivationLieAlgebra K).toLieHom)
    (fun i => ?_) fun i => ?_) <;> simp [g₂EquivDerivationLieAlgebra]

/-- *The split Lie algebra of type $`G_2` embeds in $`\operatorname{Der} \mathbb{O}`.* Over a field
of characteristic zero, the homomorphism {name}`TauCeti.Octonion.g₂ToDerivationLieAlgebra` from the
Lie algebra presented by Serre's relations for {name}`CartanMatrix.G₂` to the derivations of the
split octonions is injective. -/
theorem g₂ToDerivationLieAlgebra_injective :
    Function.Injective (g₂ToDerivationLieAlgebra (R := K)) := by
  rw [← coe_g₂EquivDerivationLieAlgebra]
  exact (g₂EquivDerivationLieAlgebra K).injective

/-- The inverse of the isomorphism of {name}`LieAlgebra.g₂` with $`\operatorname{Der} \mathbb{O}`
sends each Cartan generator of $`\operatorname{Der} \mathbb{O}` to the corresponding Cartan
generator of the presentation. -/
@[simp]
theorem g₂EquivDerivationLieAlgebra_symm_cartanDerivation (i : Fin 2) :
    (g₂EquivDerivationLieAlgebra K).symm (cartanDerivation i) = serreH K CartanMatrix.G₂ i := by
  rw [LieEquiv.symm_apply_eq, coe_g₂EquivDerivationLieAlgebra, g₂ToDerivationLieAlgebra_serreH]

/-- The inverse of the isomorphism of {name}`LieAlgebra.g₂` with $`\operatorname{Der} \mathbb{O}`
sends each raising generator of $`\operatorname{Der} \mathbb{O}` to the corresponding raising
generator of the presentation. -/
@[simp]
theorem g₂EquivDerivationLieAlgebra_symm_raisingDerivation (i : Fin 2) :
    (g₂EquivDerivationLieAlgebra K).symm (raisingDerivation i) = serreE K CartanMatrix.G₂ i := by
  rw [LieEquiv.symm_apply_eq, coe_g₂EquivDerivationLieAlgebra, g₂ToDerivationLieAlgebra_serreE]

/-- The inverse of the isomorphism of {name}`LieAlgebra.g₂` with $`\operatorname{Der} \mathbb{O}`
sends each lowering generator of $`\operatorname{Der} \mathbb{O}` to the corresponding lowering
generator of the presentation. -/
@[simp]
theorem g₂EquivDerivationLieAlgebra_symm_loweringDerivation (i : Fin 2) :
    (g₂EquivDerivationLieAlgebra K).symm (loweringDerivation i) = serreF K CartanMatrix.G₂ i := by
  rw [LieEquiv.symm_apply_eq, coe_g₂EquivDerivationLieAlgebra, g₂ToDerivationLieAlgebra_serreF]

variable (K) in
/-- *The split Lie algebra of type $`G_2` is finite-dimensional* over a field of characteristic
zero, being isomorphic to $`\operatorname{Der} \mathbb{O}`. -/
instance instFiniteDimensionalG₂ : FiniteDimensional K (LieAlgebra.g₂ (R := K)) :=
  Module.Finite.equiv (g₂EquivDerivationLieAlgebra K).toLinearEquiv.symm

variable (K) in
/-- *The split Lie algebra of type $`G_2` has dimension $`14`* over a field of characteristic
zero, the dimension of $`\operatorname{Der} \mathbb{O}`. -/
theorem finrank_g₂ : Module.finrank K (LieAlgebra.g₂ (R := K)) = 14 :=
  (g₂EquivDerivationLieAlgebra K).toLinearEquiv.finrank_eq.trans (finrank_derivationLieAlgebra K)

variable (K) in
/-- *The Killing form of the split Lie algebra of type $`G_2` is nondegenerate* over a field of
characteristic zero, as it is for $`\operatorname{Der} \mathbb{O}`. -/
instance instIsKillingG₂ : IsKilling K (LieAlgebra.g₂ (R := K)) :=
  isKilling_of_equiv (g₂EquivDerivationLieAlgebra K).symm

end Octonion

end TauCeti
