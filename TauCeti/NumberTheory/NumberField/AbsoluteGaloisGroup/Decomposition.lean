/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Frobenius
public import TauCeti.RingTheory.Ideal.WildInertia
import scripts.DocRoles

set_option doc.verso true

/-!
# Decomposition and inertia groups in the absolute Galois group of a field

Let $`F` be a field, $`F^{alg} = \operatorname{AlgebraicClosure}(F)`,
$`G_F` its absolute Galois group {name}`Field.absoluteGaloisGroup`, and let
$`O = \operatorname{integralClosure}(\mathcal{O} F, F^{alg})` be the integral closure of the ring of
integers of $`F` in $`F^{alg}`. For a number field $`F` this is the ring of all algebraic integers
in $`F^{alg}`, and its maximal ideals are the primes of $`F^{alg}` above the finite places of $`F`.
Each $`\sigma \in G_F` restricts to an $`\mathcal{O} F`-algebra automorphism
{forward}`TauCeti.GaloisRep.toIntegralClosure` F σ of $`O`; this is Mathlib's action of a group on
an integral closure, which makes $`O` a $`G_F`-ring. For an ideal $`Q` of $`O` this file names

* the *decomposition group* $`D_Q = \{\sigma \mid \sigma \cdot Q = Q\}`, Mathlib's
  {name}`MulAction.stabilizer`;
* the *inertia group* $`I_Q = \{\sigma \mid \forall x \in O,\ \sigma(x) - x \in Q\}`, Mathlib's
  {name}`Ideal.inertia`;
* the *wild inertia group* $`P_Q`, {name}`Ideal.wildInertia`: the $`\sigma` such that every
  $`x \in O` has $`s \in 1 + Q` and $`q \in Q` with $`s(\sigma(x) - x) = q x`; for a maximal ideal
  $`Q` these are the $`\sigma` such that for every nonzero $`x \in O` the ratio $`\sigma(x)/x` lies
  in the localization $`O_Q` and is $`\equiv 1` modulo its maximal ideal;
* the predicate {forward}`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime` σ Q, that
  $`\sigma(x) \equiv x^q \bmod Q` for all $`x \in O`, where $`q` is the {name}`Nat.card` of
  $`\mathcal{O} F / (Q \cap \mathcal{O} F)`; it is Mathlib's {name}`IsArithFrobAt` for the action
  of $`\sigma`, that is
  {name}`AlgHom.IsArithFrobAt` for {forward}`TauCeti.GaloisRep.toIntegralClosure` F σ. When the
  residue ring $`\mathcal{O} F / (Q \cap \mathcal{O} F)` is a finite field, $`q` is its order and
  this is the usual arithmetic Frobenius. When that residue ring is infinite, {name}`Nat.card` is
  $`0`, and the congruence $`\sigma(x) \equiv 1 \bmod Q` holds only if $`Q = \top`; so at a proper
  ideal with infinite residue ring no $`\sigma` satisfies the predicate.

All four are reducible, so Mathlib's and Tau Ceti's API for stabilizers, inertia subgroups and
Frobenius elements applies to them directly:
{name}`MulAction.stabilizer_smul_eq_stabilizer_map_conj`, {name}`Ideal.inertia_smul` and
{name}`Ideal.wildInertia_smul` give $`D_{\tau Q} = \tau D_Q \tau^{-1}` and its analogues,
{name}`Ideal.wildInertia_le_inertia` and {name}`Ideal.inertia_le_stabilizer` give
$`P_Q \le I_Q \le D_Q`, $`I_Q` and $`P_Q` are normal in $`D_Q` (Mathlib's instance for
{name}`Ideal.inertia` of $`Q` under $`D_Q` and {name}`Ideal.normal_wildInertia_stabilizer`,
transported along
{name}`AddSubgroup.subgroupOf_inertia` and {name}`Ideal.subgroupOf_wildInertia`),
{name}`IsArithFrobAt.mem_stabilizer_of_isIntegral` puts the Frobenius elements at $`Q` in $`D_Q`,
{name}`IsArithFrobAt.iff_mul_inv_mem_inertia` says that, given one Frobenius element at $`Q`, the
Frobenius elements at $`Q` are exactly its coset of $`I_Q`, and {name}`IsArithFrobAt.conj` moves
them to $`\tau \cdot Q`. Existence of a Frobenius element at $`Q` is not proved here.

At a maximal ideal $`Q` above a finite place of a number field, $`P_Q` is the inverse limit of the
first lower ramification groups of the finite Galois subextensions at the primes below $`Q` (Serre,
_Corps locaux_, IV §2, Proposition 6 and its corollaries, which characterise $`G_1` by
$`\sigma(x)/x \equiv 1` modulo the maximal ideal); it is the largest closed normal pro-$`p` subgroup
of $`I_Q`.

## Main definitions

* {forward}`TauCeti.GaloisRep.toIntegralClosure` F σ: the action of $`\sigma \in G_F` on $`O`.
* {forward}`TauCeti.GaloisRep.instMulSemiringActionIntegralClosure`: the resulting action of $`G_F`
  on $`O`.
* {forward}`TauCeti.GaloisRep.decompositionGroup` F Q, {forward}`TauCeti.GaloisRep.inertiaGroup` F Q
  and {forward}`TauCeti.GaloisRep.wildInertiaGroup` F Q: $`D_Q`, $`I_Q` and $`P_Q` as subgroups of
  $`G_F`.
* {forward}`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime` σ Q: $`\sigma` is an arithmetic Frobenius
  at $`Q`.

## Main results

* {forward}`TauCeti.GaloisRep.toAlgHom_toIntegralClosure`:
  {forward}`TauCeti.GaloisRep.toIntegralClosure` F σ is the action of $`\sigma`.
* {forward}`TauCeti.GaloisRep.inertiaGroup_def`: $`I_Q` is {name}`AddSubgroup.inertia` of $`Q` as an
  additive subgroup ({name}`Submodule.toAddSubgroup`) for $`G_F`.
* {forward}`TauCeti.GaloisRep.isArithFrobAtIntegralPrime_iff`: the Frobenius predicate is
  {name}`AlgHom.IsArithFrobAt` for {forward}`TauCeti.GaloisRep.toIntegralClosure` F σ.

## References

* P. Deligne, _Les constantes des équations fonctionnelles des fonctions L_, 1973, 3.12.
* J.-P. Serre, _Corps locaux_, Chapter IV, §2.
* J. Neukirch, _Algebraic Number Theory_, Chapter I, §9.
-/

public section

noncomputable section

open NumberField Pointwise

namespace TauCeti.GaloisRep

variable (F : Type*) [Field F]

/-- The automorphism of the integral closure $`O` of {lean}`𝓞 F` in $`F^{alg}` induced by
$`\sigma \in G_F`: Mathlib's {name}`AlgEquiv.mapIntegralClosure` of {lean}`σ`, viewed as an
{lean}`𝓞 F`-algebra automorphism of $`F^{alg}`. -/
def toIntegralClosure (σ : Field.absoluteGaloisGroup F) :
    integralClosure (𝓞 F) (AlgebraicClosure F) ≃ₐ[𝓞 F]
      integralClosure (𝓞 F) (AlgebraicClosure F) :=
  ((σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F).restrictScalars (𝓞 F)).mapIntegralClosure

variable {F}

/-- {lean}`toIntegralClosure F σ` acts on $`O` as {lean}`σ` acts on $`F^{alg}`. -/
@[simp]
theorem coe_toIntegralClosure_apply (σ : Field.absoluteGaloisGroup F)
    (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    (toIntegralClosure F σ x : AlgebraicClosure F) =
      DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ
        (x : AlgebraicClosure F) := by
  rw [toIntegralClosure, AlgEquiv.coe_mapIntegralClosure]
  exact AlgEquiv.restrictScalars_apply _ _ _

/-- The action of $`G_F` on the integral closure $`O` of {lean}`𝓞 F` in $`F^{alg}`, by
$`\sigma \cdot x = \operatorname{toIntegralClosure}(F, \sigma, x)`: Mathlib's action of a group on
an integral closure, for the action of $`G_F` on $`F^{alg}` by evaluation. -/
instance instMulSemiringActionIntegralClosure :
    MulSemiringAction (Field.absoluteGaloisGroup F)
      (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
  instMulSemiringActionSubtypeMemSubalgebraIntegralClosure
    (G := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

/-- The action of $`G_F` on $`O` is through {name}`toIntegralClosure`. -/
theorem integralClosure_smul_def (σ : Field.absoluteGaloisGroup F)
    (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    σ • x = toIntegralClosure F σ x :=
  Subtype.ext <| (integralClosure.coe_smul (G := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    σ x).trans (coe_toIntegralClosure_apply σ x).symm

/-- $`G_F` acts on $`O` by {lean}`𝓞 F`-algebra automorphisms. -/
instance instSMulCommClassIntegralClosure :
    SMulCommClass (Field.absoluteGaloisGroup F) (𝓞 F)
      (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
  inferInstanceAs (SMulCommClass (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F)
    (integralClosure (𝓞 F) (AlgebraicClosure F)))

/-- The action of $`G_F` on $`O` is the restriction of its action on $`F^{alg}`. -/
@[simp]
theorem coe_smul_integralClosure (σ : Field.absoluteGaloisGroup F)
    (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    ((σ • x : integralClosure (𝓞 F) (AlgebraicClosure F)) : AlgebraicClosure F) =
      DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ
        (x : AlgebraicClosure F) := by
  rw [integralClosure_smul_def, coe_toIntegralClosure_apply]

/-- An element of $`O` is fixed by $`\sigma \in G_F` exactly when its image in $`F^{alg}` is. -/
theorem smul_integralClosure_eq_iff (σ : Field.absoluteGaloisGroup F)
    (x : integralClosure (𝓞 F) (AlgebraicClosure F)) :
    σ • x = x ↔ DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ
      (x : AlgebraicClosure F) = x := by
  rw [← coe_smul_integralClosure, Subtype.ext_iff]

/-- {lean}`toIntegralClosure F σ` is the {lean}`𝓞 F`-algebra automorphism by which {lean}`σ` acts on
$`O`. -/
theorem toIntegralClosure_eq_toAlgEquiv (σ : Field.absoluteGaloisGroup F) :
    toIntegralClosure F σ = MulSemiringAction.toAlgEquiv (𝓞 F)
      (integralClosure (𝓞 F) (AlgebraicClosure F)) σ :=
  AlgEquiv.ext fun x ↦ by rw [MulSemiringAction.toAlgEquiv_apply, integralClosure_smul_def]

/-- The {lean}`𝓞 F`-algebra map underlying {lean}`toIntegralClosure F σ` is the action of {lean}`σ`
on $`O`. -/
theorem toAlgHom_toIntegralClosure (σ : Field.absoluteGaloisGroup F) :
    (toIntegralClosure F σ).toAlgHom =
      MulSemiringAction.toAlgHom (𝓞 F) (integralClosure (𝓞 F) (AlgebraicClosure F)) σ :=
  AlgHom.ext fun x ↦ by
    rw [AlgEquiv.toAlgHom_apply, MulSemiringAction.toAlgHom_apply, integralClosure_smul_def]

/-! ### Decomposition, inertia and wild inertia groups -/

variable (F) (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)))

/-- The *decomposition group* $`D_Q` of an ideal {lean}`Q` of the integral closure $`O` of
{lean}`𝓞 F` in $`F^{alg}`: the $`\sigma \in G_F` with $`\sigma \cdot Q = Q`, Mathlib's
{name}`MulAction.stabilizer`. -/
abbrev decompositionGroup : Subgroup (Field.absoluteGaloisGroup F) :=
  MulAction.stabilizer (Field.absoluteGaloisGroup F) Q

/-- The *inertia group* $`I_Q` of an ideal {lean}`Q` of $`O`: the $`\sigma \in G_F` with
$`\sigma x - x \in Q` for every $`x \in O`, Mathlib's {name}`Ideal.inertia`. -/
abbrev inertiaGroup : Subgroup (Field.absoluteGaloisGroup F) :=
  Q.inertia (Field.absoluteGaloisGroup F)

/-- $`I_Q` is Mathlib's inertia subgroup of {lean}`Q` viewed as an additive subgroup; the carriers
agree definitionally. -/
theorem inertiaGroup_def :
    inertiaGroup F Q = Q.toAddSubgroup.inertia (Field.absoluteGaloisGroup F) :=
  rfl

/-- The *wild inertia group* $`P_Q` of an ideal {lean}`Q` of $`O`, {name}`Ideal.wildInertia`: the
$`\sigma \in G_F` such that every $`x \in O` has $`s \in 1 + Q` and $`q \in Q` with
$`s(\sigma(x) - x) = q x`. For a maximal ideal {lean}`Q`, these are the $`\sigma` such that for
every nonzero $`x \in O` the ratio $`\sigma(x)/x` lies in $`O_Q` and is $`\equiv 1` modulo its
maximal ideal; above a finite place of a number field this is the largest closed normal pro-$`p`
subgroup of $`I_Q`. -/
abbrev wildInertiaGroup : Subgroup (Field.absoluteGaloisGroup F) :=
  Q.wildInertia (Field.absoluteGaloisGroup F)

/-! ### Arithmetic Frobenius elements -/

variable {F} in
/-- $`\sigma \in G_F` is an *arithmetic Frobenius* at an ideal {lean}`Q` of $`O` if
$`\sigma(x) \equiv x^q \bmod Q` for all $`x \in O`, where $`q` is
{lean}`Nat.card (𝓞 F ⧸ Q.under (𝓞 F))`:
Mathlib's {name}`IsArithFrobAt` for the action of {lean}`σ` on $`O`, that is
{name}`AlgHom.IsArithFrobAt` for {lean}`toIntegralClosure F σ`
({forward}`TauCeti.GaloisRep.isArithFrobAtIntegralPrime_iff`). When {lean}`𝓞 F ⧸ Q.under (𝓞 F)` is a
finite field, $`q` is its order; when it is infinite, $`q = 0` and the predicate holds only for
$`Q = \top`. -/
abbrev IsArithFrobAtIntegralPrime (σ : Field.absoluteGaloisGroup F)
    (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) : Prop :=
  IsArithFrobAt (𝓞 F) σ Q

variable {F Q}

/-- {lean}`IsArithFrobAtIntegralPrime σ Q` is Mathlib's {name}`AlgHom.IsArithFrobAt` for
{lean}`toIntegralClosure F σ`. -/
theorem isArithFrobAtIntegralPrime_iff {σ : Field.absoluteGaloisGroup F} :
    IsArithFrobAtIntegralPrime σ Q ↔ (toIntegralClosure F σ).toAlgHom.IsArithFrobAt Q := by
  rw [toAlgHom_toIntegralClosure]

end TauCeti.GaloisRep
