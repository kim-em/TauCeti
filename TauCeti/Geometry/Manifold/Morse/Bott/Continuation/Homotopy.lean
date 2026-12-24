/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import TauCeti.Geometry.Manifold.Morse.Bott.Continuation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopies of continuation maps of Bott complexes

Let $`B` and $`B'` record the Bott complexes of Morse–Bott functions $`f` and $`f'`, and let $`Q_0`
and $`Q_1` be continuation pushforwards from $`B` to $`B'`
({name}`TauCeti.BottChainData.Continuation`), coming from two homotopies from $`f` to $`f'`. A
homotopy between these homotopies, a family parametrized by $`\lambda \in [0, 1]`, gives spaces
$`\mathcal{K}(C, D')` of pairs of a parameter $`\lambda` and a continuation trajectory of the
$`\lambda`-th homotopy from a component $`C` of $`f` to a component $`D'` of $`f'`. They have
dimension $`n_{CD'} + 1` ({forward}`TauCeti.bottContinuationHomotopyDim`), and their endpoint
pushforwards $`K_{CD'}` shift the chain degree by $`\lambda_C - \lambda'_{D'} + 1`. This file proves
that the signed pushforwards are a chain homotopy between the two continuation maps.

*The face relation.* The compactified space $`\mathcal{K}(C, D')` has, besides the input-boundary
face, the faces where a trajectory of $`f` breaks off at the start or one of $`f'` at the end, and
the two ends $`\lambda = 0` and $`\lambda = 1`, which are the continuation trajectory spaces of
$`Q_0` and $`Q_1`. The *face relation of a homotopy of continuations*
({forward}`TauCeti.BottChainData.Continuation.Homotopy`) is

$`\partial' K_{CD'} = (-1)^{\lambda_C + 1 - \lambda'_{D'}} K_{CD'} \partial + \sum_E (-1)^{\sigma_{CED'}} K_{ED'} P_{CE}`
$`+ \sum_{E'} (-1)^{\tau_{CE'D'}} P'_{E'D'} K_{CE'} + (-1)^{\lambda_C} (Q_{0,CD'} - Q_{1,CD'})`,

with the exponents $`\sigma` ({forward}`TauCeti.bottContinuationHomotopySourceFaceExponent`) and
$`\tau` ({forward}`TauCeti.bottContinuationHomotopyTargetFaceExponent`). These signs are not chosen
ad hoc. The homotopy of homotopies $`f^\lambda_s` gives a homotopy, in $`\lambda`, between the two
cobordism functions $`F^\lambda(x, s) = f^\lambda_s(x) + h(s)` on $`M \times [0, 1]` whose Bott data
are the cylinders {name}`TauCeti.BottChainData.Continuation.cylinder` of $`Q_0` and of $`Q_1`. It is
constant on $`M \times \{0\}` and on $`M \times \{1\}`, so its continuation pushforwards are the
identity continuation there, and its continuation trajectories from $`C \times \{0\}` to
$`D' \times \{1\}` are the parametrized trajectories $`\mathcal{K}(C, D')`. The face relation above
is the face relation of these continuation pushforwards between the two cylinders at
$`(C \times \{0\}, D' \times \{1\})`
({forward}`TauCeti.BottChainData.Continuation.Homotopy.toContinuation`): the end $`\lambda = 0` is
the broken face at the start through $`D' \times \{1\}`, the end $`\lambda = 1` the broken face at
the end through $`C \times \{0\}`.

*The chain homotopy.* The signed correspondence is $`\Theta_{CD'} = (-1)^{\theta_{CD'}} K_{CD'}`
with $`\theta_{CD'} = 1 + (\lambda'_{D'} + 1)(n_{CD'} + 1)`
({forward}`TauCeti.bottContinuationHomotopyExponent`), and its total is
{forward}`TauCeti.BottChainData.Continuation.Homotopy.map`. It satisfies
$`D' \Theta + \Theta D = \Psi_0 - \Psi_1` for the continuation maps $`\Psi_0` and $`\Psi_1` of
$`Q_0` and $`Q_1`
({forward}`TauCeti.BottChainData.Continuation.Homotopy.differential_map_add_map_differential`); its
signs reduce to three parity identities. If the pushforwards $`K_{CD'}` shift the chain degree by
$`\lambda_C - \lambda'_{D'} + 1`, the map $`\Theta` raises the total degree by one, and it is a
chain homotopy between the continuation chain maps of $`Q_0` and $`Q_1`
({forward}`TauCeti.BottChainData.Continuation.Homotopy.chainHomotopy`). So homotopic continuations
induce the same map on the homology of the Bott complexes
({forward}`TauCeti.BottChainData.Continuation.Homotopy.homologyMap_chainMap_eq`).

Homotopies of continuations can be reversed and concatenated
({forward}`TauCeti.BottChainData.Continuation.Homotopy.symm`,
{forward}`TauCeti.BottChainData.Continuation.Homotopy.trans`), and every continuation is homotopic
to itself ({forward}`TauCeti.BottChainData.Continuation.Homotopy.refl`), by the constant family,
whose parametrized trajectory spaces are degenerate and have vanishing pushforwards.

## Main definitions

* {forward}`TauCeti.bottContinuationHomotopyDim`,
  {forward}`TauCeti.bottContinuationHomotopyExponent`: the dimension $`n_{CD'} + 1` of the
  parametrized continuation trajectories and the exponent $`\theta_{CD'}` of the sign of the
  homotopy correspondence.
* {forward}`TauCeti.bottContinuationHomotopySourceFaceExponent`,
  {forward}`TauCeti.bottContinuationHomotopyTargetFaceExponent`: the exponents of the broken faces
  at the start and at the end.
* {forward}`TauCeti.BottChainData.Continuation.Homotopy`: pushforwards along the parametrized
  continuation trajectories between two continuations, satisfying the face relation.
* {forward}`TauCeti.BottChainData.Continuation.Homotopy.correspondence`,
  {forward}`TauCeti.BottChainData.Continuation.Homotopy.map`: the signed homotopy correspondences
  and their total.
* {forward}`TauCeti.BottChainData.Continuation.Homotopy.toContinuation`: the continuation
  pushforwards between the two cylinders.
* {forward}`TauCeti.BottChainData.Continuation.Homotopy.chainHomotopy`: the chain homotopy between
  the continuation chain maps.

## Main results

* {forward}`TauCeti.negOnePow_bottContinuationHomotopySourceFaceExponent`,
  {forward}`TauCeti.negOnePow_bottContinuationHomotopyTargetFaceExponent`,
  {forward}`TauCeti.negOnePow_bottContinuationHomotopyExponent`: the parity identities.
* {forward}`TauCeti.negOnePow_bottContinuationSourceFaceExponent_bottCylinderRank_inl_inr_inr`,
  {forward}`TauCeti.negOnePow_bottContinuationTargetFaceExponent_bottCylinderRank_inl_inl_inr`: the
  ends $`\lambda = 0` and $`\lambda = 1` are broken faces of the continuation between the cobordism
  functions, with the signs $`(-1)^{\lambda_C}` and $`-(-1)^{\lambda_C}`.
* {forward}`TauCeti.BottChainData.Continuation.Homotopy.differential_map_add_map_differential`:
  $`D' \Theta + \Theta D = \Psi_0 - \Psi_1`.
* {forward}`TauCeti.BottChainData.Continuation.Homotopy.homologyMap_chainMap_eq`: homotopic
  continuations induce the same map on homology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps of Morse complexes, and the chain
  homotopies between them induced by homotopies of homotopies) and §6.2 (the Morse–Bott complex
  of geometric chains).
-/

public section

open CategoryTheory

namespace TauCeti

/-! ### Dimensions and signs -/

section Signs

variable {ι ι' : Type*} (rank : ι → ℕ) (rank' : ι' → ℕ) (dim : ι → ℕ) (dim' : ι' → ℕ)

/-- *The dimension of the parametrized continuation trajectories* from the component {lean}`C` of
$`f` to the component {lean}`D` of $`f'` along a homotopy of homotopies, $`n_{CD} + 1`: a parameter
$`\lambda \in [0, 1]` and a continuation trajectory of the $`\lambda`-th homotopy. -/
def bottContinuationHomotopyDim (C : ι) (D : ι') : ℤ := bottContinuationDim rank rank' dim C D + 1

theorem bottContinuationHomotopyDim_def (C : ι) (D : ι') :
    bottContinuationHomotopyDim rank rank' dim C D = bottContinuationDim rank rank' dim C D + 1 :=
  (rfl)

/-- *The exponent of the sign of the homotopy correspondence* from {lean}`C` to {lean}`D`,
$`\theta_{CD} = 1 + (\lambda'_D + 1)(n_{CD} + 1)`: the signed homotopy correspondence is
$`(-1)^{\theta_{CD}}` times the endpoint pushforward along the parametrized continuation
trajectories. -/
def bottContinuationHomotopyExponent (C : ι) (D : ι') : ℤ :=
  1 + (rank' D + 1) * bottContinuationHomotopyDim rank rank' dim C D

theorem bottContinuationHomotopyExponent_def (C : ι) (D : ι') :
    bottContinuationHomotopyExponent rank rank' dim C D =
      1 + (rank' D + 1) * bottContinuationHomotopyDim rank rank' dim C D :=
  (rfl)

/-- *The exponent of the sign of the broken face at the start* through the component {lean}`E` of
$`f`, of the parametrized continuation trajectories from {lean}`C` to {lean}`D`:
$`a b + e (a + b) + e \lambda_E`, with $`a = m_{CE}`, $`b = n_{ED}` and $`e = \dim E`. It is the
broken-face exponent of the continuation between the two cobordism functions, plus the sign
{lean}`dim C` of the pushforward along the trajectories of $`f` inside $`M \times \{0\}`, up to an
even number
({forward}`TauCeti.negOnePow_bottContinuationSourceFaceExponent_bottCylinderRank_inl_inl_inr`). -/
def bottContinuationHomotopySourceFaceExponent (C E : ι) (D : ι') : ℤ :=
  bottTrajectoryDim rank dim C E * bottContinuationDim rank rank' dim E D +
    dim E * (bottTrajectoryDim rank dim C E + bottContinuationDim rank rank' dim E D) +
    dim E * rank E

theorem bottContinuationHomotopySourceFaceExponent_def (C E : ι) (D : ι') :
    bottContinuationHomotopySourceFaceExponent rank rank' dim C E D =
      bottTrajectoryDim rank dim C E * bottContinuationDim rank rank' dim E D +
        dim E * (bottTrajectoryDim rank dim C E + bottContinuationDim rank rank' dim E D) +
        dim E * rank E :=
  (rfl)

/-- *The exponent of the sign of the broken face at the end* through the component {lean}`E` of
$`f'`, of the parametrized continuation trajectories from {lean}`C` to {lean}`D`:
$`a + b + 1 + e \lambda'_E + a b + e (a + b)`, with $`a = n_{CE}`, $`b = m'_{ED}` and $`e = \dim E`.
It is the broken-face exponent of the continuation between the two cobordism functions, up to an
even number
({forward}`TauCeti.negOnePow_bottContinuationTargetFaceExponent_bottCylinderRank_inl_inr_inr`). -/
def bottContinuationHomotopyTargetFaceExponent (C : ι) (E D : ι') : ℤ :=
  bottContinuationDim rank rank' dim C E + bottTrajectoryDim rank' dim' E D + 1 +
    dim' E * rank' E +
    bottContinuationDim rank rank' dim C E * bottTrajectoryDim rank' dim' E D +
    dim' E * (bottContinuationDim rank rank' dim C E + bottTrajectoryDim rank' dim' E D)

theorem bottContinuationHomotopyTargetFaceExponent_def (C : ι) (E D : ι') :
    bottContinuationHomotopyTargetFaceExponent rank rank' dim dim' C E D =
      bottContinuationDim rank rank' dim C E + bottTrajectoryDim rank' dim' E D + 1 +
        dim' E * rank' E +
        bottContinuationDim rank rank' dim C E * bottTrajectoryDim rank' dim' E D +
        dim' E * (bottContinuationDim rank rank' dim C E + bottTrajectoryDim rank' dim' E D) :=
  (rfl)

/-- *The parity at the start*: with $`\theta` the homotopy exponents and $`g` the correspondence
exponents of $`f`,
$`(-1)^{\lambda'_D} (-1)^{\theta_{CD}} (-1)^{\sigma_{CED}} = -(-1)^{\theta_{ED}} (-1)^{g_{CE}}`. It
makes the broken faces at the start of the parametrized continuation trajectories cancel the
composites $`\Theta_{ED} F_{CE}`. -/
theorem negOnePow_bottContinuationHomotopySourceFaceExponent (C E : ι) (D : ι') :
    (rank' D : ℤ).negOnePow * (bottContinuationHomotopyExponent rank rank' dim C D).negOnePow *
        (bottContinuationHomotopySourceFaceExponent rank rank' dim C E D).negOnePow =
      -((bottContinuationHomotopyExponent rank rank' dim E D).negOnePow *
        (bottCorrespondenceExponent rank dim C E).negOnePow) := by
  simp only [← Int.negOnePow_add, ← Int.negOnePow_succ]
  rw [Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationHomotopyExponent, bottContinuationHomotopySourceFaceExponent,
    bottContinuationHomotopyDim, bottCorrespondenceExponent_def, bottTrajectoryDim_def,
    bottContinuationDim_def]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank E : ZMod 2) = e, (rank' D : ZMod 2) = d,
    (dim C : ZMod 2) = x, (dim E : ZMod 2) = y
  revert c e d x y
  decide

/-- *The parity at the end*: with $`\theta` the homotopy exponents and $`g'` the correspondence
exponents of $`f'`,
$`(-1)^{\lambda'_D} (-1)^{\theta_{CD}} (-1)^{\tau_{CED}} = -(-1)^{g'_{ED}} (-1)^{\theta_{CE}}`. It
makes the broken faces at the end of the parametrized continuation trajectories cancel the
composites $`F'_{ED} \Theta_{CE}`. -/
theorem negOnePow_bottContinuationHomotopyTargetFaceExponent (C : ι) (E D : ι') :
    (rank' D : ℤ).negOnePow * (bottContinuationHomotopyExponent rank rank' dim C D).negOnePow *
        (bottContinuationHomotopyTargetFaceExponent rank rank' dim dim' C E D).negOnePow =
      -((bottCorrespondenceExponent rank' dim' E D).negOnePow *
        (bottContinuationHomotopyExponent rank rank' dim C E).negOnePow) := by
  simp only [← Int.negOnePow_add, ← Int.negOnePow_succ]
  rw [Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationHomotopyExponent, bottContinuationHomotopyTargetFaceExponent,
    bottContinuationHomotopyDim, bottCorrespondenceExponent_def, bottTrajectoryDim_def,
    bottContinuationDim_def]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank' E : ZMod 2) = e, (rank' D : ZMod 2) = d,
    (dim C : ZMod 2) = x, (dim' E : ZMod 2) = y
  revert c e d x y
  decide

/-- *The parity at the ends*:
$`(-1)^{\lambda'_D} (-1)^{\theta_{CD}} (-1)^{\lambda_C} = (-1)^{\psi_{CD}}`, with $`\psi` the
continuation exponents. It makes the ends $`\lambda = 0` and $`\lambda = 1` of the parametrized
continuation trajectories the continuation correspondences $`\Psi_{0,CD}` and $`-\Psi_{1,CD}`. -/
theorem negOnePow_bottContinuationHomotopyExponent (C : ι) (D : ι') :
    (rank' D : ℤ).negOnePow * (bottContinuationHomotopyExponent rank rank' dim C D).negOnePow *
        (rank C : ℤ).negOnePow =
      (bottContinuationExponent rank rank' dim C D).negOnePow := by
  simp only [← Int.negOnePow_add]
  rw [Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationHomotopyExponent, bottContinuationHomotopyDim,
    bottContinuationExponent_def, bottContinuationDim_def]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank' D : ZMod 2) = d, (dim C : ZMod 2) = x
  revert c d x
  decide

/-! The signs of the continuation between the two cobordism functions, whose components are the
$`C \times \{0\}`, at rank $`\lambda_C + 1`, and the $`D \times \{1\}`, at rank $`\lambda'_D`, on
both sides. -/

/-- The parametrized continuation trajectories from $`C \times \{0\}` to $`D \times \{1\}` are the
continuation trajectories between the cobordism functions: their dimension is $`n_{CD} + 1`. -/
@[simp]
theorem bottContinuationDim_bottCylinderRank_inl_inr (C : ι) (D : ι') :
    bottContinuationDim (bottCylinderRank rank rank') (bottCylinderRank rank rank')
        (Sum.elim dim dim') (.inl C) (.inr D) =
      bottContinuationHomotopyDim rank rank' dim C D := by
  simp only [bottContinuationDim_def, bottContinuationHomotopyDim_def, bottCylinderRank_inl,
    bottCylinderRank_inr, Sum.elim_inl]
  push_cast
  ring

/-- The broken face at the start through $`E \times \{0\}` of the continuation between the cobordism
functions, with the sign {lean}`(-1)^dim C` of the pushforward along the trajectories of $`f` inside
$`M \times \{0\}`, is the broken face at the start of the parametrized continuation trajectories. -/
theorem negOnePow_bottContinuationSourceFaceExponent_bottCylinderRank_inl_inl_inr (C E : ι)
    (D : ι') :
    (bottContinuationSourceFaceExponent (bottCylinderRank rank rank') (bottCylinderRank rank rank')
        (Sum.elim dim dim') (.inl C) (.inl E) (.inr D)).negOnePow * (dim C : ℤ).negOnePow =
      (bottContinuationHomotopySourceFaceExponent rank rank' dim C E D).negOnePow := by
  rw [← Int.negOnePow_add, Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationSourceFaceExponent_def, bottContinuationHomotopySourceFaceExponent_def,
    bottTrajectoryDim_def, bottContinuationDim_def, bottCylinderRank_inl, bottCylinderRank_inr,
    Sum.elim_inl]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank E : ZMod 2) = e, (rank' D : ZMod 2) = d,
    (dim C : ZMod 2) = x, (dim E : ZMod 2) = y
  revert c e d x y
  decide

/-- The broken face at the end through $`E \times \{1\}` of the continuation between the cobordism
functions is the broken face at the end of the parametrized continuation trajectories. -/
theorem negOnePow_bottContinuationTargetFaceExponent_bottCylinderRank_inl_inr_inr (C : ι)
    (E D : ι') :
    (bottContinuationTargetFaceExponent (bottCylinderRank rank rank') (bottCylinderRank rank rank')
        (Sum.elim dim dim') (Sum.elim dim dim') (.inl C) (.inr E) (.inr D)).negOnePow =
      (bottContinuationHomotopyTargetFaceExponent rank rank' dim dim' C E D).negOnePow := by
  rw [Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationTargetFaceExponent_def, bottContinuationHomotopyTargetFaceExponent_def,
    bottTrajectoryDim_def, bottContinuationDim_def, bottCylinderRank_inl, bottCylinderRank_inr,
    Sum.elim_inl, Sum.elim_inr]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank' E : ZMod 2) = e, (rank' D : ZMod 2) = d,
    (dim C : ZMod 2) = x, (dim' E : ZMod 2) = y
  revert c e d x y
  decide

/-- *The end $`\lambda = 0`*: the broken face at the start through $`D \times \{1\}` of the
continuation between the cobordism functions, followed by the constant continuation trajectories of
$`D \times \{1\}`, carries the sign $`(-1)^{\lambda_C}`. -/
theorem negOnePow_bottContinuationSourceFaceExponent_bottCylinderRank_inl_inr_inr (C : ι)
    (D : ι') :
    (bottContinuationSourceFaceExponent (bottCylinderRank rank rank') (bottCylinderRank rank rank')
        (Sum.elim dim dim') (.inl C) (.inr D) (.inr D)).negOnePow *
        ((bottCylinderRank rank rank' (.inr D) : ℤ) +
          ((Sum.elim dim dim' (.inr D) : ℕ) : ℤ) *
            (bottCylinderRank rank rank' (.inr D) + 1)).negOnePow =
      (rank C : ℤ).negOnePow := by
  rw [← Int.negOnePow_add, Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationSourceFaceExponent_def, bottTrajectoryDim_def,
    bottContinuationDim_def, bottCylinderRank_inl, bottCylinderRank_inr, Sum.elim_inl,
    Sum.elim_inr]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank' D : ZMod 2) = d, (dim C : ZMod 2) = x,
    (dim' D : ZMod 2) = z
  revert c d x z
  decide

/-- *The end $`\lambda = 1`*: the constant continuation trajectories of $`C \times \{0\}`, followed
by the broken face at the end through $`C \times \{0\}` of the continuation between the cobordism
functions, carry the sign $`-(-1)^{\lambda_C}`. -/
theorem negOnePow_bottContinuationTargetFaceExponent_bottCylinderRank_inl_inl_inr (C : ι)
    (D : ι') :
    (bottContinuationTargetFaceExponent (bottCylinderRank rank rank') (bottCylinderRank rank rank')
        (Sum.elim dim dim') (Sum.elim dim dim') (.inl C) (.inl C) (.inr D)).negOnePow *
        ((bottCylinderRank rank rank' (.inl C) : ℤ) +
          ((Sum.elim dim dim' (.inl C) : ℕ) : ℤ) *
            (bottCylinderRank rank rank' (.inl C) + 1)).negOnePow =
      -(rank C : ℤ).negOnePow := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_negOnePow_iff_intCast]
  simp only [bottContinuationTargetFaceExponent_def, bottTrajectoryDim_def,
    bottContinuationDim_def, bottCylinderRank_inl, bottCylinderRank_inr, Sum.elim_inl]
  push_cast
  generalize (rank C : ZMod 2) = c, (rank' D : ZMod 2) = d, (dim C : ZMod 2) = x
  revert c d x
  decide

end Signs

/-! ### Homotopies of continuations -/

namespace BottChainData.Continuation

variable {ι ι' : Type*} {R : Type*} [Semiring R] [Fintype ι] [Fintype ι'] {M : ι → Type*}
  {M' : ι' → Type*} [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] [∀ D, AddCommGroup (M' D)]
  [∀ D, Module R (M' D)] {B : BottChainData R ι M} {B' : BottChainData R ι' M'}

/-- *A homotopy between continuations* {lean}`Q₀` and {lean}`Q₁` from {lean}`B` to {lean}`B'`. For
each component $`C` of {lean}`B` and $`D` of {lean}`B'`, the pushforward $`K_{CD}` along the
parametrized continuation trajectories from $`C` to $`D` satisfies the face relation of their
compactification: the boundary of $`K_{CD}(\sigma)` consists of the input-boundary face
$`(-1)^{\lambda_C + 1 - \lambda'_D} K_{CD}(\partial\sigma)`, the faces
$`(-1)^{\sigma_{CED}} K_{ED}(P_{CE}(\sigma))` where a trajectory of {lean}`B` breaks off at the
start through a component $`E` of {lean}`B`, the faces $`(-1)^{\tau_{CED}} P'_{ED}(K_{CE}(\sigma))`
where a trajectory of {lean}`B'` breaks off at the end through a component $`E` of {lean}`B'`, and
the two ends $`(-1)^{\lambda_C} (Q_{0,CD} - Q_{1,CD})(\sigma)`. This is the face relation of the
continuation between the cobordism functions of {lean}`Q₀` and {lean}`Q₁` at
$`(C \times \{0\}, D \times \{1\})`
({forward}`TauCeti.BottChainData.Continuation.Homotopy.toContinuation`). -/
@[ext]
structure Homotopy (Q₀ Q₁ : Continuation B B') where
  /-- The endpoint pushforward along the parametrized continuation trajectories from {lean}`C` to
  {lean}`D`. -/
  pushforward : ∀ C D, M C →ₗ[R] M' D
  boundary_comp_pushforward : ∀ C D, B'.boundary D ∘ₗ pushforward C D =
    ((B.rank C : ℤ) + 1 - B'.rank D).negOnePow • (pushforward C D ∘ₗ B.boundary C) +
      ∑ E, (bottContinuationHomotopySourceFaceExponent B.rank B'.rank B.dim C E D).negOnePow •
        (pushforward E D ∘ₗ B.pushforward C E) +
      ∑ E,
        (bottContinuationHomotopyTargetFaceExponent B.rank B'.rank B.dim B'.dim C E D).negOnePow •
          (B'.pushforward E D ∘ₗ pushforward C E) +
      (B.rank C : ℤ).negOnePow • (Q₀.pushforward C D - Q₁.pushforward C D)

namespace Homotopy

variable {Q₀ Q₁ Q₂ : Continuation B B'} (K : Homotopy Q₀ Q₁)

/-- *The signed homotopy correspondence* $`\Theta_{CD} = (-1)^{\theta_{CD}} K_{CD}` from {lean}`C`
to {lean}`D`. -/
def correspondence (C : ι) (D : ι') : M C →ₗ[R] M' D :=
  (bottContinuationHomotopyExponent B.rank B'.rank B.dim C D).negOnePow • K.pushforward C D

theorem correspondence_apply (C : ι) (D : ι') (x : M C) :
    K.correspondence C D x =
      (bottContinuationHomotopyExponent B.rank B'.rank B.dim C D).negOnePow •
        K.pushforward C D x := by
  rw [correspondence, LinearMap.smul_apply]

/-- *The homotopy map* from the chains of {lean}`B` to those of {lean}`B'`: its component in $`D` is
the sum of the homotopy correspondences $`\Theta_{CD}` applied to the $`C`-components. -/
def map : (∀ C, M C) →ₗ[R] (∀ D, M' D) :=
  LinearMap.pi fun D ↦ ∑ C, K.correspondence C D ∘ₗ LinearMap.proj C

@[simp]
theorem map_apply (x : ∀ C, M C) (D : ι') : K.map x D = ∑ C, K.correspondence C D (x C) := by
  simp [map, LinearMap.sum_apply]

/-- *The component identity of the chain homotopy*: for every component {lean}`C` of {lean}`B` and
{lean}`D` of {lean}`B'`,
$`(-1)^{\lambda'_D} \partial' \Theta_{CD} + \sum_E F'_{ED} \Theta_{CE} + (-1)^{\lambda_C} \Theta_{CD} \partial + \sum_E \Theta_{ED} F_{CE} = \Psi_{0,CD} - \Psi_{1,CD}`.
-/
theorem boundary_comp_correspondence_add (C : ι) (D : ι') :
    (B'.rank D : ℤ).negOnePow • (B'.boundary D ∘ₗ K.correspondence C D) +
        ∑ E, B'.correspondence E D ∘ₗ K.correspondence C E +
      ((B.rank C : ℤ).negOnePow • (K.correspondence C D ∘ₗ B.boundary C) +
        ∑ E, K.correspondence E D ∘ₗ B.correspondence C E) =
      Q₀.correspondence C D - Q₁.correspondence C D := by
  have hF : ∀ C E, B.correspondence C E =
      (bottCorrespondenceExponent B.rank B.dim C E).negOnePow • B.pushforward C E :=
    fun C E ↦ LinearMap.ext (B.correspondence_apply C E)
  have hF' : ∀ E D, B'.correspondence E D =
      (bottCorrespondenceExponent B'.rank B'.dim E D).negOnePow • B'.pushforward E D :=
    fun E D ↦ LinearMap.ext (B'.correspondence_apply E D)
  have hΨ : ∀ (Q : Continuation B B'), Q.correspondence C D =
      (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow • Q.pushforward C D :=
    fun Q ↦ LinearMap.ext (Q.correspondence_apply C D)
  simp only [correspondence, hF, hF', hΨ, LinearMap.comp_smul, LinearMap.smul_comp,
    K.boundary_comp_pushforward, smul_add, smul_sub, Finset.smul_sum, smul_smul]
  -- the input-boundary face cancels the composite `Θ_CD ∂`
  have hX : (B'.rank D : ℤ).negOnePow *
      ((bottContinuationHomotopyExponent B.rank B'.rank B.dim C D).negOnePow *
        ((B.rank C : ℤ) + 1 - B'.rank D).negOnePow) =
        -((B.rank C : ℤ).negOnePow *
          (bottContinuationHomotopyExponent B.rank B'.rank B.dim C D).negOnePow) := by
    rw [mul_left_comm, ← Int.negOnePow_add, add_sub_cancel, Int.negOnePow_succ, mul_neg, mul_comm]
  -- the broken faces at the start cancel the composites `Θ_ED F_CE`
  have hY : ∀ E, (B'.rank D : ℤ).negOnePow *
      ((bottContinuationHomotopyExponent B.rank B'.rank B.dim C D).negOnePow *
        (bottContinuationHomotopySourceFaceExponent B.rank B'.rank B.dim C E D).negOnePow) =
      -((bottCorrespondenceExponent B.rank B.dim C E).negOnePow *
        (bottContinuationHomotopyExponent B.rank B'.rank B.dim E D).negOnePow) := fun E ↦ by
    rw [← mul_assoc, negOnePow_bottContinuationHomotopySourceFaceExponent, mul_comm]
  -- the broken faces at the end cancel the composites `F'_ED Θ_CE`
  have hZ : ∀ E, (B'.rank D : ℤ).negOnePow *
      ((bottContinuationHomotopyExponent B.rank B'.rank B.dim C D).negOnePow *
        (bottContinuationHomotopyTargetFaceExponent B.rank B'.rank B.dim B'.dim C E D).negOnePow) =
      -((bottContinuationHomotopyExponent B.rank B'.rank B.dim C E).negOnePow *
        (bottCorrespondenceExponent B'.rank B'.dim E D).negOnePow) := fun E ↦ by
    rw [← mul_assoc, negOnePow_bottContinuationHomotopyTargetFaceExponent, mul_comm]
  -- the two ends are the continuation correspondences
  have hW : (B'.rank D : ℤ).negOnePow *
      ((bottContinuationHomotopyExponent B.rank B'.rank B.dim C D).negOnePow *
        (B.rank C : ℤ).negOnePow) =
      (bottContinuationExponent B.rank B'.rank B.dim C D).negOnePow := by
    rw [← mul_assoc, negOnePow_bottContinuationHomotopyExponent]
  simp only [hX, hY, hZ, hW, Units.neg_smul, Finset.sum_neg_distrib]
  abel

/-- The component identity of the chain homotopy, applied to a chain {lean}`x` on {lean}`C`. -/
theorem boundary_comp_correspondence_add_apply (C : ι) (D : ι') (x : M C) :
    (B'.rank D : ℤ).negOnePow • B'.boundary D (K.correspondence C D x) +
        ∑ E, B'.correspondence E D (K.correspondence C E x) +
      ((B.rank C : ℤ).negOnePow • K.correspondence C D (B.boundary C x) +
        ∑ E, K.correspondence E D (B.correspondence C E x)) =
      Q₀.correspondence C D x - Q₁.correspondence C D x := by
  simpa [LinearMap.sum_apply] using
    LinearMap.congr_fun (K.boundary_comp_correspondence_add C D) x

/-- *The homotopy map is a chain homotopy* between the continuation maps:
$`D' \Theta + \Theta D = \Psi_0 - \Psi_1`. -/
theorem differential_map_add_map_differential (x : ∀ C, M C) :
    B'.differential (K.map x) + K.map (B.differential x) = Q₀.map x - Q₁.map x := by
  funext D
  -- sum the component identity over the components `C` carrying the chains `x C`
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) fun C _ ↦
    K.boundary_comp_correspondence_add_apply C D (x C)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Units.smul_def] at h
  -- exchange the double sums to the order in which `D' (Θ x)` and `Θ (D x)` produce them
  rw [Finset.sum_comm (f := fun C E ↦ B'.correspondence E D (K.correspondence C E (x C))),
    Finset.sum_comm (f := fun C E ↦ K.correspondence E D (B.correspondence C E (x C)))] at h
  simpa only [Pi.add_apply, Pi.sub_apply, differential_apply, map_apply,
    Continuation.map_apply, Units.smul_def, map_add, map_zsmul, map_sum, Finset.smul_sum,
    Finset.sum_add_distrib, add_assoc] using h

/-- The homotopy map is a chain homotopy, as an equality of linear maps. -/
theorem differential_comp_map_add_map_comp_differential :
    B'.differential ∘ₗ K.map + K.map ∘ₗ B.differential = Q₀.map - Q₁.map :=
  LinearMap.ext K.differential_map_add_map_differential

/-- *The constant homotopy* of a continuation: the parametrized continuation trajectories of the
constant family are degenerate, so their pushforwards vanish. -/
def refl (Q : Continuation B B') : Homotopy Q Q where
  pushforward _ _ := 0
  boundary_comp_pushforward C D := by simp

@[simp]
theorem refl_pushforward (Q : Continuation B B') (C : ι) (D : ι') :
    (refl Q).pushforward C D = 0 :=
  (rfl)

/-- *The reversed homotopy* from {lean}`Q₁` to {lean}`Q₀`: reversing the parameter reverses the
orientation of the parametrized continuation trajectories. -/
def symm : Homotopy Q₁ Q₀ where
  pushforward C D := -K.pushforward C D
  boundary_comp_pushforward C D := by
    simp only [LinearMap.comp_neg, LinearMap.neg_comp, K.boundary_comp_pushforward, smul_neg,
      Finset.sum_neg_distrib, ← neg_sub (Q₀.pushforward C D)]
    abel

@[simp]
theorem symm_pushforward (C : ι) (D : ι') : K.symm.pushforward C D = -K.pushforward C D :=
  (rfl)

/-- *The concatenated homotopy* from {lean}`Q₀` to {lean}`Q₂`: the parametrized continuation
trajectories of the concatenated family are the union of those of the two families, glued along the
continuation trajectories of {lean}`Q₁`. -/
def trans (K' : Homotopy Q₁ Q₂) : Homotopy Q₀ Q₂ where
  pushforward C D := K.pushforward C D + K'.pushforward C D
  boundary_comp_pushforward C D := by
    simp only [LinearMap.comp_add, LinearMap.add_comp, K.boundary_comp_pushforward,
      K'.boundary_comp_pushforward, smul_add, smul_sub, Finset.sum_add_distrib]
    abel

@[simp]
theorem trans_pushforward (K' : Homotopy Q₁ Q₂) (C : ι) (D : ι') :
    (K.trans K').pushforward C D = K.pushforward C D + K'.pushforward C D :=
  (rfl)

/-- The constant homotopy has the zero homotopy map. -/
@[simp]
theorem map_refl (Q : Continuation B B') : (refl Q).map = 0 :=
  LinearMap.ext fun x ↦ funext fun D ↦ by simp [correspondence_apply]

/-- The reversed homotopy has the negated homotopy map. -/
@[simp]
theorem map_symm : K.symm.map = -K.map :=
  LinearMap.ext fun x ↦ funext fun D ↦ by simp [correspondence_apply]

/-- The concatenated homotopy has the sum of the homotopy maps. -/
@[simp]
theorem map_trans (K' : Homotopy Q₁ Q₂) : (K.trans K').map = K.map + K'.map :=
  LinearMap.ext fun x ↦ funext fun D ↦ by simp [correspondence_apply, Finset.sum_add_distrib]

end Homotopy

end BottChainData.Continuation

/-! ### The continuation between the cobordism functions -/

namespace BottChainData.Continuation.Homotopy

variable {ι ι' : Type*} {R : Type*} [Semiring R] [Fintype ι] [Fintype ι'] [DecidableEq ι]
  [DecidableEq ι'] {N : ι ⊕ ι' → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  {B : BottChainData R ι fun C ↦ N (.inl C)} {B' : BottChainData R ι' fun D ↦ N (.inr D)}
  {Q₀ Q₁ : Continuation B B'} (K : Homotopy Q₀ Q₁)

/-- The continuation pushforwards between the cobordism functions of {lean}`Q₀` and {lean}`Q₁`: the
identity continuation on $`M \times \{0\}` and on $`M \times \{1\}`, the homotopy pushforwards
$`K_{CD}` from $`M \times \{0\}` to $`M \times \{1\}`, and none from $`M \times \{1\}` back to
$`M \times \{0\}`. -/
private def cylinderPushforward : ∀ i j, N i →ₗ[R] N j
  | .inl C, .inl E => (Continuation.refl Q₀.cylinder).pushforward (.inl C) (.inl E)
  | .inl C, .inr D => K.pushforward C D
  | .inr _, .inl _ => 0
  | .inr E, .inr D => (Continuation.refl Q₁.cylinder).pushforward (.inr E) (.inr D)

/-- Only the constant trajectories of $`C \times \{0\}` contribute to a sum over the pushforwards of
the identity continuation out of $`C \times \{0\}` into $`M \times \{0\}`. -/
private theorem sum_smul_comp_refl_pushforward_inl_inl (X : BottChainData R (ι ⊕ ι') N) (C : ι)
    {P : Type*} [AddCommGroup P] [Module R P] (s : ι → ℤˣ) (g : ∀ E, N (.inl E) →ₗ[R] P) :
    ∑ E, s E • (g E ∘ₗ (Continuation.refl X).pushforward (.inl C) (.inl E)) =
      s C • (g C ∘ₗ (Continuation.refl X).pushforward (.inl C) (.inl C)) :=
  Fintype.sum_eq_single C fun E hE ↦ by
    rw [refl_pushforward_of_ne _ (Sum.inl_injective.ne (Ne.symm hE)), LinearMap.comp_zero,
      smul_zero]

/-- Only the constant trajectories of $`D \times \{1\}` contribute to a sum over the pushforwards of
the identity continuation out of $`M \times \{1\}` into $`D \times \{1\}`. -/
private theorem sum_smul_refl_pushforward_inr_inr_comp (X : BottChainData R (ι ⊕ ι') N) (D : ι')
    {P : Type*} [AddCommGroup P] [Module R P] (s : ι' → ℤˣ) (g : ∀ E, P →ₗ[R] N (.inr E)) :
    ∑ E, s E • ((Continuation.refl X).pushforward (.inr E) (.inr D) ∘ₗ g E) =
      s D • ((Continuation.refl X).pushforward (.inr D) (.inr D) ∘ₗ g D) :=
  Fintype.sum_eq_single D fun E hE ↦ by
    rw [refl_pushforward_of_ne _ (Sum.inr_injective.ne hE), LinearMap.zero_comp, smul_zero]

private theorem cylinderBoundary_comp_cylinderPushforward_inl_inr (C : ι) (D : ι') :
    Q₁.cylinder.boundary (.inr D) ∘ₗ K.cylinderPushforward (.inl C) (.inr D) =
      ((Q₀.cylinder.rank (.inl C) : ℤ) - Q₁.cylinder.rank (.inr D)).negOnePow •
          (K.cylinderPushforward (.inl C) (.inr D) ∘ₗ Q₀.cylinder.boundary (.inl C)) +
        ∑ e, (bottContinuationSourceFaceExponent Q₀.cylinder.rank Q₁.cylinder.rank
          Q₀.cylinder.dim (.inl C) e (.inr D)).negOnePow •
            (K.cylinderPushforward e (.inr D) ∘ₗ Q₀.cylinder.pushforward (.inl C) e) +
        ∑ e, (bottContinuationTargetFaceExponent Q₀.cylinder.rank Q₁.cylinder.rank
          Q₀.cylinder.dim Q₁.cylinder.dim (.inl C) e (.inr D)).negOnePow •
            (Q₁.cylinder.pushforward e (.inr D) ∘ₗ K.cylinderPushforward (.inl C) e) := by
  simp only [cylinderPushforward, cylinder_rank, cylinder_dim, cylinder_boundary_inl,
    cylinder_boundary_inr, cylinder_pushforward_inl_inl, cylinder_pushforward_inl_inr,
    cylinder_pushforward_inr_inr, Fintype.sum_sum_type]
  -- only the constant trajectories of `D × {1}` and of `C × {0}` contribute to the broken faces
  -- through `M × {1}` at the start and through `M × {0}` at the end: these are the two ends
  rw [sum_smul_refl_pushforward_inr_inr_comp, sum_smul_comp_refl_pushforward_inl_inl,
    refl_pushforward_self, refl_pushforward_self, K.boundary_comp_pushforward]
  have hin : ((bottCylinderRank B.rank B'.rank (.inl C) : ℤ) -
      bottCylinderRank B.rank B'.rank (.inr D)) = B.rank C + 1 - B'.rank D := by
    simp only [bottCylinderRank_inl, bottCylinderRank_inr]
    push_cast
    ring
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp,
    smul_smul, cylinder_rank, cylinder_dim, hin,
    negOnePow_bottContinuationSourceFaceExponent_bottCylinderRank_inl_inl_inr,
    negOnePow_bottContinuationTargetFaceExponent_bottCylinderRank_inl_inr_inr,
    negOnePow_bottContinuationSourceFaceExponent_bottCylinderRank_inl_inr_inr,
    negOnePow_bottContinuationTargetFaceExponent_bottCylinderRank_inl_inl_inr, Units.neg_smul,
    smul_sub]
  abel

/-- The face relation of the continuation between the cobordism functions. Off the block from
$`M \times \{0\}` to $`M \times \{1\}` it is the face relation of the identity continuation, since
the two cobordism functions agree on $`M \times \{0\}` and on $`M \times \{1\}`. -/
private theorem cylinderBoundary_comp_cylinderPushforward (i j : ι ⊕ ι') :
    Q₁.cylinder.boundary j ∘ₗ K.cylinderPushforward i j =
      ((Q₀.cylinder.rank i : ℤ) - Q₁.cylinder.rank j).negOnePow •
          (K.cylinderPushforward i j ∘ₗ Q₀.cylinder.boundary i) +
        ∑ e, (bottContinuationSourceFaceExponent Q₀.cylinder.rank Q₁.cylinder.rank
          Q₀.cylinder.dim i e j).negOnePow •
            (K.cylinderPushforward e j ∘ₗ Q₀.cylinder.pushforward i e) +
        ∑ e, (bottContinuationTargetFaceExponent Q₀.cylinder.rank Q₁.cylinder.rank
          Q₀.cylinder.dim Q₁.cylinder.dim i e j).negOnePow •
            (Q₁.cylinder.pushforward e j ∘ₗ K.cylinderPushforward i e) := by
  rcases i with C | C <;> rcases j with D | D
  · -- inside `M × {0}`: the identity continuation of the cobordism function of `Q₀`
    simpa only [cylinderPushforward, cylinder_rank, cylinder_dim, cylinder_boundary_inl,
      cylinder_pushforward_inl_inl, cylinder_pushforward_inr_inl, Fintype.sum_sum_type,
      refl_pushforward_of_ne _ Sum.inr_ne_inl, refl_pushforward_of_ne _ Sum.inl_ne_inr,
      LinearMap.zero_comp, LinearMap.comp_zero, smul_zero, Finset.sum_const_zero, add_zero]
      using (Continuation.refl Q₀.cylinder).boundary_comp_pushforward (.inl C) (.inl D)
  · exact K.cylinderBoundary_comp_cylinderPushforward_inl_inr C D
  · -- from `M × {1}` back to `M × {0}`: nothing
    simp [cylinderPushforward, Fintype.sum_sum_type]
  · -- inside `M × {1}`: the identity continuation of the cobordism function of `Q₁`
    simpa only [cylinderPushforward, cylinder_rank, cylinder_dim, cylinder_boundary_inr,
      cylinder_pushforward_inr_inr, cylinder_pushforward_inr_inl, Fintype.sum_sum_type,
      refl_pushforward_of_ne _ Sum.inr_ne_inl, LinearMap.zero_comp, LinearMap.comp_zero,
      smul_zero, Finset.sum_const_zero, zero_add]
      using (Continuation.refl Q₁.cylinder).boundary_comp_pushforward (.inr C) (.inr D)

/-- *The continuation between the cobordism functions* of {lean}`Q₀` and {lean}`Q₁`. A homotopy of
homotopies from $`f` to $`f'` is a homotopy between the two cobordism functions on
$`M \times [0, 1]`, constant on $`M \times \{0\}` and on $`M \times \{1\}`: its continuation
pushforwards are the identity continuation there, the homotopy pushforwards $`K_{CD}` from
$`C \times \{0\}` to $`D \times \{1\}`, and none from $`M \times \{1\}` back to $`M \times \{0\}`.
The face relation of a homotopy of continuations is the face relation of these continuation
pushforwards. -/
def toContinuation : Continuation Q₀.cylinder Q₁.cylinder where
  pushforward := K.cylinderPushforward
  boundary_comp_pushforward := K.cylinderBoundary_comp_cylinderPushforward

@[simp]
theorem toContinuation_pushforward_inl_inl (C E : ι) :
    K.toContinuation.pushforward (.inl C) (.inl E) =
      (Continuation.refl Q₀.cylinder).pushforward (.inl C) (.inl E) :=
  (rfl)

@[simp]
theorem toContinuation_pushforward_inl_inr (C : ι) (D : ι') :
    K.toContinuation.pushforward (.inl C) (.inr D) = K.pushforward C D :=
  (rfl)

@[simp]
theorem toContinuation_pushforward_inr_inl (D : ι') (C : ι) :
    K.toContinuation.pushforward (.inr D) (.inl C) = 0 :=
  (rfl)

@[simp]
theorem toContinuation_pushforward_inr_inr (E D : ι') :
    K.toContinuation.pushforward (.inr E) (.inr D) =
      (Continuation.refl Q₁.cylinder).pushforward (.inr E) (.inr D) :=
  (rfl)

end BottChainData.Continuation.Homotopy

/-! ### The chain homotopy -/

namespace BottChainData.Continuation.Homotopy

universe u v

variable {ι ι' : Type u} {R : Type*} [Ring R] [Fintype ι] [Fintype ι'] {M : ι → Type v}
  {M' : ι' → Type v} [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] [∀ D, AddCommGroup (M' D)]
  [∀ D, Module R (M' D)] {B : BottChainData R ι M} {B' : BottChainData R ι' M'}
  {Q₀ Q₁ : Continuation B B'} (K : Homotopy Q₀ Q₁) {S : ∀ C, ℤ → Submodule R (M C)}
  {S' : ∀ D, ℤ → Submodule R (M' D)}

/-- *The homotopy map raises the total degree by one* when each pushforward $`K_{CD}` shifts the
chain degree by $`\lambda_C - \lambda'_D + 1`, the dimension of the parametrized continuation
trajectories less that of their source component. -/
theorem map_mem_totalDegree
    (hK : ∀ C D j, ∀ x ∈ S C j, K.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D) + 1))
    {k : ℤ} {x : ∀ C, M C} (hx : x ∈ B.totalDegree S k) : K.map x ∈ B'.totalDegree S' (k + 1) := by
  rw [mem_totalDegree_iff] at hx ⊢
  intro D
  rw [map_apply]
  refine sum_mem fun C _ ↦ ?_
  rw [correspondence_apply, Units.smul_def]
  refine zsmul_mem ?_ _
  convert hK C D _ _ (hx C) using 2
  ring

variable (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hboundary' : ∀ C j, ∀ x ∈ S' C j, B'.boundary C x ∈ S' C (j - 1))
  (hpushforward' : ∀ C D j, ∀ x ∈ S' C j,
    B'.pushforward C D x ∈ S' D (j + bottDegreeShift B'.rank C D))
  (hQ₀ : ∀ C D j, ∀ x ∈ S C j, Q₀.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D)))
  (hQ₁ : ∀ C D j, ∀ x ∈ S C j, Q₁.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D)))
  (hK : ∀ C D j, ∀ x ∈ S C j, K.pushforward C D x ∈ S' D (j + (B.rank C - B'.rank D) + 1))

/-- *The chain homotopy between the continuation chain maps* of two homotopic continuations:
the homotopy map, from total degree $`k` to total degree $`k + 1`. -/
noncomputable def chainHomotopy :
    _root_.Homotopy (Q₀.chainMap hboundary hpushforward hboundary' hpushforward' hQ₀)
      (Q₁.chainMap hboundary hpushforward hboundary' hpushforward' hQ₁) :=
  (_root_.Homotopy.ofEq (Q₀.chainMap_eq_chainComplexHom ..)).trans <|
    (B.chainComplexHomotopy B' hboundary hpushforward hboundary' hpushforward' (f := Q₀.map) K.map
      (fun _ _ hx ↦ Q₁.map_mem_totalDegree hQ₁ hx) (fun _ x _ ↦ Q₁.differential_map x)
      (fun _ _ hx ↦ K.map_mem_totalDegree hK hx)
      fun _ x _ ↦ by rw [K.differential_map_add_map_differential, sub_add_cancel]).trans
    (_root_.Homotopy.ofEq (Q₁.chainMap_eq_chainComplexHom ..).symm)

/-- The chain homotopy from total degree {lean}`i` to total degree $`j = i + 1` is the homotopy map.
-/
theorem chainHomotopy_hom_apply {i j : ℤ} (hij : i + 1 = j)
    (x : (B.chainComplex hboundary hpushforward).X i) :
    ((((K.chainHomotopy hboundary hpushforward hboundary' hpushforward' hQ₀ hQ₁ hK).hom i j).hom x :
        B'.totalDegree S' j)).val = K.map (x : B.totalDegree S i).val := by
  simp only [chainHomotopy, _root_.Homotopy.trans_hom, _root_.Homotopy.ofEq_hom, Pi.zero_apply,
    zero_add, add_zero]
  exact B.chainComplexHomotopy_hom_apply B' hboundary hpushforward hboundary' hpushforward' K.map
    _ _ _ _ hij x

include hK in
/-- *Homotopic continuations induce the same map on homology*: if a homotopy {lean}`K` between
{lean}`Q₀` and {lean}`Q₁` has pushforwards of the right degree, the continuation chain maps of
{lean}`Q₀` and {lean}`Q₁` induce the same map on the homology of the Bott chain complexes. -/
theorem homologyMap_chainMap_eq (k : ℤ) :
    HomologicalComplex.homologyMap
        (Q₀.chainMap hboundary hpushforward hboundary' hpushforward' hQ₀) k =
      HomologicalComplex.homologyMap
        (Q₁.chainMap hboundary hpushforward hboundary' hpushforward' hQ₁) k :=
  (K.chainHomotopy hboundary hpushforward hboundary' hpushforward' hQ₀ hQ₁ hK).homologyMap_eq k

end BottChainData.Continuation.Homotopy

end TauCeti
