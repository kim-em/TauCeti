/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

set_option doc.verso true

/-!
# Pointwise operations on the weak dual

The zero, the addition and the scalar actions on the weak dual {name}`WeakDual` of $`E` over
$`\Bbbk` are those of the continuous $`\Bbbk`-linear maps $`E \to \Bbbk`
({name}`ContinuousLinearMap`), so they are computed pointwise. Registering {name}`IsZeroApply`
and {name}`IsAddApply` (Mathlib registers {name}`IsSMulApply`) makes the generic simp lemmas
{name}`zero_apply`, {name}`add_apply` and {name}`smul_apply`, and the lemma {name}`sum_apply`,
available on the weak dual, so that pointwise computations, such as convex combinations of
functionals, need not pass through {name}`WeakDual.toStrongDual` or unfold the type synonym.
Likewise, {forward}`WeakDual.instIsScalarTower` transfers a scalar tower $`R`, $`S` of actions on
$`\Bbbk` to the weak dual; when $`\Bbbk` is
{name (scope := "Mathlib.Analysis.RCLike.Basic")}`RCLike`
it makes the real action on the weak dual compatible with the $`\Bbbk`-action.

It also records that, for ordered $`E` and $`\Bbbk`, the functionals that are nonnegative on
nonnegative elements form a weak-\* closed set,
{forward}`WeakDual.isClosed_setOf_map_nonneg`.
-/

public section

namespace WeakDual

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

instance instIsZeroApply : IsZeroApply (WeakDual 𝕜 E) where

instance instIsAddApply : IsAddApply (WeakDual 𝕜 E) where

/-- Scalar actions on {lean}`𝕜` that form a scalar tower induce a scalar tower on
{lean}`WeakDual 𝕜 E`. When {lean}`𝕜` is
{name (scope := "Mathlib.Analysis.RCLike.Basic")}`RCLike`
this makes the real action on {lean}`WeakDual 𝕜 E` compatible
with the {lean}`𝕜`-action. -/
instance instIsScalarTower {R S : Type*} [Monoid R] [Monoid S] [SMul R S]
    [DistribMulAction R 𝕜] [SMulCommClass 𝕜 R 𝕜] [ContinuousConstSMul R 𝕜]
    [DistribMulAction S 𝕜] [SMulCommClass 𝕜 S 𝕜] [ContinuousConstSMul S 𝕜]
    [IsScalarTower R S 𝕜] : IsScalarTower R S (WeakDual 𝕜 E) :=
  inferInstanceAs (IsScalarTower R S (StrongDual 𝕜 E))

/-- The functionals that are nonnegative on nonnegative elements form a weak-\* closed set. -/
theorem isClosed_setOf_map_nonneg [Preorder 𝕜] [ClosedIciTopology 𝕜] [LE E] :
    IsClosed {φ : WeakDual 𝕜 E | ∀ a, 0 ≤ a → 0 ≤ φ a} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_Ici.preimage (continuous_eval continuous_id a)

end WeakDual
