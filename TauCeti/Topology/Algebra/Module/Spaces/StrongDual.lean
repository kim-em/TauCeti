/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.TransferInstance
import scripts.DocRoles

set_option doc.verso true

/-!
# Strong-bidual reflexivity from dual identifications

Given topological linear isomorphisms $`a`, a continuous $`\Bbbk`-linear equivalence from
{name}`StrongDual` $`\Bbbk` $`E` onto $`F` and $`b`, a continuous $`\Bbbk`-linear equivalence from
$`E` onto {name}`StrongDual` $`\Bbbk` $`F`, {forward}`ContinuousLinearEquiv.bidualEquivOfDualEquiv`
constructs the topological linear isomorphism {name}`ContinuousLinearEquiv.trans` of $`b` with
{name}`ContinuousLinearEquiv.arrowCongr` of ({name}`ContinuousLinearEquiv.symm` of $`a`) and
{name}`ContinuousLinearEquiv.refl` 𝕜 𝕜 from $`E` onto its strong bidual. When $`a` and $`b` are
compatible with evaluation ($`b(x)(a(\ell)) = \ell(x)`), this map agrees with canonical evaluation
{name}`ContinuousLinearMap.applyₗ` 𝕜 ({name}`RingHom.id` 𝕜); swapping $`a` and $`b` via
{forward}`ContinuousLinearEquiv.bidualEquivOfDualEquiv` applied to
{name}`ContinuousLinearEquiv.symm` of $`b` and of $`a` yields the corresponding strong-bidual
equivalence on $`F` ({forward}`ContinuousLinearEquiv.trans_bidualEquivOfDualEquiv`).

## Main declarations

* {forward}`ContinuousLinearEquiv.bidualEquivOfDualEquiv`,
  {forward}`ContinuousLinearEquiv.bidualEquivOfDualEquiv_eq_trans`: strong-bidual isomorphism on
  $`E` from a dual identification: continuous $`\Bbbk`-linear equivalences $`a` from
  {name}`StrongDual` $`\Bbbk` $`E` onto $`F` and $`b` from $`E` onto {name}`StrongDual` $`\Bbbk`
  $`F`; and its factorization.
* {forward}`ContinuousLinearEquiv.bidualEquivOfDualEquiv_apply_apply`,
  {forward}`ContinuousLinearEquiv.toLinearMap_bidualEquivOfDualEquiv`: identification with canonical
  evaluation {name}`ContinuousLinearMap.applyₗ` 𝕜 ({name}`RingHom.id` 𝕜) when
  $`b(x)(a(\ell)) = \ell(x)`.
* {forward}`ContinuousLinearEquiv.trans_bidualEquivOfDualEquiv`: compatibility of $`a` composed with
  {forward}`ContinuousLinearEquiv.bidualEquivOfDualEquiv` applied to
  {name}`ContinuousLinearEquiv.symm` of $`b` and of $`a` against
  {name}`ContinuousLinearEquiv.arrowCongr` of $`b` and {name}`ContinuousLinearEquiv.refl` 𝕜 𝕜.
-/

public section

namespace ContinuousLinearEquiv

section DualReflexivity

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Given topological linear isomorphisms {lean}`a : StrongDual 𝕜 E ≃L[𝕜] F` and
{lean}`b : E ≃L[𝕜] StrongDual 𝕜 F`, constructs the topological linear isomorphism
{lean}`b.trans (a.symm.arrowCongr (.refl 𝕜 𝕜)) : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`. When
$`b(x)(a(\ell)) = \ell(x)`, this agrees with canonical evaluation
{name}`ContinuousLinearMap.applyₗ` 𝕜 ({name}`RingHom.id` 𝕜). -/
def bidualEquivOfDualEquiv (a : StrongDual 𝕜 E ≃L[𝕜] F) (b : E ≃L[𝕜] StrongDual 𝕜 F) :
    E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  b.trans (a.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜))

@[simp]
theorem bidualEquivOfDualEquiv_apply_apply (a : StrongDual 𝕜 E ≃L[𝕜] F)
    (b : E ≃L[𝕜] StrongDual 𝕜 F) (h : ∀ (x : E) (ℓ : StrongDual 𝕜 E), b x (a ℓ) = ℓ x)
    (x : E) (ℓ : StrongDual 𝕜 E) :
    bidualEquivOfDualEquiv a b x ℓ = ℓ x := by
  simpa [bidualEquivOfDualEquiv] using h x ℓ

@[simp]
theorem toLinearMap_bidualEquivOfDualEquiv
    (a : StrongDual 𝕜 E ≃L[𝕜] F)
    (b : E ≃L[𝕜] StrongDual 𝕜 F) (h : ∀ (x : E) (ℓ : StrongDual 𝕜 E), b x (a ℓ) = ℓ x) :
    letI : ContinuousSMul 𝕜 E := b.continuousSMul
    (bidualEquivOfDualEquiv a b).toLinearMap = ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) := by
  let : ContinuousSMul 𝕜 E := b.continuousSMul
  ext x ℓ
  exact bidualEquivOfDualEquiv_apply_apply a b h x ℓ

/-- {lean}`bidualEquivOfDualEquiv a b` factors as {lean}`b` followed by
{lean}`a.symm.arrowCongr (.refl 𝕜 𝕜)`. -/
theorem bidualEquivOfDualEquiv_eq_trans (a : StrongDual 𝕜 E ≃L[𝕜] F)
    (b : E ≃L[𝕜] StrongDual 𝕜 F) :
    bidualEquivOfDualEquiv a b =
      b.trans (a.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)) := by
  rw [bidualEquivOfDualEquiv]

/-- Composing {lean}`a : StrongDual 𝕜 E ≃L[𝕜] F` with {lean}`bidualEquivOfDualEquiv b.symm a.symm`
agrees with {lean}`b.arrowCongr (.refl 𝕜 𝕜)`. -/
theorem trans_bidualEquivOfDualEquiv
    (a : StrongDual 𝕜 E ≃L[𝕜] F) (b : E ≃L[𝕜] StrongDual 𝕜 F) :
    a.trans (bidualEquivOfDualEquiv b.symm a.symm) =
      b.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜) := by
  ext ℓ Ξ
  simp [bidualEquivOfDualEquiv_eq_trans]

end DualReflexivity

end ContinuousLinearEquiv
