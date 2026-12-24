/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite
import scripts.DocRoles

set_option doc.verso true

/-!
# Components of the Galois group as a limit of finite Galois groups

Mathlib identifies the Galois group of a Galois extension $`K/k`, with its Krull topology, with the
limit $`\lim_L \operatorname{Gal}(L/k)` of the finite Galois groups over the finite Galois
intermediate fields $`L` ({name}`InfiniteGalois.continuousMulEquivToLimit`). This file records that
the component at $`L` of the image of $`\sigma` is the restriction of $`\sigma` to $`L`, so that
components can be computed by rewriting.

## Main results

* {forward}`InfiniteGalois.proj_algEquivToLimit`: the component at $`L` of
  $`\operatorname{algEquivToLimit}(k, K, \sigma)` is the restriction of $`\sigma` to $`L`.
* {forward}`InfiniteGalois.continuousMulEquivToLimit_apply`:
  {forward_lean (ns := InfiniteGalois)}`continuousMulEquivToLimit` is
  {forward_lean (ns := InfiniteGalois)}`algEquivToLimit` as a function.
* {forward}`InfiniteGalois.locallyCompactSpace_algEquiv`: the Galois group of a Galois extension is
  locally compact.
* {forward}`IntermediateField.compactSpace_fixingSubgroup`: in a Galois extension, the subgroup
  fixing an intermediate field is compact.
-/

public section

namespace InfiniteGalois

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The component at {lean}`L` of the point of $`\lim_L \operatorname{Gal}(L/k)` attached to
{lean}`σ` is the restriction of {lean}`σ` to {lean}`L`. -/
theorem proj_algEquivToLimit (σ : Gal(K/k)) (L : FiniteGaloisIntermediateField k K) :
    proj L (algEquivToLimit k K σ) = AlgEquiv.restrictNormalHom L σ :=
  (rfl)

/-- The isomorphism {lean}`continuousMulEquivToLimit k K` is {lean}`algEquivToLimit k K` as a
function. -/
theorem continuousMulEquivToLimit_apply [IsGalois k K] (σ : Gal(K/k)) :
    continuousMulEquivToLimit k K σ = algEquivToLimit k K σ :=
  (rfl)

/-- The Galois group of a Galois extension is locally compact, being a compact Hausdorff group. -/
instance locallyCompactSpace_algEquiv [IsGalois k K] : LocallyCompactSpace Gal(K/k) :=
  -- `krullTopology_t2` is a theorem, not an instance
  have : T2Space Gal(K/k) := krullTopology_t2
  inferInstance

end InfiniteGalois

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- In a Galois extension $`K/k`, possibly infinite, the subgroup of $`\operatorname{Gal}(K/k)`
fixing an intermediate field is compact, being a closed subgroup of the compact group
$`\operatorname{Gal}(K/k)`. -/
instance compactSpace_fixingSubgroup [IsGalois k K] (M : IntermediateField k K) :
    CompactSpace M.fixingSubgroup :=
  isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed M).isCompact

end IntermediateField
