/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar actions on a factor of a product

Mathlib's instance {name}`Prod.continuousConstSMul` makes the diagonal action on $`X \times Y`
continuous in the point when the actions on $`X` and $`Y` are. This file records the converse for a
factor: if the diagonal action on $`X \times Y` is by continuous maps and $`Y` is nonempty, then so
is the action on $`X`, since $`x \mapsto m \cdot x` is the first component of
$`x \mapsto m \cdot (x, y)`.

## Main results

* {forward}`TauCeti.continuousConstSMul_of_prod_fst`: an action whose diagonal action on
  $`X \times Y` is by continuous maps acts on $`X` by continuous maps, for nonempty $`Y`.
-/

public section

namespace TauCeti

/-- *A factor of a product with continuous scalars has continuous scalars.* If the diagonal action
of {lean}`M` on $`X \times Y` is by continuous maps and {lean}`Y` is nonempty, then {lean}`M` acts
on {lean}`X` by continuous maps. -/
theorem continuousConstSMul_of_prod_fst {M X Y : Type*} [SMul M X] [SMul M Y] [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty Y] [ContinuousConstSMul M (X × Y)] :
    ContinuousConstSMul M X := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  refine ⟨fun m ↦ ?_⟩
  -- `m • x` is the first component of `m • (x, y)`.
  have h : Continuous fun x : X ↦ (m • (x, y)).1 :=
    continuous_fst.comp ((continuous_const_smul m).comp (Continuous.prodMk_left y))
  simpa only [Prod.smul_fst] using h

end TauCeti
