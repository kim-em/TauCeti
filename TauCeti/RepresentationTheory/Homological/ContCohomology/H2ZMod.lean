/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
public import TauCeti.Topology.Algebra.ConstMulAction.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# $`H^2(G, M)` as a {forward_lean}`ZMod n`-module

The scalars of {forward_lean}`ZMod n` act on any {forward_lean}`ZMod n`-module through integer
multiples, so they commute with every action of $`G` ({name}`TauCeti.ZMod.smulCommClass'`) and act
continuously ({name}`TauCeti.ZMod.continuousConstSMul`), and $`H^2(G, M)` is a
{forward_lean}`ZMod n`-module: the {forward_lean}`ZMod n` case of the $`R`-module structure
{name}`TauCeti.ContCohomology.H2.instModule`. The coefficients are left general, so that the
instance also covers coefficients such as the invariants $`M^N` carried by the cohomology of a
quotient group, and {forward_lean}`M = ZMod n` itself is the case that makes
$`H^2(G, \operatorname{ZMod}(n))` a {forward_lean}`ZMod n`-module, and for $`n` a prime $`p` an
$`\mathbb{F}_p`-vector space, so that {name}`Module.rank`, {name}`Module.finrank` and
{name}`Module.Finite` apply to it. For a pro-$`p` group $`G` that dimension is the relation rank of
$`G`.

The module structure is the canonical one: the {name}`Module` structures over {forward_lean}`ZMod n`
on an abelian group $`A` form a subsingleton ({name}`ZMod.instSubsingletonModule`), so it agrees
with every other way of producing one, and
scalar multiplication by a natural number is the iterated sum ({name}`Nat.cast_smul_eq_nsmul`).

## Main results

* {forward}`TauCeti.ContCohomology.zmod_smul_mk_cast`: on the class of a cocycle, a scalar
  {forward_lean}`(c : ZMod n)` acts as the {name}`ZMod.cast` $`c`-fold integer multiple of the
  cocycle, for every $`n`.
-/

public section

namespace TauCeti.ContCohomology

universe u v

variable {n : ℕ} {G : Type u} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Scalar multiplication by {lean}`c : ZMod n` on the class of a $`2`-cocycle is the class of its
{name}`ZMod.cast` $`c`-fold integer multiple: the scalar action of {lean}`ZMod n` on $`H^2(G, M)` is
computed on cocycles through the integer action, so it holds for every {lean}`n`, including
$`n = 0`. -/
theorem zmod_smul_mk_cast [Module (ZMod n) M] (c : ZMod n) (z : Z2 G M) :
    c • (z : H2 G M) = (((c.cast : ℤ) • z : Z2 G M) : H2 G M) := by
  rw [QuotientAddGroup.mk_zsmul, ← Int.cast_smul_eq_zsmul (ZMod n), ZMod.intCast_zmod_cast]

end TauCeti.ContCohomology
