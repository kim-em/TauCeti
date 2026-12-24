/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
import scripts.DocRoles

set_option doc.verso true

/-!
# The right action on the trivial principal bundle

On the trivial principal $`G`-bundle {forward_lean}`Bundle.Trivial B G` over a space $`B`, the unit
section {name}`TauCeti.ManifoldTotalSpace.unitSection` and the fibre coordinate
{name}`TauCeti.ManifoldTotalSpace.trivialFiberCoord` are defined at the fibre-bundle layer in
{module}`TauCeti.Geometry.Manifold.FiberBundle.Basic`. Every point $`x` of
{forward_lean}`Bundle.Trivial B G` is the right translate
$`op(\operatorname{trivialFiberCoord}(B, G, x)) \cdot \operatorname{unitSection}(B, G, \operatorname{proj}(x))`
({forward}`TauCeti.PrincipalBundle.op_trivialFiberCoord_smul_unitSection`).

Connection forms and gauge transformations on {forward_lean}`Bundle.Trivial B G` are built on top of
this layer in {module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial`
and {module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial`.
-/

public section

noncomputable section

open Bundle MulOpposite
open TauCeti.ManifoldTotalSpace
  (homeomorph_proj_trivialFiberCoord proj trivialFiberCoord unitSection unitSection_def)

namespace TauCeti.PrincipalBundle

section Basic

variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G]

/-- Every point of {lean}`Bundle.Trivial B G` is the right translate of the unit section at its base
point by its fibre coordinate. -/
theorem op_trivialFiberCoord_smul_unitSection [Monoid G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    op (trivialFiberCoord B G x) • unitSection B G (proj G (Bundle.Trivial B G) x) = x := by
  rw [unitSection_def, ManifoldTotalSpace.smul_homeomorph, op_smul_eq_mul, one_mul]
  exact homeomorph_proj_trivialFiberCoord x

/-- The fibre coordinate $`(b, g) \mapsto g` of the trivial bundle $`B \times G` turns the right
action into right multiplication. -/
@[simp]
theorem trivialFiberCoord_op_smul [Monoid G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (g : G) :
    trivialFiberCoord B G (op g • x) = trivialFiberCoord B G x * g := by
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.trivialFiberCoord_homeomorph,
    ManifoldTotalSpace.trivialFiberCoord_homeomorph]
  exact op_smul_eq_mul g p.snd

end Basic

end TauCeti.PrincipalBundle
