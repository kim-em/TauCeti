/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary actions on the two models of $`CP^n`

The unitary group $`U(n + 1)` acts on the sphere-quotient model
{forward_lean}`TauCeti.ComplexProjectiveSpace n` by $`A \cdot [x] = [A x]`
({name}`TauCeti.ComplexProjectiveSpace.smul_mk`), and on the projectivization
$`\mathbb{P}_{\mathbb{C}}(\operatorname{Fin}(n + 1) \to \mathbb{C})` through the general linear
group, by $`A \cdot [v] = [A v]` for the linear automorphism
of $`\mathbb{C}^{n+1}` given by {name}`Matrix.UnitaryGroup.toGL` applied to $`A`. The homeomorphism
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` between the two models intertwines
these actions ({forward}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_smul`,
{forward}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_symm_toGL_smul`): both send the
class of a vector to the class of its image under the matrix, the action of
{name}`Matrix.UnitaryGroup.toGL` of $`A` on vectors being matrix multiplication
({name}`Matrix.UnitaryGroup.toGL_smul`, from
{module}`TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic`).
-/

public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-- *The identification of the two models of $`CP^n` is $`U(n + 1)`-equivariant*: it sends
$`A \cdot [x]` to the line $`A \cdot [x]`, the matrix {lean}`A` acting on the projectivization
through the linear automorphism {lean}`Matrix.UnitaryGroup.toGL A`. -/
theorem homeomorphProjectivization_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (p : ComplexProjectiveSpace n) :
    homeomorphProjectivization n (A • p) =
      UnitaryGroup.toGL A • homeomorphProjectivization n p := by
  induction p using ComplexProjectiveSpace.inductionOn with | h x => ?_
  rw [smul_mk, homeomorphProjectivization_mk, homeomorphProjectivization_mk,
    Projectivization.smul_mk]
  congr 1
  rw [LinearIsometryEquiv.coe_smul_unitSphere, UnitaryGroup.toLinearIsometryEquiv_apply,
    WithLp.ofLp_toLp, UnitaryGroup.toGL_smul]

/-- The inverse identification
$`\mathbb{P}_{\mathbb{C}}(\operatorname{Fin}(n + 1) \to \mathbb{C}) \simeq_{t} CP^n` is
$`U(n + 1)`-equivariant. -/
theorem homeomorphProjectivization_symm_toGL_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (q : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (homeomorphProjectivization n).symm (UnitaryGroup.toGL A • q) =
      A • (homeomorphProjectivization n).symm q := by
  rw [Homeomorph.symm_apply_eq, homeomorphProjectivization_smul, Homeomorph.apply_symm_apply]

end ComplexProjectiveSpace

end TauCeti
