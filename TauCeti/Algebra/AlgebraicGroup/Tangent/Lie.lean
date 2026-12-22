/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map

set_option doc.verso true

/-!
# The Lie algebra of the tangent space

Directory aggregator: importing this module provides the Lie algebra structure on counit-valued
derivations ({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic`), the differential as a Lie
algebra morphism ({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map`), and the compatibility
of the adjoint action with the bracket
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Basic` and
{module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent`), the cotangent-dual model
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent`), change of coefficient algebra
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Naturality`), base change of the coordinate
algebra with invariance of Lie dimension
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange`), and the identification of the
infinitesimal adjoint action with the Lie bracket
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Infinitesimal`).
-/
