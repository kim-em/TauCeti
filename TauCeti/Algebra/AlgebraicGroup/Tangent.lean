/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.KrullDimension
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Map
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality

set_option doc.verso true

/-!
# The tangent space at the identity

Aggregator for the tangent-level theory: the counit-valued derivations
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Basic`), the points valued in the counit algebra
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints`), their description by the cotangent
space ({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent`), finiteness at an identity of
finite type ({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType`), tangent dimensions and
their invariance under coefficient-field extension
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension`), the Krull-dimension bound and
regularity criterion at the identity
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.KrullDimension`), functoriality in the bialgebra
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap`,
{module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Map`) and coefficient algebra
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality`), and the adjoint action of the points
({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint`), including equivariance of the
differential ({module}`TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance`). The Lie-algebra
structure lives in the
{module -checked}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie` aggregator.
-/
