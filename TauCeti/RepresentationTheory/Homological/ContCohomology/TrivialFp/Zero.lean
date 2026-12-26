/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp
import scripts.DocRoles

set_option doc.verso true

/-!
# Zeroth continuous cohomology with trivial {forward_lean}`ZMod p` coefficients

The canonical identification
{forward (full := TauCeti.cohomFpZeroLinearEquiv)}`cohomFpZeroLinearEquiv` sends zeroth continuous
cohomology to the underlying coefficient value in {forward_lean}`ZMod p`. In particular, the
cohomology module is finite over {forward_lean}`ZMod p`; when $`p` is prime, it is a
finite-dimensional vector space over $`\mathbb{F}_p`, of dimension one
({forward (full := TauCeti.finrank_cohomFp_zero)}`finrank_cohomFp_zero`).

This identification specializes Mathlib's {name}`ContinuousCohomology.zeroIso`, composed with
{name}`LinearEquiv.ofTop` for the trivial action and {forward_lean (ns := TauCeti)}`trivialFpEquiv`
for the coefficient value.
-/

public section

namespace TauCeti

universe u

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Zeroth continuous cohomology with trivial coefficients is canonically {lean}`ZMod p`. -/
noncomputable def cohomFpZeroLinearEquiv : cohomFp p G 0 ≃ₗ[ZMod p] ZMod p :=
  (_root_.ContinuousCohomology.zeroIso (trivialFp p G)).toContinuousLinearEquiv.toLinearEquiv
    |>.trans ((LinearEquiv.ofTop (trivialFp p G).ρ.invariants (Submodule.eq_top_iff'.2 fun x g ↦
      trivialFp_ρ_apply_apply p G g x)).trans (trivialFpEquiv p G))

/-- The canonical identification reads the coefficient value of the invariant representing
the cohomology class. -/
@[simp]
theorem cohomFpZeroLinearEquiv_apply (x : cohomFp p G 0) :
    cohomFpZeroLinearEquiv p G x = trivialFpEquiv p G
      ((_root_.ContinuousCohomology.zeroIso (trivialFp p G)).hom x).val :=
  (rfl)

/-- Zeroth continuous cohomology with trivial coefficients is finite as a {lean}`ZMod p`-module. -/
instance : Module.Finite (ZMod p) (cohomFp p G 0) :=
  Module.Finite.equiv (cohomFpZeroLinearEquiv p G).symm

/-- Zeroth continuous cohomology with trivial {lean}`ZMod p` coefficients has dimension one. -/
@[simp]
theorem finrank_cohomFp_zero : Module.finrank (ZMod p) (cohomFp p G 0) = 1 :=
  (cohomFpZeroLinearEquiv p G).finrank_eq.trans (CommSemiring.finrank_self (ZMod p))

end TauCeti
