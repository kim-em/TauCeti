/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Killing.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The Killing form of the pinned Dynkin-type Lie algebra

For a valid Dynkin type $`t`, {name}`TauCeti.DynkinType.lieAlgebra` applied to $`t` and the validity
proof ht is the explicit rational matrix Lie algebra obtained by applying Geck's construction to
{name}`TauCeti.DynkinType.simplyConnectedRootDatum` applied to $`t` and ht. This file proves that
its Killing form is nondegenerate.

Mathlib proves that Geck's Lie algebra has trivial solvable radical over an algebraically closed
field, hence has nondegenerate Killing form in characteristic zero. The rational carrier itself does
not satisfy the algebraic-closure hypothesis. We therefore extend scalars to
{lean}`AlgebraicClosure ℚ`, identify that scalar extension with Geck's construction over the
extended root system via {name}`TauCeti.DynkinType.lieAlgebraBaseChangeEquiv`, and descend
nondegeneracy along {lean}`ℚ → AlgebraicClosure ℚ` using
{name}`TauCeti.isKilling_of_isKilling_baseChange`.

The result is installed as an instance because the root-space and Chevalley-system APIs take
{name}`LieAlgebra.IsKilling` as a typeclass assumption. The final instance transports it to
{name}`TauCeti.DynkinType.lieAlgebraBaseChange` applied to $`t`, ht and $`K`, over every integral
domain $`K` carrying a rational algebra structure; algebraic closedness is needed only once, in the
descent argument over $`\mathbb{Q}`.

## Main declarations

* {forward}`TauCeti.DynkinType.instIsKillingLieAlgebra`: the rational pinned Dynkin-type Lie algebra
  has nondegenerate Killing form.
* {forward}`TauCeti.DynkinType.instIsKillingLieAlgebraBaseChange`: its explicit Geck realization
  after extension to any rational integral domain also has nondegenerate Killing form.

## References

* M. Geck, _On the construction of semisimple Lie algebras and Chevalley groups_,
  Proc. Amer. Math. Soc. *145* (2017), 3233--3247, Lemma 4.3.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §5.1.

-/

public section

namespace TauCeti.DynkinType

open LieAlgebra
open scoped TensorProduct

noncomputable section

variable (t : DynkinType) (ht : t.Valid)

/-- *The pinned rational Lie algebra of a valid Dynkin type has nondegenerate Killing form.* -/
instance instIsKillingLieAlgebra : IsKilling ℚ (t.lieAlgebra ht) := by
  let K := AlgebraicClosure ℚ
  let e : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ t.lieAlgebraBaseChange ht K :=
    t.lieAlgebraBaseChangeEquiv ht K
  have hradical : HasTrivialRadical K (t.lieAlgebraBaseChange ht K) := by
    rw [lieAlgebraBaseChange_def]
    infer_instance
  let _ : HasTrivialRadical K (t.lieAlgebraBaseChange ht K) := hradical
  have hbase : IsKilling K (t.lieAlgebraBaseChange ht K) := inferInstance
  let _ : IsKilling K (t.lieAlgebraBaseChange ht K) := hbase
  have hscalar : IsKilling K (K ⊗[ℚ] t.lieAlgebra ht) := e.symm.isKilling
  let _ : IsKilling K (K ⊗[ℚ] t.lieAlgebra ht) := hscalar
  exact TauCeti.isKilling_of_isKilling_baseChange ℚ K (t.lieAlgebra ht)

/-- *Every characteristic-zero scalar extension of the pinned Dynkin-type Lie algebra has
nondegenerate Killing form.* This is stated for the explicit Geck realization over {lean}`K`, rather
than for the tensor product, using {name}`TauCeti.DynkinType.lieAlgebraBaseChangeEquiv`. -/
instance instIsKillingLieAlgebraBaseChange (K : Type*) [CommRing K] [IsDomain K] [Algebra ℚ K] :
    IsKilling K (t.lieAlgebraBaseChange ht K) := by
  let e : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ t.lieAlgebraBaseChange ht K :=
    t.lieAlgebraBaseChangeEquiv ht K
  have hscalar : IsKilling K (K ⊗[ℚ] t.lieAlgebra ht) :=
    (TauCeti.isKilling_baseChange_iff ℚ K (t.lieAlgebra ht)).2
      (instIsKillingLieAlgebra t ht)
  let _ : IsKilling K (K ⊗[ℚ] t.lieAlgebra ht) := hscalar
  exact e.isKilling

end

end TauCeti.DynkinType
