/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring
public import TauCeti.RepresentationTheory.Reduction
import scripts.DocRoles

set_option doc.verso true

/-!
# The classes of reductions of $`G`-modules and the lattice defect

Let $`G` be a finite monoid, $`V` a $`G`-module (an abelian group with a distributive $`G`-action)
and $`k` a field. The reduction {name}`TauCeti.reduction` of $`k`, $`G` and $`V` is the
representation $`k \otimes_{\mathbb{Z}} V` of $`G`, an object of $`\operatorname{FDRep}(k, G)` when
$`k \otimes_{\mathbb{Z}} V` is finite-dimensional. This file compares its class in the Grothendieck
ring of $`\operatorname{FDRep}(k, G)` with the reduction class {name}`TauCeti.reductionK0` in
$`G_0(k[G])`.

In characteristic $`\mathcal{l}`, the reduction $`k \otimes_{\mathbb{Z}} V` is the reduction of
$`V / \ell V` ({name}`TauCeti.reductionK0_quotSMulTop`), and it is finite-dimensional as soon as
$`V / \ell V` is finite ({name}`TauCeti.finite_baseChange_of_finite_quotSMulTop`). The lattice
defect {name}`TauCeti.latticeDefect` of $`k`, $`G`, ℓ and $`V`, defined as
$`[k \otimes_{\mathbb{Z}} (V / \ell V)] - [k \otimes_{\mathbb{Z}} V[\ell]]`, is therefore
$`[k \otimes_{\mathbb{Z}} V] - [k \otimes_{\mathbb{Z}} V[\ell]]`
({name}`TauCeti.latticeDefect_eq_reductionK0_sub`), and the first class is that of
the reduction {name}`TauCeti.reduction` of $`k`, $`G` and $`V`
({forward}`TauCeti.latticeDefect_eq_fdRepK0RingEquiv_reduction_sub`).

## Main results

* {forward}`TauCeti.fdRepK0RingEquiv_of_reduction`: the class of the reduction is the reduction
  class {name}`TauCeti.reductionK0`.
* {forward}`TauCeti.latticeDefect_eq_fdRepK0RingEquiv_reduction_sub`: in characteristic
  $`\mathcal{l}`, the lattice defect is
  $`[k \otimes_{\mathbb{Z}} V] - [k \otimes_{\mathbb{Z}} V[\ell]]`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  §VII.3, (7.3.3).
-/

public section

namespace TauCeti

open TensorProduct
open scoped _root_.MonoidAlgebra

-- The `ℤ`-module structures on quotients and tensor products agree with the canonical one of an
-- abelian group, but not definitionally; prefer the structural ones, as the reduction
-- representations do.
attribute [local instance high] Submodule.Quotient.module TensorProduct.instModule

universe u

/-! ### Classes of reductions -/

section Class

variable {k : Type u} [Field k] (G : Type u) [Monoid G] [Finite G] (ℓ : ℕ)

/-- *The class of the reduction is the reduction class*: for a {lean}`G`-module {lean}`V` with
$`k \otimes_{\mathbb{Z}} V` finite-dimensional, the class of {lean}`TauCeti.reduction k G V` in the
Grothendieck ring of {lean}`FDRep k G` corresponds to {name}`TauCeti.reductionK0` over $`k` of the
representation on {lean}`V` under {name}`TauCeti.fdRepK0RingEquiv`. -/
theorem fdRepK0RingEquiv_of_reduction (V : Type u) [AddCommGroup V] [DistribMulAction G V]
    [Module.Finite k (k ⊗[ℤ] V)] :
    fdRepK0RingEquiv k G (ExactK0.of (reduction k G V)) =
      reductionK0 k (Representation.ofDistribMulAction ℤ G V) := by
  rw [fdRepK0RingEquiv_of, reductionK0_def]
  -- `(reduction k G V).ρ` is `Representation.baseChange k (ofDistribMulAction ℤ G V)` by
  -- definition (`TauCeti.reduction_ρ_hom_hom`)
  rfl

/-- *The lattice defect is $`[k \otimes_{\mathbb{Z}} V] - [k \otimes_{\mathbb{Z}} V[\ell]]`* in
characteristic {lean}`ℓ`, with $`[k \otimes_{\mathbb{Z}} V]` the class of the reduction
{name}`TauCeti.reduction` of $`k`, $`G` and $`V`, which is finite-dimensional
({name}`TauCeti.finite_baseChange_of_finite_quotSMulTop`), transported from the Grothendieck ring of
{lean}`FDRep k G` along {name}`TauCeti.fdRepK0RingEquiv`. The equality holds in $`G_0(k[G])`; this
is {name}`TauCeti.latticeDefect_eq_reductionK0_sub` with the class of $`k \otimes_{\mathbb{Z}} V`
read off from {name}`FDRep`. -/
theorem latticeDefect_eq_fdRepK0RingEquiv_reduction_sub [CharP k ℓ] (V : Type u) [AddCommGroup V]
    [DistribMulAction G V] [Finite (QuotSMulTop (ℓ : ℤ) V)]
    [Finite (Submodule.torsionBy ℤ V ℓ)] :
    haveI := finite_baseChange_of_finite_quotSMulTop k ℓ V
    haveI := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ V ℓ)
    latticeDefect k G ℓ V = fdRepK0RingEquiv k G (ExactK0.of (reduction k G V)) -
      reductionK0 k ((Representation.ofDistribMulAction ℤ G V).torsionBy ℓ) := by
  rw [latticeDefect_eq_reductionK0_sub, fdRepK0RingEquiv_of_reduction]

end Class

end TauCeti
