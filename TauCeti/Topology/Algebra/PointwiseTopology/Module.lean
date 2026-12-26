/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive homomorphisms with the topology of pointwise convergence as a topological module

For an additive group $`M` and a topological additive group $`N`, the additive homomorphisms
{lean}`fun (M N : Type) [AddCommGroup M] [AddCommGroup N] => M →+ N` with the topology of pointwise
convergence ({name}`TauCeti.PointwiseTopology.addTopology`) form a topological additive group, and a
topological module over every ring $`R` acting continuously on $`N`. A basis $`b` of $`M` as a
$`\mathbb{Z}`-module identifies {lean}`fun (M N : Type) [AddCommGroup M] [AddCommGroup N] => M →+ N`
with the product $`\iota \to N` by evaluation at the basis vectors, and this identification is both
$`R`-linear and a homeomorphism ({forward}`Module.Basis.addMonoidHomEquivFunL`). For $`M` free of
finite rank, {lean}`fun (M N : Type) [AddCommGroup M] [AddCommGroup N] => M →+ N` is therefore a
finite product of copies of $`N`: it is locally compact when $`N` is.

The main example is the space $`\Lambda \to_{+} \mathbb{C}` of central charges on a lattice
$`\Lambda \cong \mathbb{Z}^r`, which evaluation at a basis identifies, $`\mathbb{C}`-linearly and
homeomorphically, with $`\mathbb{C}^r`. Its real-linear extension $`W \mapsto W_{\mathbb{R}}`, an
$`\mathbb{R}`-linear map from $`\mathbb{R} \otimes_{\mathbb{Z}} \Lambda` to $`\mathbb{C}`, is
continuous for the topology of pointwise convergence on the target
({forward}`TauCeti.continuous_coe_toIntLinearMap_liftBaseChange`).

## Main definitions

* {forward}`Module.Basis.addMonoidHomEquivFunL`: evaluation at a $`\mathbb{Z}`-basis of $`M` as an
  $`R`-linear homeomorphism from the additive homomorphisms from $`M` to $`N` onto the families
  $`\iota \to N`.

## Main results

* {forward}`TauCeti.PointwiseTopology.instIsTopologicalAddGroupAddMonoidHom` and
  {forward}`TauCeti.PointwiseTopology.instContinuousSMulAddMonoidHom`:
  {lean}`fun (M N : Type) [AddCommGroup M] [AddCommGroup N] => M →+ N` is a topological module.
* {forward}`TauCeti.PointwiseTopology.instLocallyCompactSpaceAddMonoidHom`: for $`M` free of finite
  rank and $`N` locally compact,
  {lean}`fun (M N : Type) [AddCommGroup M] [AddCommGroup N] => M →+ N` is locally compact.
* {forward}`TauCeti.continuous_coe_toIntLinearMap_liftBaseChange`: the extension of scalars
  {lean}`fun (M N A : Type) [AddCommGroup M] [AddCommGroup N] [CommRing A] [Module A N] (W : M →+ N) => W.toIntLinearMap.liftBaseChange A`
  is continuous for pointwise convergence.
-/

public section

open Topology
open scoped TauCeti.PointwiseTopology TensorProduct

namespace TauCeti.PointwiseTopology

variable {M N R : Type*}

instance instContinuousAddAddMonoidHom [AddZeroClass M] [AddCommMonoid N] [TopologicalSpace N]
    [ContinuousAdd N] : ContinuousAdd (M →+ N) :=
  isEmbedding_coeFn_addMonoidHom.isInducing.continuousAdd (AddMonoidHom.coeFn M N)

instance instIsTopologicalAddGroupAddMonoidHom [AddZeroClass M] [AddCommGroup N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] : IsTopologicalAddGroup (M →+ N) :=
  isEmbedding_coeFn_addMonoidHom.isInducing.isTopologicalAddGroup (AddMonoidHom.coeFn M N)

instance instContinuousConstSMulAddMonoidHom [AddZeroClass M] [AddCommMonoid N]
    [TopologicalSpace N] [Monoid R] [DistribMulAction R N] [ContinuousConstSMul R N] :
    ContinuousConstSMul R (M →+ N) where
  continuous_const_smul c :=
    continuous_iff_addMonoidHom.2 fun x ↦ (continuous_eval_addMonoidHom x).const_smul c

instance instContinuousSMulAddMonoidHom [AddZeroClass M] [AddCommMonoid N] [TopologicalSpace N]
    [Monoid R] [TopologicalSpace R] [DistribMulAction R N] [ContinuousSMul R N] :
    ContinuousSMul R (M →+ N) where
  continuous_smul :=
    continuous_iff_addMonoidHom.2 fun x ↦
      continuous_fst.smul ((continuous_eval_addMonoidHom x).comp continuous_snd)

end TauCeti.PointwiseTopology

namespace Module.Basis

variable {ι M N : Type*} (R : Type*) [AddCommGroup M] [AddCommGroup N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [Semiring R] [Module R N]

/-- *Evaluation at a basis.* A basis {lean}`b` of the $`\mathbb{Z}`-module {lean}`M` identifies the
additive homomorphisms {lean}`M →+ N` with the families $`\iota \to N`, by
{lean}`fun W : M →+ N => fun i => W (b i)`. This identification is {lean}`R`-linear for every ring
{lean}`R` acting on {lean}`N`, and a homeomorphism for the topology of pointwise convergence on
{lean}`M →+ N` and the product topology on $`\iota \to N`. -/
noncomputable def addMonoidHomEquivFunL (b : Basis ι ℤ M) : (M →+ N) ≃L[R] (ι → N) where
  toLinearEquiv := (addMonoidHomLequivInt R).trans (b.constr R).symm
  continuous_toFun :=
    continuous_pi fun i ↦ TauCeti.PointwiseTopology.continuous_eval_addMonoidHom (b i)
  continuous_invFun := TauCeti.PointwiseTopology.continuous_iff_addMonoidHom.2 fun x ↦ by
    simp only [LinearEquiv.invFun_eq_symm, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      addMonoidHomLequivInt_symm_apply, LinearMap.toAddMonoidHom_coe, b.constr_apply,
      Finsupp.sum]
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).zsmul _

@[simp]
theorem addMonoidHomEquivFunL_apply (b : Basis ι ℤ M) (W : M →+ N) (i : ι) :
    b.addMonoidHomEquivFunL R W i = W (b i) :=
  (rfl)

@[simp]
theorem addMonoidHomEquivFunL_symm_apply_self (b : Basis ι ℤ M) (f : ι → N) (i : ι) :
    (b.addMonoidHomEquivFunL R).symm f (b i) = f i :=
  b.constr_basis R f i

end Module.Basis

namespace TauCeti.PointwiseTopology

variable {M N : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [AddCommGroup N]
  [TopologicalSpace N] [IsTopologicalAddGroup N]

/-- For {lean}`M` free of finite rank, {lean}`M →+ N` is homeomorphic to a finite power of
{lean}`N`, so it is locally compact when {lean}`N` is. -/
instance instLocallyCompactSpaceAddMonoidHom [LocallyCompactSpace N] :
    LocallyCompactSpace (M →+ N) :=
  ((Module.Free.chooseBasis ℤ M).addMonoidHomEquivFunL ℤ).toHomeomorph.isClosedEmbedding
    |>.locallyCompactSpace

end TauCeti.PointwiseTopology

namespace TauCeti

variable {M N : Type*} (A : Type*) [AddCommGroup M] [AddCommGroup N] [TopologicalSpace N]
  [ContinuousAdd N] [CommRing A] [Module A N] [ContinuousConstSMul A N]

/-- The extension of scalars $`W \mapsto W_A`, from {lean}`M →+ N` to {lean}`A`-linear maps
{lean}`A ⊗[ℤ] M →ₗ[A] N`, is continuous at each point of $`A \otimes_{\mathbb{Z}} M`. -/
@[fun_prop]
theorem continuous_toIntLinearMap_liftBaseChange_apply (x : A ⊗[ℤ] M) :
    Continuous fun W : M →+ N ↦ W.toIntLinearMap.liftBaseChange A x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    simp only [LinearMap.liftBaseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
    exact (TauCeti.PointwiseTopology.continuous_eval_addMonoidHom m).const_smul a
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

/-- The extension of scalars $`W \mapsto W_A`, from {lean}`M →+ N` to {lean}`A`-linear maps
{lean}`A ⊗[ℤ] M →ₗ[A] N`, is continuous for the topology of pointwise convergence on
{lean}`A ⊗[ℤ] M →ₗ[A] N`, the topology induced from the product topology on
$`A \otimes_{\mathbb{Z}} M \to N`. -/
theorem continuous_coe_toIntLinearMap_liftBaseChange :
    Continuous fun W : M →+ N ↦ ⇑(W.toIntLinearMap.liftBaseChange A) :=
  continuous_pi (continuous_toIntLinearMap_liftBaseChange_apply A)

end TauCeti
