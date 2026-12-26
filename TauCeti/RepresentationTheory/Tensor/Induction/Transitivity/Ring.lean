/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Induction.Transitivity.Discrete
public import TauCeti.RepresentationTheory.Tensor.Induction.Ring.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Evens's twisted multiplication and tensor-induction transitivity

Let $`V \le U \le G` be open subgroups of finite index in a topological group and let $`A` be a
discrete commutative $`R`-algebra on which $`G` acts continuously by $`R`-algebra automorphisms.
Evens's twisted multiplication $`a_1 \otimes \cdots \otimes a_l \mapsto \prod_x t(x) \bullet a(x)`
({name}`TauCeti.smoothTensorInducedMulHom`) commutes with transitivity of tensor induction:
multiplying all the factors of $`\operatorname{Ind}{\otimes}_V^G A` at once, twisted by the
composite transversal, agrees with first multiplying the factors of each inner tensor power
$`\operatorname{Ind}{\otimes}_V^U A` and then those of $`\operatorname{Ind}{\otimes}_U^G A`
({forward}`TauCeti.smoothTensorInducedTransitivityIso_hom_smoothTensorInducedMulHom`). The
representative of the coset with tower coordinates $`(a, b)` is $`s(a) t(b)`, so this is the
identity
$`\prod_{(a, b)} (s(a) t(b)) \bullet m(a, b) = \prod_a s(a) \bullet \prod_b t(b) \bullet m(a, b)`.

The inner coefficients {name}`TauCeti.smoothResSubgroupOf` of the transitivity isomorphism are $`A`
with the action of $`V` (viewed as a subgroup of $`U` via {name}`Subgroup.subgroupOf`) through
$`U`, so the inner multiplication is the twisted multiplication of the $`U`-algebra $`A`. Over
$`R = \mathbb{Z}` this supplies the coefficient normalization for transitivity of the Evens norm
with coefficients in a discrete commutative ring of characteristic two.

## References

* L. Evens, _A generalization of the transfer map in the cohomology of groups_,
  Trans. Amer. Math. Soc. *108* (1963), §6, Proposition 1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U V : Subgroup G} (hVU : V ≤ U) (s : U.LeftTransversal)
  (t : (V.subgroupOf U).LeftTransversal) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
  [U.FiniteIndex] [(V.subgroupOf U).FiniteIndex]
  (A : Type (max u v w)) [CommRing A] [Algebra R A] [TopologicalSpace A] [DiscreteTopology A]
  [MulSemiringAction G A] [SMulCommClass G R A] [ContinuousSMul R A] [ContinuousSMul G A]

/-- *Evens's twisted multiplication commutes with transitivity of tensor induction.* For
$`V \le U \le G` and a discrete commutative {lean}`R`-algebra {lean}`A` with a continuous action of
{lean}`G` by {lean}`R`-algebra automorphisms, multiplying the factors of
$`\operatorname{Ind}{\otimes}_V^G A` along the composite transversal of {lean}`s` and {lean}`t`
agrees, along the transitivity isomorphism
$`\operatorname{Ind}{\otimes}_U^G \operatorname{Ind}{\otimes}_V^U A \cong \operatorname{Ind}{\otimes}_V^G A`,
with multiplying the factors of each $`\operatorname{Ind}{\otimes}_V^U A` along {lean}`t` and then
the factors of $`\operatorname{Ind}{\otimes}_U^G A` along {lean}`s`. -/
@[reassoc]
theorem smoothTensorInducedTransitivityIso_hom_smoothTensorInducedMulHom :
    letI : V.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf V U
    (smoothTensorInducedTransitivityIso hVU s t hU hV
        ⟨ofDiscreteModule R V A, ofDiscreteModule_isSmoothDiscrete R V A⟩).hom ≫
        smoothTensorInducedMulHom.{u, v, w} V hV A (Subgroup.compositeLeftTransversal hVU s t) =
      (smoothTensorInductionFunctor R G U hU s).map
          (smoothTensorInducedMulHom.{u, v, w} (V.subgroupOf U) (U.subgroupOf_isOpen V hV) A t) ≫
        smoothTensorInducedMulHom.{u, v, w} U hU A s := by
  let : V.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf V U
  let : Fintype (G ⧸ U) := U.fintypeQuotientOfFiniteIndex
  let : Fintype (U ⧸ V.subgroupOf U) := (V.subgroupOf U).fintypeQuotientOfFiniteIndex
  let : Fintype (G ⧸ V) := V.fintypeQuotientOfFiniteIndex
  -- Finite tensor extensionality reduces the square to pure tensors of pure tensors.
  apply ObjectProperty.hom_ext
  apply TopRep.hom_ext
  apply ContIntertwiningMap.toIntertwiningMap_injective
  apply Representation.IntertwiningMap.ext
  apply PiTensorProduct.ext_sigma_tprod (R := R)
    (M := fun (_ : G ⧸ U) (_ : U ⧸ V.subgroupOf U) ↦ A)
  intro m
  let μ := smoothTensorInducedMulHom.{u, v, w} (R := R) (V.subgroupOf U)
    (U.subgroupOf_isOpen V hV) A t
  let x := fun a ↦ PiTensorProduct.tprod R (m a)
  -- The direct route flattens the tensor and multiplies along the composite transversal.
  have ht := smoothTensorInducedTransitivityIso_hom_apply_tprod hVU s t hU hV
    ⟨ofDiscreteModule R V A, ofDiscreteModule_isSmoothDiscrete R V A⟩ m
  refine (congrArg (smoothTensorInducedMulHom.{u, v, w} V hV A
    (Subgroup.compositeLeftTransversal hVU s t)).hom.hom ht).trans ?_
  refine (smoothTensorInducedMulHom_hom_hom_apply_tprod (R := R) V hV A _ _).trans ?_
  -- The iterated route multiplies inside each outer factor, then across the outer factors.
  have ho := smoothTensorInductionFunctor_map_hom_hom_apply R G U hU s μ
    (PiTensorProduct.tprod R x)
  refine Eq.trans ?_ (congrArg (smoothTensorInducedMulHom.{u, v, w} U hU A s).hom.hom ho.symm)
  have hp := PiTensorProduct.map_tprod (fun _ : G ⧸ U ↦ μ.hom.hom.toLinearMap) x
  refine Eq.trans ?_ (congrArg (smoothTensorInducedMulHom.{u, v, w} U hU A s).hom.hom hp.symm)
  refine Eq.trans ?_ (smoothTensorInducedMulHom_hom_hom_apply_tprod (R := R) U hU A s _).symm
  have hi (a : G ⧸ U) :
      μ.hom.hom (x a) = ∏ b, (V.subgroupOf U).leftTransversalRep t b • m a b :=
    smoothTensorInducedMulHom_hom_hom_apply_tprod (R := R) (V.subgroupOf U) _ A t (m a)
  -- Reindex the direct product by the tower's coset coordinates, where the composite
  -- representative of `(a, b)` is `s(a) t(b)`.
  simp only [Subgroup.leftTransversalRep_compositeLeftTransversal,
    Subgroup.compositeTransversal_apply]
  refine (Fintype.prod_equiv (Subgroup.quotientEquivProdOfLE' hVU (U.leftTransversalRep s)
    (Subgroup.leftTransversalRep_mk U s)) _ (fun q ↦ (U.leftTransversalRep s q.1 *
      ((V.subgroupOf U).leftTransversalRep t q.2 : G)) • m q.1 q.2) (fun _ ↦ rfl)).trans ?_
  refine (Fintype.prod_prod_type _).trans (Finset.prod_congr rfl fun a _ ↦ ?_)
  refine Eq.trans ?_ (congrArg (U.leftTransversalRep s a • ·) (hi a).symm)
  rw [Finset.smul_prod']
  exact Finset.prod_congr rfl fun b _ ↦ mul_smul _ _ _

end TauCeti
