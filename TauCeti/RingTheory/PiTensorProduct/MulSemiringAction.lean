/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The factorwise action of a product of monoids on an indexed tensor product

If for each $`i` a monoid $`G(i)` acts on an $`R`-algebra $`A(i)` by $`R`-algebra endomorphisms,
then the product monoid $`\forall i,\ G(i)` acts on $`\bigotimes[R] i, A i` factorwise, by
$`g \cdot \bigotimes_{t} a_i = \bigotimes_{t} (g(i) \cdot a_i)`. Geometrically, the fibre product of
the $`\operatorname{Spec}(A(i))` over $`\operatorname{Spec} R` carries the product of the actions.
This is the indexed analogue of
{name (scope := "TauCeti.Algebra.TensorProduct.MulSemiringAction")}`Algebra.TensorProduct.prodMulSemiringAction`,
and the action under which a finite tensor product of torsors is a torsor under the product group.

For a map $`f : \sigma \to \tau` of finite index types and a family of commutative algebras $`A` on
$`\tau`, multiplication along the fibres of $`f`, {forward}`PiTensorProduct.fiberwiseMul` $`f`, is
equivariant along the restriction $`\left(\forall j,\ G(j)\right) \to \forall i,\ G(f(i))`,
$`g \mapsto g \circ f`.

## Main definitions

* {forward}`PiTensorProduct.piMulSemiringAction`: the factorwise action of $`\forall i,\ G(i)` on
  $`\bigotimes[R] i, A i`, by $`R`-algebra endomorphisms.

## Main results

* {forward}`PiTensorProduct.piMulSemiringAction_smul_tprod`,
  {forward}`PiTensorProduct.piMulSemiringAction_smul_singleAlgHom`: the action on pure tensors and
  on the factor inclusions.
* {forward}`PiTensorProduct.fiberwiseMul_piMulSemiringAction_smul`:
  $`\operatorname{fiberwiseMul}(f)` is equivariant along $`g \mapsto g \circ f`.

## Implementation notes

The action is not a global instance, following
{name (scope := "TauCeti.Algebra.TensorProduct.MulSemiringAction")}`Algebra.TensorProduct.prodMulSemiringAction`:
when $`\forall i,\ G(i)` also acts on $`R`, Mathlib's action of scalars through $`R`
({name}`PiTensorProduct.hasSMul'`) would make the action of $`\forall i,\ G(i)` on
$`\bigotimes[R] i, A i` ambiguous.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R] {ι : Type*} (A : ι → Type*) [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)] (G : ι → Type*) [∀ i, Monoid (G i)] [∀ i, MulSemiringAction (G i) (A i)]
  [∀ i, SMulCommClass (G i) R (A i)]

/-- Monoids $`G(i)` acting on {lean}`R`-algebras $`A(i)` by {lean}`R`-algebra endomorphisms give an
action of {lean}`∀ i, G i` on {lean}`⨂[R] i, A i` by {lean}`R`-algebra endomorphisms:
$`g \cdot \bigotimes_{t} a_i = \bigotimes_{t} (g(i) \cdot a_i)`.

This is not a global instance: when {lean}`∀ i, G i` also acts on {lean}`R`, Mathlib's action of
scalars through {lean}`R` would make the action on {lean}`⨂[R] i, A i` ambiguous. -/
noncomputable abbrev piMulSemiringAction : MulSemiringAction (∀ i, G i) (⨂[R] i, A i) where
  smul g := mapAlgHom fun i ↦ MulSemiringAction.toAlgHom R (A i) (g i)
  one_smul x := DFunLike.congr_fun ((congrArg mapAlgHom <| funext fun i ↦
    AlgHom.ext (one_smul (G i))).trans (mapAlgHom_id R A)) x
  mul_smul g h x := (DFunLike.congr_fun (congrArg mapAlgHom <| funext fun i ↦
    AlgHom.ext (mul_smul (g i) (h i))) x).trans (mapAlgHom_mapAlgHom _ _ x).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

attribute [local instance] piMulSemiringAction

variable {A G}

/-- The factorwise action of {lean}`g : ∀ i, G i` is the {lean}`R`-algebra map applying $`g(i)` in
slot $`i`. -/
theorem piMulSemiringAction_smul_def (g : ∀ i, G i) (x : ⨂[R] i, A i) :
    g • x = mapAlgHom (fun i ↦ MulSemiringAction.toAlgHom R (A i) (g i)) x :=
  (rfl)

/-- The factorwise action on a pure tensor. -/
@[simp]
theorem piMulSemiringAction_smul_tprod (g : ∀ i, G i) (a : ∀ i, A i) :
    g • tprod R a = tprod R fun i ↦ g i • a i := by
  simp [piMulSemiringAction_smul_def]

/-- The factorwise action on the factor inclusion at {lean}`i` acts by {lean}`g i` in slot
{lean}`i`. It is a pre-simp lemma since {name}`singleAlgHom_apply` would otherwise unfold the factor
inclusion first. -/
@[simp↓]
theorem piMulSemiringAction_smul_singleAlgHom [DecidableEq ι] (g : ∀ i, G i) (i : ι) (a : A i) :
    g • singleAlgHom (R := R) i a = singleAlgHom i (g i • a) := by
  rw [piMulSemiringAction_smul_def, mapAlgHom_singleAlgHom, MulSemiringAction.toAlgHom_apply]

/-- The factorwise action is by {lean}`R`-linear maps. -/
instance piMulSemiringAction_smulCommClass : SMulCommClass (∀ i, G i) R (⨂[R] i, A i) where
  smul_comm g r x := by
    simp only [piMulSemiringAction_smul_def, map_smul]

section FiberwiseMul

variable {σ τ : Type*} [Fintype σ] [DecidableEq τ] {A : τ → Type*}
  [∀ j, CommSemiring (A j)] [∀ j, Algebra R (A j)] {G : τ → Type*} [∀ j, Monoid (G j)]
  [∀ j, MulSemiringAction (G j) (A j)] [∀ j, SMulCommClass (G j) R (A j)]

/-- Multiplication along the fibres of $`f : \sigma \to \tau` is equivariant along the restriction
$`g \mapsto g \circ f` from {lean}`∀ j, G j` to {lean}`∀ i, G (f i)`. -/
theorem fiberwiseMul_piMulSemiringAction_smul (f : σ → τ) (g : ∀ j, G j)
    (x : ⨂[R] i, A (f i)) :
    fiberwiseMul f ((fun i ↦ g (f i)) • x) = g • fiberwiseMul f x := by
  classical
  -- Both sides are algebra maps in `x`; compare them on the factor inclusions.
  have h := algHom_ext (R := R) (A := fun i ↦ A (f i))
    (f := (fiberwiseMul f).comp
      (mapAlgHom fun i ↦ MulSemiringAction.toAlgHom R (A (f i)) (g (f i))))
    (g := (mapAlgHom fun j ↦ MulSemiringAction.toAlgHom R (A j) (g j)).comp (fiberwiseMul f))
    fun i ↦ AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, mapAlgHom_singleAlgHom, fiberwiseMul_singleAlgHom]
  rw [piMulSemiringAction_smul_def, piMulSemiringAction_smul_def]
  exact DFunLike.congr_fun h x

end FiberwiseMul

end PiTensorProduct
