/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Map
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Opposite
public import TauCeti.CategoryTheory.AInfinity.SingleObj
public import TauCeti.CategoryTheory.Graded.Opposite
import scripts.DocRoles

set_option doc.verso true

/-!
# The opposite of an A-infinity category

The *opposite* of an $`A_\infty` category $`\mathcal{C}` on a graded linear quiver $`C` is the
$`A_\infty` category on the opposite quiver $`C^{\mathrm{op}}`, whose morphisms
$`op X \longrightarrow op Y` are the morphisms $`Y \longrightarrow X` of $`\mathcal{C}`, and whose
operations read their inputs in the reverse order. On a composable string of homogeneous morphisms
of degrees $`d_0, \ldots, d_{n-1}` of $`C^{\mathrm{op}}`,

$`m_n^{\mathrm{op}}(x_0, \ldots, x_{n-1}) = (-1)^{\sum_{i < j} d_i d_j + \binom{n-1}{2}} \cdot m_n(x_{n-1}, \ldots, x_0)`,

the right-hand side being an operation of $`\mathcal{C}` on the reversed string, which is composable
in $`C`. In particular $`m_1^{\mathrm{op}} = m_1`, and the composition of the opposite is the
composition of $`\mathcal{C}` in the reverse order with the Koszul sign: for
$`f : X \longrightarrow Y` of degree $`p` and $`g : Y \longrightarrow Z` of degree $`q` in
$`\mathcal{C}`, read as morphisms $`op Y \longrightarrow op X` and $`op Z \longrightarrow op Y` of
the opposite, $`f \circ^{\mathrm{op}} g = (-1)^{p q} \cdot (g \circ f)`, the same sign as for the
opposite of a DG category
({name (scope := "TauCeti.CategoryTheory.DG.Opposite.Basic")}`TauCeti.dgComp_op`).

The construction is the opposite {name}`TauCeti.AInfinityAlgebra.op` of the total $`A_\infty`
algebra of $`\mathcal{C}`, transported to the total module of morphisms of $`C^{\mathrm{op}}` along
{name}`TauCeti.GradedLinearQuiver.opTotalHomEquiv`. The Stasheff identities are those of the
opposite algebra, and the opposite operations are path-compatible on $`C^{\mathrm{op}}` because on
homogeneous inputs they are, up to sign, the operations of $`\mathcal{C}` with their inputs reversed
({name}`TauCeti.GradedLinearQuiver.IsPathCompatible.reverse`).

## Main definitions

* {forward}`TauCeti.AInfinityCategory.op`: the opposite of an $`A_\infty` category.

## Main results

* {forward}`TauCeti.AInfinityCategory.op_m_apply`: the operations of the opposite on homogeneous
  morphisms are the reversed operations of $`\mathcal{C}`, with the opposite sign.
* {forward}`TauCeti.AInfinityCategory.coe_pathOperation_op_apply`: the operation of the opposite on
  a composable string is the operation of $`\mathcal{C}` on the reversed string, with the opposite
  sign.
* {forward}`TauCeti.AInfinityCategory.homDifferential_op`: the opposite has the same differential.
* {forward}`TauCeti.AInfinityCategory.comp_op`: composition in the opposite is the Koszul-signed
  composition of $`\mathcal{C}` in the reverse order.
* {forward}`TauCeti.AInfinitySingleObj.coe_pathOperation_op_aInfinityCategory_apply`: the opposite
  of the one-object $`A_\infty` category of an $`A_\infty` algebra has the operations of the
  opposite algebra.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Sections 3.1 and 7.1.
* E. Getzler and J. D. S. Jones, _A-infinity algebras and the cyclic bar complex_, Sections 1--2,
  for the Koszul sign convention.
-/

public section

open Opposite

namespace TauCeti

universe u v w

open GradedLinearQuiver

namespace AInfinityCategory

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  (𝒞 : AInfinityCategory R C)

/-- The operations of the opposite on homogeneous inputs, before the opposite is assembled. -/
private theorem opMap_m_apply {n : ℕ} (d : ℕ → ℤ) (x : Fin n → TotalHom R Cᵒᵖ)
    (hx : ∀ i : Fin n, x i ∈ (totalGrading R Cᵒᵖ).piece (d i)) :
    (𝒞.op.map (opTotalHomEquiv R C)).m n x =
      negOnePowCast R (AInfinity.opExp n d) • reverseOperation (𝒞.m n) x := by
  rw [AInfinityAlgebra.map_m_apply, AInfinityAlgebra.op_m_apply _ d _ fun i ↦ ?_,
    reverseOperation_apply, map_smul]
  rw [𝒞.grading_eq, ← opTotalHomEquiv_mem_totalGrading_piece_iff, LinearEquiv.apply_symm_apply]
  exact hx i

/-- The *opposite* of an $`A_\infty` category: the $`A_\infty` category on the opposite quiver
$`C^{\mathrm{op}}` whose operation of arity $`n` on homogeneous inputs of degrees $`d` is
$`(-1)^{\operatorname{opExp}(n, d)}` times the operation of {lean}`𝒞` on the reversed inputs. It is
the opposite of the total $`A_\infty` algebra of {lean}`𝒞`, transported to the total module of
morphisms of $`C^{\mathrm{op}}`. -/
noncomputable def op : AInfinityCategory R Cᵒᵖ where
  __ := 𝒞.toAInfinityAlgebra.op.map (opTotalHomEquiv R C)
  grading_eq := by
    rw [AInfinityAlgebra.map_grading, AInfinityAlgebra.op_grading, 𝒞.grading_eq,
      totalGrading_map_opTotalHomEquiv]
  isPathCompatible_m_of_pos n _ := by
    have hr := (𝒞.isPathCompatible_m n).reverse
    refine isPathCompatible_of_homogeneous (fun X x d hx ↦ ?_) fun s t x d hx i j hij hne ↦ ?_
    · rw [𝒞.opMap_m_apply (fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) _ fun i ↦ by simpa using hx i]
      exact Submodule.smul_mem _ _ (hr.mem_range_homInclusion X x)
    · rw [𝒞.opMap_m_apply (fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) _ fun i ↦ by simpa using hx i,
        hr.eq_zero_of_ne s t x i j hij hne, smul_zero]

/-- The total $`A_\infty` algebra of the opposite is the opposite of the total $`A_\infty` algebra,
transported to the total module of morphisms of the opposite quiver. -/
theorem toAInfinityAlgebra_op :
    𝒞.op.toAInfinityAlgebra = 𝒞.toAInfinityAlgebra.op.map (opTotalHomEquiv R C) :=
  (rfl)

/-- *The operations of the opposite* on homogeneous morphisms of degrees {lean}`d`: the operation of
{lean}`𝒞` on the reversed inputs, with the sign $`(-1)^{\operatorname{opExp}(n, d)}`. -/
theorem op_m_apply {n : ℕ} (d : ℕ → ℤ) (x : Fin n → TotalHom R Cᵒᵖ)
    (hx : ∀ i : Fin n, x i ∈ (totalGrading R Cᵒᵖ).piece (d i)) :
    𝒞.op.m n x = negOnePowCast R (AInfinity.opExp n d) •
      opTotalHomEquiv R C (𝒞.m n fun i ↦ (opTotalHomEquiv R C).symm (x i.rev)) := by
  rw [← reverseOperation_apply]
  exact 𝒞.opMap_m_apply d x hx

/-- *The operation of the opposite on a composable string* of homogeneous morphisms of degrees
{lean}`d` of $`C^{\mathrm{op}}` is the operation of {lean}`𝒞` on the reversed string, with the sign
$`(-1)^{\operatorname{opExp}(n, d)}`. The $`i`-th input of the reversed string is written with the
objects at {name}`Fin.rev` applied twice to $`i` (that is, $`i.rev.rev`) rather than $`i`, since
{lean}`x` applied to {name}`Fin.rev` of $`i` (that is, $`x (i.rev)`) lives in the hom module between
those objects. -/
theorem coe_pathOperation_op_apply {n : ℕ} (X : Fin (n + 1) → Cᵒᵖ) (d : Fin n → ℤ)
    (x : ∀ i, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    (𝒞.op.pathOperation X d x : homModule (R := R) (X 0) (X (Fin.last n))) =
      negOnePowCast R (AInfinity.opExp n fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) •
        homProjection (unop (X (Fin.last n))) (unop (X 0))
          (𝒞.m n fun i ↦
            homInclusion (unop (X i.rev.rev.succ)) (unop (X i.rev.rev.castSucc)) (x i.rev).val)
                := by
  rw [coe_pathOperation_apply, 𝒞.op_m_apply (fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) _
    fun i ↦ by simp, map_smul, homProjection_opTotalHomEquiv]
  simp only [opTotalHomEquiv_symm_homInclusion]

/-- *The opposite has the same differential*: the differential of $`op Y \longrightarrow op X` is
the differential of $`X \longrightarrow Y`. -/
@[simp]
theorem homDifferential_op (X Y : C) (f : homModule (R := R) X Y) :
    𝒞.op.homDifferential (Opposite.op Y) (Opposite.op X) f = 𝒞.homDifferential X Y f := by
  rw [homDifferential_apply, homDifferential_apply, toAInfinityAlgebra_op,
    AInfinityAlgebra.map_m_apply, AInfinityAlgebra.op_m_one, homProjection_opTotalHomEquiv]
  congr 2
  funext i
  fin_cases i
  exact opTotalHomEquiv_symm_homInclusion _ _ f

/-- *Composition in the opposite* is the composition of {lean}`𝒞` in the reverse order, with the
Koszul sign: for $`f : X \longrightarrow Y` of degree {lean}`p` and $`g : Y \longrightarrow Z` of
degree {lean}`q`, read as morphisms $`op Y \longrightarrow op X` and $`op Z \longrightarrow op Y`,
their composite $`op Z \longrightarrow op X` is $`(-1)^{p \cdot q} \cdot g \circ f`. -/
theorem comp_op {X Y Z : C} {p q : ℤ} {f : homModule (R := R) X Y} {g : homModule (R := R) Y Z}
    (hf : f ∈ (grading (R := R) X Y).piece p) (hg : g ∈ (grading (R := R) Y Z).piece q) :
    𝒞.op.comp (Opposite.op Z) (Opposite.op Y) (Opposite.op X) f g =
      negOnePowCast R (p * q) • 𝒞.comp X Y Z g f := by
  have e : (fun i ↦ (opTotalHomEquiv R C).symm
      (![homInclusion (R := R) (Opposite.op Y) (Opposite.op X) f,
        homInclusion (Opposite.op Z) (Opposite.op Y) g] i)) =
      ![homInclusion X Y f, homInclusion Y Z g] := by
    funext i
    fin_cases i <;> exact opTotalHomEquiv_symm_homInclusion _ _ _
  rw [comp_apply, comp_apply, toAInfinityAlgebra_op, AInfinityAlgebra.map_m_apply, e,
    AInfinityAlgebra.op_m_two_apply _
      (by rwa [𝒞.grading_eq, homInclusion_mem_totalGrading_piece_iff])
      (by rwa [𝒞.grading_eq, homInclusion_mem_totalGrading_piece_iff]),
    map_smul, map_smul, homProjection_opTotalHomEquiv]

end AInfinityCategory

namespace AInfinitySingleObj

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  (𝒜 : AInfinityAlgebra R A)

/-- *The opposite of the one-object $`A_\infty` category of an $`A_\infty` algebra has the
operations of the opposite algebra.* -/
@[simp]
theorem coe_pathOperation_op_aInfinityCategory_apply {n : ℕ}
    (X : Fin (n + 1) → (AInfinitySingleObj 𝒜)ᵒᵖ) (d : Fin n → ℤ)
    (x : ∀ i, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    ((aInfinityCategory 𝒜).op.pathOperation X d x : A) = 𝒜.op.m n fun i ↦ (x i : A) := by
  obtain rfl : X = fun _ ↦ Opposite.op (star 𝒜) := funext fun _ ↦ unop_injective rfl
  rw [AInfinityCategory.coe_pathOperation_op_apply,
    AInfinityAlgebra.op_m_apply 𝒜 (fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) _
      fun i ↦ by simp]
  simp [toAInfinityAlgebra_aInfinityCategory]

end AInfinitySingleObj

end TauCeti
