/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.RepresentationTheory.Compact.Finite
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import scripts.DocRoles

set_option doc.verso true

/-!
# Peter-Weyl for a finite group: the matrix-coefficient basis and the sum of the squared degrees

For a compact group $`G` the normalized matrix coefficients of a skeleton of the unitary dual are a
_Hilbert_ basis of $`L^2(G)` ({name}`TauCeti.peterWeylBasis`). When $`G` is finite and discrete that
statement is an algebraic one, and this file states it as such.

Normalized Haar measure on a finite discrete group has full support, so $`L^2(G)` _is_ the space
$`G \to \mathbb{k}` of all functions on $`G` ({name}`TauCeti.lpHaarProbEquivFun`), of dimension
$`|G|`. On such a $`G` the Peter-Weyl family is an ordinary module basis — of $`L^2(G)`, and read
through that identification of $`G \to \mathbb{k}` itself, so that the matrix coefficients are a
basis of the functions on a finite group. Its index is the type of matrix positions
$`\Sigma_{\pi}\, \operatorname{Fin}(\dim V_\pi) \times \operatorname{Fin}(\dim V_\pi)`, so counting
it against the dimension $`|G|` gives the degree identity $`\sum_\pi (\dim V_\pi)^2 = |G|`; run the
other way, the same count makes the skeleton itself finite, a finite group having only finitely many
irreducible unitary representations up to equivalence.

The same identity is proved algebraically, over any algebraically closed field whose characteristic
does not divide $`|G|` and indexed by the blocks of the group algebra, from the Wedderburn
decomposition in {module -checked}`TauCeti.RepresentationTheory.CharacterTable.Wedderburn`. What is
new here is that the _analytic_ Peter-Weyl basis returns it, on the matrix positions of a skeleton
of the unitary dual.

## Main definitions

* {forward}`TauCeti.peterWeylModuleBasis`: the Peter-Weyl family of a skeleton as a module basis of
  $`L^2(G)`, for finite $`G`.
* {forward}`TauCeti.peterWeylFunBasis`: the same family read as a basis of $`G \to \mathbb{k}`, that
  is, the normalized matrix coefficients as a basis of the functions on a finite group.

## Main statements

* {forward}`TauCeti.IsIrrepSkeleton.finite`: a skeleton of the unitary dual of a finite group is
  finite.
* {forward}`TauCeti.IsIrrepSkeleton.sum_sq_dim_eq_natCard`: *the squares of the degrees sum to the
  order of the group*, $`\sum_\pi (\dim V_\pi)^2 = |G|`.
* {forward}`TauCeti.peterWeylFunBasis_apply`: the values of the basis of $`G \to \mathbb{k}`, the
  normalized matrix coefficients
  $`g \mapsto \sqrt{\dim V_\pi} \cdot \langle \pi(g)\, e_a, e_b \rangle`.
* {forward}`TauCeti.finite_irrepClass` and {forward}`TauCeti.sum_sq_dim_irrepClass_eq_natCard`: the
  unconditional forms, for the canonical skeleton {name}`TauCeti.IrrepClass.model` that
  {name}`TauCeti.isIrrepSkeleton_model` supplies. A {name}`Fintype` instance for the index of the
  second is obtained from the first through {name}`Fintype.ofFinite`.

## References

* Daniel Bump, _Lie Groups_, second edition, Chapter 2.

## Tags

Peter-Weyl theorem, finite group, matrix coefficient, degree
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

section Basis

variable {𝕜 G ι : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [Finite G] [TopologicalSpace G]
  [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] {models : ι → IrrepModel 𝕜 G}

omit [IsAlgClosed 𝕜] in
/-- *For a finite group the Peter-Weyl family spans $`L^2(G)` algebraically*, with no closure
taken: the span of the normalized matrix coefficients is already all of $`L^2(G)`. This is what
makes the Hilbert basis {name}`TauCeti.peterWeylBasis` a module basis,
{forward}`TauCeti.peterWeylModuleBasis`. -/
theorem IsIrrepSkeleton.span_peterWeylFamily_eq_top (h : IsIrrepSkeleton models) :
    Submodule.span 𝕜 (Set.range (peterWeylFamily models)) = ⊤ :=
  Submodule.orthogonal_eq_bot_iff.mp h.orthogonal_span_peterWeylFamily_eq_bot

/-- *The Peter-Weyl basis of a finite group as a module basis.* Its elements are the same normalized
matrix coefficients as those of the Hilbert basis {name}`TauCeti.peterWeylBasis`; what the
finiteness of {lean}`G` adds is that they span $`L^2(G)` without a closure, so that they form a
basis in the algebraic sense. -/
noncomputable def peterWeylModuleBasis (h : IsIrrepSkeleton models) :
    Module.Basis (Σ i, Fin (models i).dim × Fin (models i).dim) 𝕜 (Lp 𝕜 2 (haarProb G)) :=
  Module.Basis.mk h.orthonormal_peterWeylFamily.linearIndependent h.span_peterWeylFamily_eq_top.ge

/-- The module basis of {name}`TauCeti.peterWeylModuleBasis` is the Peter-Weyl family, so it agrees
vector by vector with the Hilbert basis {name}`TauCeti.peterWeylBasis`. -/
@[simp]
theorem coe_peterWeylModuleBasis (h : IsIrrepSkeleton models) :
    ⇑(peterWeylModuleBasis h) = peterWeylFamily models :=
  Module.Basis.coe_mk _ _

/-- *A skeleton of the unitary dual of a finite group is finite*: a finite group has only
finitely many irreducible unitary representations up to equivalence. It supplies the {name}`Fintype`
hypothesis of {forward}`TauCeti.IsIrrepSkeleton.sum_sq_dim_eq_natCard`. -/
theorem IsIrrepSkeleton.finite (h : IsIrrepSkeleton models) : Finite ι := by
  -- Each model contributes at least one of the finitely many basis vectors, its dimension being
  -- positive, so the index is covered by the finite basis index.
  have : Fintype (Σ i, Fin (models i).dim × Fin (models i).dim) :=
    FiniteDimensional.fintypeBasisIndex (peterWeylModuleBasis h)
  refine Finite.of_surjective (α := Σ i, Fin (models i).dim × Fin (models i).dim) Sigma.fst ?_
  intro i
  have : NeZero (models i).dim := ⟨(models i).dim_pos.ne'⟩
  exact ⟨⟨i, (0, 0)⟩, rfl⟩

/-- *The Peter-Weyl basis of a finite group has $`|G|` elements.* Its index is the type of matrix
positions $`\Sigma_{\pi}\, \operatorname{Fin}(\dim V_\pi) \times \operatorname{Fin}(\dim V_\pi)`,
and it is a basis of a space of dimension $`|G|`. -/
theorem IsIrrepSkeleton.natCard_sigma_eq_natCard (h : IsIrrepSkeleton models) :
    Nat.card (Σ i, Fin (models i).dim × Fin (models i).dim) = Nat.card G := by
  rw [← Module.finrank_eq_nat_card_basis (peterWeylModuleBasis h), finrank_lp_haarProb]

/-- *The squares of the degrees sum to the order of the group*: for a skeleton of the unitary dual
of a finite group, $`\sum_\pi (\dim V_\pi)^2 = |G|`. This is the matrix-position count of
{name}`TauCeti.IsIrrepSkeleton.natCard_sigma_eq_natCard`, one degree square per member of the
skeleton.

A {name}`Fintype` instance for the index is available from {name}`TauCeti.IsIrrepSkeleton.finite`.
-/
theorem IsIrrepSkeleton.sum_sq_dim_eq_natCard [Fintype ι] (h : IsIrrepSkeleton models) :
    ∑ i, (models i).dim ^ 2 = Nat.card G := by
  rw [← h.natCard_sigma_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [pow_two]

end Basis

section FunBasis

variable {𝕜 G ι : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [Finite G] [TopologicalSpace G]
  [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] {models : ι → IrrepModel 𝕜 G}

/-- *The normalized matrix coefficients are a basis of the functions on a finite group.* This is
{name}`TauCeti.peterWeylModuleBasis` read through the identification $`L^2(G) = (G \to \mathbb{k})`
of {name}`TauCeti.lpHaarProbEquivFun`; its values are computed by
{forward}`TauCeti.peterWeylFunBasis_apply`. -/
noncomputable def peterWeylFunBasis (h : IsIrrepSkeleton models) :
    Module.Basis (Σ i, Fin (models i).dim × Fin (models i).dim) 𝕜 (G → 𝕜) :=
  (peterWeylModuleBasis h).map (lpHaarProbEquivFun G 𝕜 2)

/-- *The basis vectors of {name}`TauCeti.peterWeylFunBasis` are the normalized matrix coefficients*
$`g \mapsto \sqrt{\dim V_\pi} \cdot \langle \pi(g)\, e_a, e_b \rangle`, on the nose rather than
almost everywhere: normalized Haar measure on a finite discrete group has full support. -/
@[simp]
theorem peterWeylFunBasis_apply (h : IsIrrepSkeleton models)
    (x : Σ i, Fin (models i).dim × Fin (models i).dim) (g : G) :
    peterWeylFunBasis h x g =
      (Real.sqrt (models x.1).dim : 𝕜) *
        ⟪(models x.1).rep g ((models x.1).basis x.2.1), (models x.1).basis x.2.2⟫_𝕜 := by
  have hcoe : ⇑(peterWeylFamily models x) = fun g : G ↦
      (Real.sqrt (models x.1).dim : 𝕜) *
        ⟪(models x.1).rep g ((models x.1).basis x.2.1), (models x.1).basis x.2.2⟫_𝕜 :=
    eq_of_ae_eq_haarProb G (coeFn_peterWeylFamily models x)
  simp only [peterWeylFunBasis, Module.Basis.map_apply, coe_peterWeylModuleBasis,
    lpHaarProbEquivFun_apply]
  exact congrFun hcoe g

end FunBasis

section StandardSkeleton

variable (𝕜 G : Type*) [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [Finite G] [TopologicalSpace G]
  [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]

/-- *A finite group has finitely many irreducible unitary representations up to equivalence.*
This is {name}`TauCeti.IsIrrepSkeleton.finite` for the canonical skeleton of
{name}`TauCeti.isIrrepSkeleton_model`, whose index is the type {name}`TauCeti.IrrepClass` of unitary
equivalence classes itself. -/
theorem finite_irrepClass : Finite (IrrepClass 𝕜 G) :=
  (isIrrepSkeleton_model 𝕜 G).finite

/-- *The squares of the degrees sum to the order of the group*, in the unconditional form: the sum
runs over the unitary equivalence classes of irreducible representations of the finite group
{lean}`G`, each contributing the square of the dimension of its chosen model. A {name}`Fintype`
instance for the classes follows from {name}`TauCeti.finite_irrepClass`. -/
theorem sum_sq_dim_irrepClass_eq_natCard [Fintype (IrrepClass 𝕜 G)] :
    ∑ i : IrrepClass 𝕜 G, (IrrepClass.model i).dim ^ 2 = Nat.card G :=
  (isIrrepSkeleton_model 𝕜 G).sum_sq_dim_eq_natCard

end StandardSkeleton

end TauCeti
