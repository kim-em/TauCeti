/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic
public import TauCeti.RepresentationTheory.Continuous.TraceCoefficient
-- Private: `Module.finrank_linearMap` is used only inside a proof.
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
-- Private: `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` is used only inside a proof.
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The Peter-Weyl block of a compact group is $`\operatorname{End}(V_{\pi})`, equivariantly

For a compact group $`G`, the $`\pi`-block {name}`TauCeti.peterWeylBlock` of $`L^2(G)` is the span
of the matrix coefficients of an irreducible model $`\pi`, and
{module}`TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic` identifies it with the
endomorphisms of the model's carrier by matching a matrix position with a matrix unit. That
identification is built from a basis, so it says nothing about group actions. This file supplies the
equivariant form.

The $`L^2` trace coefficient {forward}`ContRepresentation.traceCoeffLp` sends an operator $`T` on
the carrier to the class of $`x \mapsto \operatorname{trace}(T \circ \pi(x^{-1}))`. It is
basis-free, it carries the rank-one operator $`\operatorname{rankOne}(\mathbb{k}, w, v)` to the
matrix coefficient of $`v` and $`w`, and its range is exactly the block
({forward}`TauCeti.range_traceCoeffLp`). Its point is the two-sided equivariance
({forward}`ContRepresentation.biRegularLp_traceCoeffLp`): the biregular action
$`((g, h) \cdot f)(x) = f(g^{-1} \cdot x \cdot h)` on $`L^2(G)`, built in
{module}`TauCeti.RepresentationTheory.Compact.BiregularRepresentation`, corresponds under it to the
two-sided conjugation $`T \mapsto \pi g \circ T \circ \pi h^{-1}` of
{name}`ContRepresentation.biLinHom` applied to $`\pi` and $`\pi` (π, π). The trace is cyclic, which
is the whole proof.

Counting dimensions turns that into an *equivalence of $`G \times G`-representations*. The block of
an irreducible model over an algebraically closed field has dimension $`(\dim V_{\pi})^2`
({name}`TauCeti.finrank_peterWeylBlock`), which is the dimension of the operator space, so the trace
coefficient is injective as well as onto and {forward}`TauCeti.biLinHomEquivPeterWeylBlock` is an
equivalence

$`\operatorname{End}(V_{\pi}) \simeq (\pi\text{-block of } L^2(G))`

of representations of $`G \times G`. The isometric normalization and assembly over a skeleton of
irreducibles are in
{module -checked}`TauCeti.RepresentationTheory.Compact.TraceCoefficient.Isometry` and
{module -checked}`TauCeti.RepresentationTheory.Compact.TraceCoefficient.HilbertSum`. They combine
the normalized trace maps with the Hilbert-sum decomposition of Peter-Weyl blocks.

## Main definitions

* {forward}`ContRepresentation.traceCoeffLp`: the trace coefficient as a linear map into $`L^2(G)`.
* {forward}`ContRepresentation.matrixCoeffLpIntertwiner`: the matrix-coefficient map in its second
  vector as an intertwiner into the left regular representation.
* {forward}`TauCeti.peterWeylBlockRep`: a Peter-Weyl block as a $`G \times G`-subrepresentation of
  $`L^2(G)` under the biregular action.
* {forward}`TauCeti.traceCoeffBlock`: the trace coefficient of a model, corestricted to its block.
* {forward}`TauCeti.biLinHomEquivPeterWeylBlock`: *for an algebraically closed $`\mathbb{k}` the
  block is the endomorphism algebra of its model as a $`G \times G`-representation.*

## Main statements

* {forward}`ContRepresentation.traceCoeffLp_rankOne`: a rank-one operator pairs to a matrix
  coefficient.
* {forward}`ContRepresentation.traceCoeffLp_eq_sum`: a trace coefficient is a sum of matrix
  coefficients over an orthonormal basis.
* {forward}`ContRepresentation.biRegularLp_traceCoeffLp`: *the trace coefficient intertwines
  two-sided conjugation of operators with bi-translation in $`L^2(G)`*, with
  {forward}`ContRepresentation.leftRegularLp_traceCoeffLp` and
  {forward}`ContRepresentation.rightRegular_traceCoeffLp` as its two one-sided shadows.
* {forward}`TauCeti.range_traceCoeffLp`: the trace coefficients of a model are exactly its
  Peter-Weyl block.
* {forward}`TauCeti.surjective_traceCoeffBlock` and {forward}`TauCeti.bijective_traceCoeffBlock`:
  the trace coefficient is onto its block, and bijective onto it for an algebraically closed
  $`\mathbb{k}`.
* {forward}`TauCeti.isUnitary_peterWeylBlockRep` and
  {forward}`TauCeti.continuous_peterWeylBlockRep`: a block is a unitary
  $`G \times G`-representation, with a continuous operator-valued action.
* {forward}`TauCeti.coe_endEquivPeterWeylBlock_basis_end_eq_smul_traceCoeffLp_rankOne`: at a matrix
  unit of the canonical basis, the comparison of
  {module}`TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic` is the trace coefficient of the
  transposed rank-one operator, scaled by $`\sqrt{\dim V_{\pi}}`.

## Implementation notes

Two comparisons of a block with the operators of its model now coexist, and they are genuinely
different maps. {name}`TauCeti.endEquivPeterWeylBlock` matches the matrix unit at a position with
the normalized matrix coefficient at that position, in the canonical basis; the trace coefficient
reaches the same matrix coefficient from the matrix unit at the _transposed_ position
({forward}`TauCeti.coe_endEquivPeterWeylBlock_basis_end_eq_smul_traceCoeffLp_rankOne`).
Transposition is not equivariant for {name}`ContRepresentation.biLinHom` applied to $`\pi` and
$`\pi` (π, π) — it conjugates that action into the one built from the contragredient of $`\pi` — so
the basis-built comparison cannot be reused for the equivariant statement, and rescaling it cannot
repair this. The trace pairing is also defined without choosing a basis, without an inner product on
the carrier and without assuming $`\mathbb{k}` algebraically closed: only the comparison with the
matrix coefficients needs an {name}`InnerProductSpace` instance over 𝕜 on $`V`, and only the passage
from "onto the block" to "bijective onto the block" needs the dimension count, hence an
{name}`IsAlgClosed` instance on 𝕜.

## References

* Daniel Bump, _Lie Groups_, second edition, Chapter 2.

## Tags

Peter-Weyl theorem, isotypic decomposition, biregular representation, compact group
-/

public section

open _root_.ContRepresentation

open MeasureTheory
open scoped InnerProductSpace

open TauCeti TauCeti.ContRepresentation

namespace ContRepresentation

section TraceCoeffLp

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- *The $`L^2` trace coefficient*: the trace coefficient
$`x \mapsto \operatorname{trace}(T \circ \pi(x^{-1}))` of
{module}`TauCeti.RepresentationTheory.Continuous.TraceCoefficient`, read in $`L^2(G)` for normalized
Haar measure.

A trace coefficient is continuous and {lean}`G` is compact, so {name}`ContinuousMap.toLp` applies,
exactly as for {name}`ContRepresentation.matrixCoeffLp`. -/
noncomputable def traceCoeffLp (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    (V →L[𝕜] V) →ₗ[𝕜] Lp 𝕜 2 (haarProb G) :=
  (ContinuousMap.toLp 2 (haarProb G) 𝕜 : C(G, 𝕜) →L[𝕜] Lp 𝕜 2 (haarProb G)).toLinearMap ∘ₗ
    traceCoeff π hπ

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

theorem traceCoeffLp_def (T : V →L[𝕜] V) :
    traceCoeffLp π hπ T = ContinuousMap.toLp 2 (haarProb G) 𝕜 (traceCoeff π hπ T) :=
  (rfl)

/-- An $`L^2` trace coefficient is represented, almost everywhere, by the function it comes from. -/
theorem coeFn_traceCoeffLp (T : V →L[𝕜] V) :
    traceCoeffLp π hπ T =ᵐ[haarProb G] fun x ↦ traceCLM 𝕜 V (T ∘L π x⁻¹) := by
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := 2) (haarProb G)
    (traceCoeff π hπ T)] with x hx
  rw [traceCoeffLp_def, hx, traceCoeff_apply]

end TraceCoeffLp

/-! ### Comparison with the matrix coefficients -/

section MatrixCoeffLp

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

/-- *The $`L^2` trace coefficient of a rank-one operator is an $`L^2` matrix coefficient*, for a
unitary representation. -/
theorem traceCoeffLp_rankOne (hunitary : IsUnitary π) (v w : V) :
    traceCoeffLp π hπ (InnerProductSpace.rankOne 𝕜 w v) = matrixCoeffLp π hπ v w := by
  rw [traceCoeffLp_def, traceCoeff_rankOne π hπ hunitary, matrixCoeffLp_def]

/-- *An $`L^2` trace coefficient expands over an orthonormal basis as a sum of $`L^2` matrix
coefficients.* -/
theorem traceCoeffLp_eq_sum {ι : Type*} [Fintype ι] (hunitary : IsUnitary π)
    (e : OrthonormalBasis ι 𝕜 V) (T : V →L[𝕜] V) :
    traceCoeffLp π hπ T = ∑ i, matrixCoeffLp π hπ (e i) (T (e i)) := by
  rw [traceCoeffLp_def, traceCoeff_eq_sum π hπ hunitary e T, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (matrixCoeffLp_def π hπ (e i) (T (e i))).symm

end MatrixCoeffLp

/-! ### Two-sided equivariance -/

section Bitranslation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

/-- *The trace coefficient intertwines two-sided conjugation of operators with bi-translation in
$`L^2(G)`*: the biregular action of $`(g, h)` on {lean}`traceCoeffLp π hπ T` is the trace
coefficient of $`\pi g \circ T \circ \pi h^{-1}`.

This is the equivariance that the basis-built comparison
{name}`TauCeti.endEquivPeterWeylBlock` of
{module}`TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic` does not provide. No unitarity is
needed: it is the cyclicity of the trace. -/
theorem biRegularLp_traceCoeffLp (p : G × G) (T : V →L[𝕜] V) :
    biRegularLp 𝕜 G p (traceCoeffLp π hπ T) = traceCoeffLp π hπ (biLinHom π π p T) := by
  simp only [traceCoeffLp_def, biRegularLp_toLp, traceCoeff_biLinHom]

/-- Left translation of a trace coefficient postcomposes its operator with the action. -/
theorem leftRegularLp_traceCoeffLp (g : G) (T : V →L[𝕜] V) :
    leftRegularLp 𝕜 G g (traceCoeffLp π hπ T) = traceCoeffLp π hπ ((π g).comp T) := by
  rw [← biRegularLp_apply_mk_one, biRegularLp_traceCoeffLp, biLinHom_apply_mk_one]

/-- Right translation of a trace coefficient precomposes its operator with the action of the
inverse. -/
theorem rightRegular_traceCoeffLp (h : G) (T : V →L[𝕜] V) :
    (haarProb G).rightRegular 𝕜 𝕜 2 h (traceCoeffLp π hπ T) =
      traceCoeffLp π hπ (T.comp (π h⁻¹)) := by
  rw [← biRegularLp_apply_one_mk, biRegularLp_traceCoeffLp, biLinHom_apply_one_mk]

end Bitranslation

section MatrixCoeffIntertwiner

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)

/-- The matrix-coefficient map in its second vector, intertwining a finite-dimensional
unitary representation with left translation on $`L^2(G)`. -/
noncomputable def matrixCoeffLpIntertwiner (hunitary : IsUnitary π) (v : V) :
    ContIntertwiningMap π (leftRegularLp 𝕜 G) where
  __ := LinearMap.toContinuousLinearMap (matrixCoeffLpₛₗ π hπ v)
  isIntertwining' g := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      matrixCoeffLpₛₗ_apply_apply]
    exact (leftRegularLp_matrixCoeffLp π hπ hunitary g v w).symm

/-- Applying the coefficient intertwiner gives the corresponding matrix coefficient. -/
@[simp]
theorem matrixCoeffLpIntertwiner_apply (hunitary : IsUnitary π) (v w : V) :
    matrixCoeffLpIntertwiner π hπ hunitary v w = matrixCoeffLp π hπ v w :=
  matrixCoeffLpₛₗ_apply_apply π hπ v w

end MatrixCoeffIntertwiner

end ContRepresentation

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- *A Peter-Weyl block is the range of the trace coefficient of its model.* The inclusion of the
range in the block is the expansion of a trace coefficient over the canonical basis; the reverse
inclusion is that every matrix coefficient is the trace coefficient of a rank-one operator. -/
theorem range_traceCoeffLp (model : IrrepModel 𝕜 G) :
    LinearMap.range (_root_.ContRepresentation.traceCoeffLp model.rep model.continuous_rep) =
      peterWeylBlock model := by
  refine le_antisymm (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun T _ ↦ ?_)) ?_
  · rw [Submodule.mem_comap, _root_.ContRepresentation.traceCoeffLp_eq_sum model.rep
      model.continuous_rep model.isUnitary model.basis T]
    exact Submodule.sum_mem _ fun i _ ↦ matrixCoeffLp_mem_peterWeylBlock model _ _
  · rw [peterWeylBlock_eq_span_range (fun _ : Unit ↦ model) ()]
    refine Submodule.span_le.2 ?_
    rintro - ⟨q, rfl⟩
    simp only [SetLike.mem_coe, peterWeylFamily_apply]
    exact Submodule.smul_mem _ _
      ⟨InnerProductSpace.rankOne 𝕜 (model.basis q.2) (model.basis q.1),
        _root_.ContRepresentation.traceCoeffLp_rankOne model.rep model.continuous_rep
          model.isUnitary _ _⟩

/-- *The trace coefficient of a model, corestricted to its Peter-Weyl block.* The corestriction is
legitimate by {name}`TauCeti.range_traceCoeffLp`, and it is the map that
{forward}`TauCeti.biLinHomEquivPeterWeylBlock` promotes to an equivalence of representations. -/
noncomputable def traceCoeffBlock (model : IrrepModel 𝕜 G) :
    (EuclideanSpace 𝕜 (Fin model.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin model.dim)) →ₗ[𝕜]
      peterWeylBlock model :=
  (_root_.ContRepresentation.traceCoeffLp model.rep model.continuous_rep).codRestrict
    (peterWeylBlock model) fun T ↦ (range_traceCoeffLp model).le ⟨T, rfl⟩

@[simp]
theorem coe_traceCoeffBlock (model : IrrepModel 𝕜 G)
    (T : EuclideanSpace 𝕜 (Fin model.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin model.dim)) :
    (traceCoeffBlock model T : Lp 𝕜 2 (haarProb G)) =
      _root_.ContRepresentation.traceCoeffLp model.rep model.continuous_rep T :=
  (rfl)

/-- *The corestricted trace coefficient is onto the block*, which is
{name}`TauCeti.range_traceCoeffLp` read as a surjection. -/
theorem surjective_traceCoeffBlock (model : IrrepModel 𝕜 G) :
    Function.Surjective (traceCoeffBlock model) := by
  intro f
  obtain ⟨T, hT⟩ := (range_traceCoeffLp model).ge f.property
  exact ⟨T, Subtype.ext hT⟩

/-- *The trace coefficient of an irreducible model is a bijection onto its block*, for an
algebraically closed {lean}`𝕜`. Surjectivity is {name}`TauCeti.surjective_traceCoeffBlock`;
injectivity is then forced, because the operator space and the block both have dimension
$`(\dim V_{\pi})^2`. -/
theorem bijective_traceCoeffBlock [IsAlgClosed 𝕜] (model : IrrepModel 𝕜 G) :
    Function.Bijective (traceCoeffBlock model) := by
  refine ⟨?_, surjective_traceCoeffBlock model⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2
    (surjective_traceCoeffBlock model)
  have e : (EuclideanSpace 𝕜 (Fin model.dim) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin model.dim)) ≃ₗ[𝕜]
      (EuclideanSpace 𝕜 (Fin model.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin model.dim)) :=
    LinearMap.toContinuousLinearMap
  rw [finrank_peterWeylBlock model, ← e.finrank_eq, Module.finrank_linearMap,
    finrank_euclideanSpace_fin, pow_two]

/-- *A Peter-Weyl block as a $`G \times G`-subrepresentation of $`L^2(G)`*: the block is stable
under bi-translation ({name}`TauCeti.biRegularLp_mem_peterWeylBlock`), so the biregular
representation restricts to it. -/
noncomputable def peterWeylBlockRep (model : IrrepModel 𝕜 G) :
    ContRepresentation 𝕜 (G × G) (peterWeylBlock model) :=
  ContRepresentation.subrepresentation (biRegularLp 𝕜 G) (peterWeylBlock model)
    fun p _ hf ↦ biRegularLp_mem_peterWeylBlock model p hf

/-- *A Peter-Weyl block is a unitary $`G \times G`-representation*, bi-translation being an isometry
of $`L^2(G)`. -/
theorem isUnitary_peterWeylBlockRep (model : IrrepModel 𝕜 G) :
    ContRepresentation.IsUnitary (peterWeylBlockRep model) :=
  (isUnitary_biRegularLp 𝕜 G).subrepresentation _

/-- The restricted action is bi-translation, read on the underlying $`L^2` functions. -/
@[simp]
theorem coe_peterWeylBlockRep_apply (model : IrrepModel 𝕜 G) (p : G × G)
    (f : peterWeylBlock model) :
    ((peterWeylBlockRep model p f : peterWeylBlock model) : Lp 𝕜 2 (haarProb G)) =
      biRegularLp 𝕜 G p (f : Lp 𝕜 2 (haarProb G)) :=
  ContRepresentation.coe_subrepresentation_apply p f

/-- *A Peter-Weyl block has a continuous operator-valued action.* This is not
{name}`ContRepresentation.continuous_subrepresentation`: the ambient biregular representation of
$`L^2(G)` is only _strongly_ continuous ({name}`TauCeti.continuous_biRegularLp_apply`), and for an
infinite compact group it is not continuous in the operator norm. The block, however, is
finite-dimensional, so the surjection {name}`TauCeti.traceCoeffBlock` onto it has a continuous
linear section $`s`, and the equivariance {name}`ContRepresentation.biRegularLp_traceCoeffLp` then
writes the action as the composite
$`\operatorname{traceCoeffBlock} \circ \operatorname{biLinHom}(\pi, \pi)(g, h) \circ s`, which is
continuous in $`(g, h)` because {name}`ContRepresentation.continuous_biLinHom` is.

Only surjectivity of the trace coefficient onto the block is used, not the injectivity of
{name}`TauCeti.bijective_traceCoeffBlock`, so no algebraic closedness is needed. -/
theorem continuous_peterWeylBlockRep (model : IrrepModel 𝕜 G) :
    Continuous (peterWeylBlockRep model) := by
  obtain ⟨s, hs⟩ :=
    (LinearMap.toContinuousLinearMap (traceCoeffBlock model)).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (surjective_traceCoeffBlock model))
  have key : ⇑(peterWeylBlockRep model) = fun p ↦
      (LinearMap.toContinuousLinearMap (traceCoeffBlock model)).comp
        ((_root_.ContRepresentation.biLinHom model.rep model.rep p).comp s) := by
    funext p
    refine (ContinuousLinearMap.ext fun f ↦ ?_).symm
    have hsf : traceCoeffBlock model (s f) = f := by
      simpa using congr($hs f)
    have hequiv : traceCoeffBlock model
        (_root_.ContRepresentation.biLinHom model.rep model.rep p (s f)) =
          peterWeylBlockRep model p (traceCoeffBlock model (s f)) :=
      Subtype.ext <| by
        rw [coe_traceCoeffBlock, coe_peterWeylBlockRep_apply, coe_traceCoeffBlock,
          _root_.ContRepresentation.biRegularLp_traceCoeffLp]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [hequiv, hsf]
  rw [key]
  exact continuous_const.clm_comp
    ((_root_.ContRepresentation.continuous_biLinHom model.rep model.rep model.continuous_rep
      model.continuous_rep).clm_comp continuous_const)

/-- *At a matrix unit of the canonical basis, the basis-built comparison of
{name}`TauCeti.endEquivPeterWeylBlock` is the trace coefficient of the transposed rank-one
operator*, scaled by $`\sqrt{\dim V_{\pi}}`: the matrix unit
{name (full := Module.Basis.end)}`Basis.end` of the basis $`b` at $`(i, j)` sends
$`b j \mapsto b i`, that is, it is the rank-one operator
$`\operatorname{rankOne}(\mathbb{k}, b(i), b(j))`, while the trace coefficient reaches the same
matrix coefficient from $`\operatorname{rankOne}(\mathbb{k}, b(j), b(i))`.

The swap of the two indices is a transposition, and transposition turns the two-sided conjugation
{name}`ContRepresentation.biLinHom` applied to $`\pi` and $`\pi` (π, π) into the conjugation by the
_contragredient_ of $`\pi`. That is why {name}`TauCeti.endEquivPeterWeylBlock` cannot carry the
equivariance of {forward}`TauCeti.biLinHomEquivPeterWeylBlock`, and why the basis-free trace pairing
is the comparison the $`G \times G`-action sees. -/
theorem coe_endEquivPeterWeylBlock_basis_end_eq_smul_traceCoeffLp_rankOne [IsAlgClosed 𝕜]
    (model : IrrepModel 𝕜 G) (p : Fin model.dim × Fin model.dim) :
    (endEquivPeterWeylBlock model (Module.Basis.end model.basis.toBasis p) :
        Lp 𝕜 2 (haarProb G)) =
      (Real.sqrt model.dim : 𝕜) • _root_.ContRepresentation.traceCoeffLp model.rep
        model.continuous_rep (InnerProductSpace.rankOne 𝕜 (model.basis p.2) (model.basis p.1)) := by
  rw [_root_.ContRepresentation.traceCoeffLp_rankOne model.rep model.continuous_rep
    model.isUnitary,
    TauCeti.coe_endEquivPeterWeylBlock_basis_end (fun _ : Unit ↦ model) () p,
    peterWeylFamily_apply]

/-- *For an algebraically closed {lean}`𝕜` the Peter-Weyl block of an irreducible model is the
endomorphism algebra of its carrier, as a representation of $`G \times G`.* The equivalence is the
trace coefficient $`T \mapsto (x \mapsto \operatorname{trace}(T \circ \pi(x^{-1})))`, which carries
the two-sided conjugation $`T \mapsto \pi g \circ T \circ \pi h^{-1}` to bi-translation
$`f \mapsto (x \mapsto f(g^{-1} \cdot x \cdot h))`.

This is the equivariant form of {name}`TauCeti.endEquivPeterWeylBlock`, which compares the same two
spaces as modules only. -/
noncomputable def biLinHomEquivPeterWeylBlock [IsAlgClosed 𝕜] (model : IrrepModel 𝕜 G) :
    _root_.ContRepresentation.Equiv
      (_root_.ContRepresentation.biLinHom model.rep model.rep) (peterWeylBlockRep model) :=
  .mk (LinearEquiv.ofBijective _ (bijective_traceCoeffBlock model)).toContinuousLinearEquiv
    fun p ↦ ContinuousLinearMap.ext fun T ↦ Subtype.ext <| by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        coe_peterWeylBlockRep_apply]
      exact (_root_.ContRepresentation.biRegularLp_traceCoeffLp model.rep model.continuous_rep p
        T).symm

/-- The equivalence of {name}`TauCeti.biLinHomEquivPeterWeylBlock` is the trace coefficient. -/
@[simp]
theorem coe_biLinHomEquivPeterWeylBlock_apply [IsAlgClosed 𝕜] (model : IrrepModel 𝕜 G)
    (T : EuclideanSpace 𝕜 (Fin model.dim) →L[𝕜] EuclideanSpace 𝕜 (Fin model.dim)) :
    ((biLinHomEquivPeterWeylBlock model T : peterWeylBlock model) : Lp 𝕜 2 (haarProb G)) =
      _root_.ContRepresentation.traceCoeffLp model.rep model.continuous_rep T :=
  (rfl)

end TauCeti
