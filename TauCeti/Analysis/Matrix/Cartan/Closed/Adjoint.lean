/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.Polar.GLSymplectic
public import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Adjoint.Matrix
public import TauCeti.Topology.Algebra.SymplecticGroup
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint model of the real symplectic group

The real symplectic group $`G = \operatorname{Sp}(2n, \mathbb{R})`
({forward_lean}`TauCeti.GLSymplectic l ℝ`, with
$`n = \operatorname{card} l`) acts on its Lie algebra $`sp l \mathbb{R}` by
$`\operatorname{Ad}(A) X = A X A^{-1}` ({name}`TauCeti.GLSymplectic.adjointAction`). This file makes
the image $`\operatorname{Ad}(G)` a global matrix-cover model of $`G`
({forward}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`), with covering homomorphism
$`\operatorname{Ad} : G \to \operatorname{Ad}(G)` and finite central kernel $`\{\pm 1\}`. It is the
adjoint model of a connected semisimple group with finite centre, written out for
$`\operatorname{Sp}(2n, \mathbb{R})`.

The matrices are taken in a basis of $`sp l \mathbb{R}` that is orthonormal for the Cartan metric
$`\langle X, Y \rangle = -\kappa(X, \theta Y) = (2n + 2) \operatorname{trace}(X Y^T)`
({name}`LieAlgebra.Symplectic.cartanBasis`), where $`\kappa` is the Killing form and
$`\theta X = -X^T` the Cartan involution. The resulting homomorphism
{name}`TauCeti.GLSymplectic.adjointMatrix` $`: G \to \operatorname{GL}(N, \mathbb{R})`,
$`N = \dim sp l \mathbb{R}`, defined with its algebraic properties in
{module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Adjoint.Matrix`, satisfies:

* *transpose stability*: the Cartan-adjoint of $`\operatorname{Ad}(A)` is $`\operatorname{Ad}(A^T)`,
  so the transpose of the matrix of $`\operatorname{Ad}(A)` is the matrix of
  $`\operatorname{Ad}(A^T)` ({name}`TauCeti.GLSymplectic.transpose_coe_adjointMatrix`), and
  $`\operatorname{Ad}(G)` is stable under the transpose;
* *properness*: $`A A^T = \operatorname{Ad}(A)(J) J^T` for the standard alternating matrix
  $`J \in sp l \mathbb{R}`, so the entries of $`A` are bounded by a continuous function of
  $`\operatorname{Ad}(A)`, and {forward_lean (ns := TauCeti.GLSymplectic)}`adjointMatrix` is a
  proper map ({forward}`TauCeti.GLSymplectic.isProperMap_adjointMatrix`). Hence
  $`\operatorname{Ad}(G)` is closed in $`\operatorname{GL}(N, \mathbb{R})` and
  $`\operatorname{Ad} : G \to \operatorname{Ad}(G)` is a quotient map;
* *the kernel*: $`\operatorname{Ad}(A) = 1` exactly when $`A = \pm1`
  ({name}`TauCeti.GLSymplectic.ker_adjointMatrix`,
  {name}`TauCeti.GLSymplectic.mem_ker_adjointAction_iff_eq_one_or_eq_neg_one`), a finite central
  subgroup, so $`\operatorname{Ad} : G \to \operatorname{Ad}(G)` is a covering map
  ({forward}`TauCeti.GLSymplectic.isCoveringMap_rangeRestrict_adjointMatrix`);
* *connectedness*: $`\operatorname{Ad}(G)` is path connected, as the image of the path-connected
  $`G`.

The maximal compact subgroup of the model is
$`K = \operatorname{Ad}^{-1}(\operatorname{Ad}(G) \cap O(N))`. Since $`\operatorname{Ad}(A)` is
orthogonal for the Cartan metric exactly when $`A` is an orthogonal matrix
({name}`TauCeti.GLSymplectic.forall_killingForm_adjointAction_cartanInvolution_adjointAction_eq_iff`),
$`K` is $`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)`, the realified unitary group $`U(n)`
({forward}`TauCeti.FiniteCartanMatrixModel.compactSubgroup_symplecticAdjoint`). Through the model,
the global Cartan decomposition of
{forward_lean (ns := TauCeti.FiniteCartanMatrixModel)}`FiniteCartanMatrixModel` applies to
$`\operatorname{Sp}(2n, \mathbb{R})` with its adjoint image as matrix group, a finite central cover
that is not the identity.

The generic constructions of the model agree with the direct ones on
$`\operatorname{Sp}(2n, \mathbb{R})`:

* *the Cartan automorphism* of the model, the lift of $`h \mapsto (h^T)^{-1}` along
  $`\operatorname{Ad}` fixing $`K` pointwise, is the symplectic inverse transpose
  $`A \mapsto (A^T)^{-1} = J A J^{-1}`
  ({forward}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanInvolution`), by the uniqueness
  of such lifts, since $`\operatorname{Ad}(A^T)` is the transpose of $`\operatorname{Ad}(A)`;
* *the Cartan coordinates* of the model are the polar factors of $`A`. Write
  $`A = k \cdot \widetilde{\exp}(Y)` with $`k \in K` and $`Y \in \mathfrak{p}_H`. The Cartan
  automorphism inverts $`F = \widetilde{\exp}(Y / 2)`, so the matrix $`F` is symmetric and
  $`\widetilde{\exp}(Y) = F F = F^T F` is positive semidefinite
  ({forward}`TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_nonneg`). As $`k` is
  orthogonal, $`A = k \cdot \widetilde{\exp}(Y)` is the right polar decomposition of the matrix
  $`A`: $`k` is the orthogonal polar factor {name}`TauCeti.GLSymplectic.polarUnitary` of $`A`, the
  unitary coordinate of the direct Cartan decomposition
  {name (scope := "TauCeti.Analysis.Matrix.Cartan.Realify.Basic")}`TauCeti.GLSymplectic.cartanHomeomorph`
  ({forward}`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst`),
  and $`\widetilde{\exp}(Y)` is the positive polar factor $`\sqrt{A^T A}`, whose logarithm is the
  symmetric coordinate of the direct decomposition
  ({forward (full := TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd)}`coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`,
  in the namespace {name}`TauCeti.FiniteCartanMatrixModel`).

So the adjoint model, whose covering homomorphism has the nontrivial kernel $`\{\pm 1\}`, recovers
the direct polar decomposition and Cartan involution of $`\operatorname{Sp}(2n, \mathbb{R})`, and
its maximal compact subgroup is the realified unitary group of the direct trace-growth proof
({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.MaximalCompact")}`TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup`).

## Main definitions

* {forward}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint` applied to $`l`: the adjoint model of
  $`\operatorname{Sp}(2n, \mathbb{R})`.

## Main results

* {forward}`TauCeti.GLSymplectic.isProperMap_adjointMatrix`: $`\operatorname{Ad}` is a proper map
  into $`\operatorname{GL}(N, \mathbb{R})`.
* {forward}`TauCeti.GLSymplectic.isCoveringMap_rangeRestrict_adjointMatrix`: $`\operatorname{Ad}` is
  a covering map onto its image.
* {forward}`TauCeti.FiniteCartanMatrixModel.compactSubgroup_symplecticAdjoint`: the compact subgroup
  of the adjoint model is $`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)`.
* {forward}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint_cartanInvolution`: the Cartan
  automorphism of the adjoint model is the symplectic inverse transpose.
* {forward}`TauCeti.FiniteCartanMatrixModel.coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst`,
  {forward}`TauCeti.FiniteCartanMatrixModel.coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd`:
  the Cartan coordinates of $`A` in the adjoint model are its orthogonal polar factor and the
  element of $`\mathfrak{p}_H` whose lifted exponential is its positive polar factor
  $`\sqrt{A^T A}`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Sections 1–2 (Cartan involutions and the Cartan decomposition
  through the adjoint representation, Proposition 6.28 and Theorem 6.31).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : Type*} [Fintype l] [DecidableEq l]

namespace TauCeti.GLSymplectic

open LieAlgebra.Symplectic (sp cartanBasis J_mem_sp twistedKillingForm_cartanInvolution_apply)

/-! ### Topology -/

/-- The matrix entries of $`\operatorname{Ad}(A)` depend continuously on $`A`. -/
private theorem continuous_coe_adjointMatrix :
    Continuous fun A : GLSymplectic l ℝ ↦
      (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) := by
  have hA : Continuous fun A : GLSymplectic l ℝ ↦ ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) :=
    Units.continuous_val.comp continuous_subtypeVal
  have hAinv : Continuous fun A : GLSymplectic l ℝ ↦
      (((A : GL (l ⊕ l) ℝ)⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) :=
    Units.continuous_coe_inv.comp continuous_subtypeVal
  refine continuous_matrix fun i j ↦ ?_
  simp only [coe_adjointMatrix_apply, twistedKillingForm_cartanInvolution_apply,
    coe_adjointAction_apply]
  exact continuous_const.mul
    (((hA.matrix_mul continuous_const).matrix_mul hAinv).matrix_mul continuous_const).matrix_trace

/-- *$`\operatorname{Ad} : \operatorname{Sp}(2n, \mathbb{R}) \to \operatorname{GL}(N, \mathbb{R})`
is continuous.* -/
theorem continuous_adjointMatrix : Continuous (adjointMatrix l) :=
  Units.continuous_iff.2 ⟨continuous_coe_adjointMatrix,
    (continuous_coe_adjointMatrix.comp continuous_inv).congr fun A ↦ by
      rw [Function.comp_apply, map_inv]⟩

/-- *$`\operatorname{Ad} : \operatorname{Sp}(2n, \mathbb{R}) \to \operatorname{GL}(N, \mathbb{R})`
is a proper map.* The identity $`A A^T = \operatorname{Ad}(A)(J) J^T` bounds the entries of $`A` by
a continuous function of $`\operatorname{Ad}(A)`, so the preimage of a compact set is a closed
subset of a compact box of symplectic matrices. -/
theorem isProperMap_adjointMatrix : IsProperMap (adjointMatrix l) := by
  -- `GL(N, ℝ)` is locally compact, so properness is compactness of preimages of compact sets.
  have : LocallyCompactSpace (Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin _ → Fin _ → ℝ))
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_adjointMatrix, fun C hC ↦ ?_⟩
  -- The matrix `Ad(A)(J)`, read off from the matrix of `Ad(A)`.
  set Φ : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ →
      Matrix (l ⊕ l) (l ⊕ l) ℝ := fun M ↦
    ∑ i, (M *ᵥ (cartanBasis l).repr ⟨J l ℝ, J_mem_sp⟩) i • (cartanBasis l i : Matrix _ _ ℝ)
  have hΦ (A : GLSymplectic l ℝ) :
      Φ (adjointMatrix l A) =
        (adjointAction l ℝ A ⟨J l ℝ, J_mem_sp⟩ : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    simp only [Φ]
    rw [coe_adjointMatrix, LinearMap.toMatrix_mulVec_repr, LinearEquiv.coe_toLinearMap]
    conv_rhs => rw [← (cartanBasis l).sum_repr (adjointAction l ℝ A ⟨J l ℝ, J_mem_sp⟩)]
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
  have hcont : Continuous fun M : GL (Fin (finrank ℝ (sp l ℝ))) ℝ ↦
      (Φ (M : Matrix _ _ ℝ) * (J l ℝ)ᵀ).trace :=
    ((continuous_finsetSum _ fun i _ ↦
      ((_root_.continuous_apply i).comp (Units.continuous_val.matrix_mulVec continuous_const)).smul
        continuous_const).matrix_mul continuous_const).matrix_trace
  obtain ⟨r, hr⟩ := hC.bddAbove_image hcont.continuousOn
  -- The preimage of `C` lies in the box of matrices with entries in `[-√r, √r]`.
  have hbox : IsCompact (Set.univ.pi fun _ : l ⊕ l ↦ Set.univ.pi fun _ : l ⊕ l ↦
      Set.Icc (-√r) √r : Set (Matrix (l ⊕ l) (l ⊕ l) ℝ)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine ((isClosedEmbedding_coe l ℝ).isCompact_preimage hbox).of_isClosed_subset
    (hC.isClosed.preimage continuous_adjointMatrix) fun A hA ↦ ?_
  refine Set.mem_univ_pi.2 fun k ↦ Set.mem_univ_pi.2 fun m ↦ ?_
  rw [Set.mem_Icc, ← abs_le]
  -- `A k m ^ 2 ≤ trace (A Aᵀ) = trace (Ad(A)(J) Jᵀ) ≤ r`.
  have hentry := mul_self_le_trace_transpose_mul_self
    ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ m k
  rw [transpose_transpose, transpose_apply, mul_transpose_eq_adjointAction_J_mul, ← hΦ] at hentry
  exact Real.abs_le_sqrt ((sq _).trans_le (hentry.trans (hr (Set.mem_image_of_mem _ hA))))

/-- *$`\operatorname{Ad}(\operatorname{Sp}(2n, \mathbb{R}))` is a closed subgroup of
$`\operatorname{GL}(N, \mathbb{R})`.* -/
theorem isClosed_range_adjointMatrix :
    IsClosed ((adjointMatrix l).range : Set (GL (Fin (finrank ℝ (sp l ℝ))) ℝ)) := by
  rw [MonoidHom.coe_range]
  exact isProperMap_adjointMatrix.isClosed_range

/-- The kernel of $`\operatorname{Ad}`, the subgroup $`\{\pm 1\}`, is finite. -/
theorem finite_ker_adjointMatrix : ((adjointMatrix l).ker : Set (GLSymplectic l ℝ)).Finite := by
  have hinj : Function.Injective fun A : GLSymplectic l ℝ ↦
      ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) :=
    Units.val_injective.comp Subtype.val_injective
  refine ((Set.toFinite ({1, -1} : Set (Matrix (l ⊕ l) (l ⊕ l) ℝ))).preimage
    hinj.injOn).subset fun A hA ↦ ?_
  rw [SetLike.mem_coe, ker_adjointMatrix, mem_ker_adjointAction_iff_eq_one_or_eq_neg_one] at hA
  simpa using hA

/-- The kernel of $`\operatorname{Ad}` is central: it consists of scalar matrices. -/
theorem ker_adjointMatrix_le_center :
    (adjointMatrix l).ker ≤ Subgroup.center (GLSymplectic l ℝ) := by
  intro A hA
  rw [ker_adjointMatrix] at hA
  obtain ⟨c, hc, -⟩ := (mem_ker_adjointAction_iff A).1 hA
  rw [Subgroup.mem_center_iff]
  intro B
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, hc]
  exact (scalar_commute c (fun r ↦ Commute.all c r) _).eq.symm

/-- *$`\operatorname{Ad}` from $`\operatorname{Sp}(2n, \mathbb{R})` onto its image
$`\operatorname{Ad}(\operatorname{Sp}(2n, \mathbb{R}))` is a covering map.* It is proper and
surjective, hence a quotient map, and its kernel $`\{\pm 1\}` is finite, hence discrete. -/
theorem isCoveringMap_rangeRestrict_adjointMatrix :
    IsCoveringMap (adjointMatrix l).rangeRestrict := by
  have hcont : Continuous (adjointMatrix l).rangeRestrict :=
    continuous_adjointMatrix.subtype_mk _
  have hproper : IsProperMap (adjointMatrix l).rangeRestrict :=
    isProperMap_of_comp_of_inj hcont continuous_subtypeVal isProperMap_adjointMatrix
      Subtype.val_injective
  have hq := hproper.isClosedMap.isQuotientMap hcont (adjointMatrix l).rangeRestrict_surjective
  refine (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom ?_).isCoveringMap
  rw [MonoidHom.ker_rangeRestrict]
  exact finite_ker_adjointMatrix.isDiscrete

/-- $`\operatorname{Ad}(\operatorname{Sp}(2n, \mathbb{R}))` is path connected, as the continuous
image of $`\operatorname{Sp}(2n, \mathbb{R})`. -/
instance instPathConnectedSpaceRangeAdjointMatrix :
    PathConnectedSpace (adjointMatrix l).range :=
  (adjointMatrix l).rangeRestrict_surjective.pathConnectedSpace
    (continuous_adjointMatrix.subtype_mk _)

end TauCeti.GLSymplectic

namespace TauCeti.FiniteCartanMatrixModel

open GLSymplectic
open LieAlgebra.Symplectic (sp)

variable (l) in
/-- *The adjoint model of $`\operatorname{Sp}(2n, \mathbb{R})`*: the symplectic group is a finite
central cover of its adjoint image $`\operatorname{Ad}(\operatorname{Sp}(2n, \mathbb{R}))`, a
closed, transpose-stable, connected subgroup of $`\operatorname{GL}(N, \mathbb{R})` for the
Cartan-orthonormal basis of {lean}`sp l ℝ`, with covering homomorphism $`\operatorname{Ad}` and
kernel $`\{\pm 1\}`. The body is exposed so that the size {lean}`(symplecticAdjoint l).N` reduces to
{lean}`finrank ℝ (sp l ℝ)` and the covering homomorphism to $`\operatorname{Ad}`, as for
{name (scope := "TauCeti.Analysis.Matrix.Cartan.Closed.Symplectic")}`TauCeti.FiniteCartanMatrixModel.symplectic`.
-/
@[expose] def symplecticAdjoint : FiniteCartanMatrixModel (GLSymplectic l ℝ) where
  N := finrank ℝ (sp l ℝ)
  H := (adjointMatrix l).range
  isClosed := isClosed_range_adjointMatrix
  star_mem _ := star_mem_range_adjointMatrix
  finite_connectedComponents := inferInstance
  π := (adjointMatrix l).rangeRestrict
  isCoveringMap := isCoveringMap_rangeRestrict_adjointMatrix
  surjective := (adjointMatrix l).rangeRestrict_surjective
  finite_ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact finite_ker_adjointMatrix.to_subtype
  ker_le_center := by
    rw [MonoidHom.ker_rangeRestrict]
    exact ker_adjointMatrix_le_center

/-- The matrix group of the adjoint model is
$`\operatorname{Ad}(\operatorname{Sp}(2n, \mathbb{R}))`. -/
@[simp]
theorem symplecticAdjoint_H : (symplecticAdjoint l).H = (adjointMatrix l).range :=
  (rfl)

/-- The covering homomorphism of the adjoint model is $`\operatorname{Ad}`. -/
@[simp]
theorem coe_π_symplecticAdjoint_apply (A : GLSymplectic l ℝ) :
    ((symplecticAdjoint l).π A : GL (Fin (symplecticAdjoint l).N) ℝ) = adjointMatrix l A :=
  (rfl)

/-- *The maximal compact subgroup of the adjoint model is $`U(n)`*: the compact subgroup
$`K = \operatorname{Ad}^{-1}(\operatorname{Ad}(\operatorname{Sp}(2n, \mathbb{R})) \cap O(N))` of
{name}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint` is
$`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)`, the realified unitary group
({name}`TauCeti.GLSymplectic.inf_unitarySubgroup`).
-/
@[simp]
theorem compactSubgroup_symplecticAdjoint :
    (symplecticAdjoint l).compactSubgroup =
      (GLOrthogonal (l ⊕ l) ℝ).subgroupOf (GLSymplectic l ℝ) := by
  ext A
  rw [Subgroup.mem_subgroupOf, ← adjointMatrix_mem_GLOrthogonal_iff,
    GLOrthogonal.eq_unitarySubgroup, mem_compactSubgroup_iff]
  -- The size of the model is `finrank ℝ (sp l ℝ)` and its covering homomorphism is `Ad`, by
  -- definition (`coe_π_symplecticAdjoint_apply`).
  exact Iff.rfl

/-! ### Comparison with the direct Cartan decomposition -/

/-- *The Cartan automorphism of the adjoint model is the symplectic inverse transpose*: the generic
Cartan automorphism of {name}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, the lift of
$`h \mapsto (h^T)^{-1}` along $`\operatorname{Ad}` fixing
$`K = \operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)` pointwise, is
{name}`TauCeti.GLSymplectic.cartanInvolution`, $`A \mapsto (A^T)^{-1} = J A J^{-1}`. -/
@[simp]
theorem symplecticAdjoint_cartanInvolution :
    (symplecticAdjoint l).cartanInvolution = GLSymplectic.cartanInvolution := by
  refine MulEquiv.ext fun A ↦ congrFun ((symplecticAdjoint l).eq_cartanInvolution
    (θ := GLSymplectic.cartanInvolution) ?_ (fun A ↦ ?_) (fun k hk ↦ ?_)).symm A
  · -- `θ` is conjugation by `J`
    have h : (GLSymplectic.cartanInvolution : GLSymplectic l ℝ → GLSymplectic l ℝ) =
        fun A ↦ symJ l ℝ * A * (symJ l ℝ)⁻¹ :=
      funext cartanInvolution_apply
    rw [h]
    fun_prop
  · -- `Ad(θ A) = (Ad(A)ᵀ)⁻¹`, since `Ad(A)ᵀ = Ad((θ A)⁻¹)`
    have hstar : star (adjointMatrix l A) = adjointMatrix l (GLSymplectic.cartanInvolution A)⁻¹ :=
      Units.ext (by rw [Units.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, transpose_coe_adjointMatrix])
    have h : adjointMatrix l (GLSymplectic.cartanInvolution A) = (star (adjointMatrix l A))⁻¹ := by
      rw [hstar, map_inv, inv_inv]
    refine Subtype.ext ?_
    rw [Subgroup.coe_restrictStarInv_apply, coe_π_symplecticAdjoint_apply,
      coe_π_symplecticAdjoint_apply]
    -- `h` up to the size `(symplecticAdjoint l).N`, which is `finrank ℝ (sp l ℝ)` by definition
    exact h
  · -- the elements of `K` are orthogonal, so fixed by the inverse transpose
    rw [compactSubgroup_symplecticAdjoint, Subgroup.mem_subgroupOf,
      GLOrthogonal.mem_iff_inverseTranspose_eq] at hk
    exact Subtype.ext ((coe_cartanInvolution k).trans hk)

/-- The symplectic inverse transpose sends the lifted exponential $`\widetilde{\exp}(X)` of the
adjoint model to $`(\widetilde{\exp}(X))^{-1}`. -/
@[simp]
theorem cartanInvolution_coverExp_symplecticAdjoint
    (X : (symplecticAdjoint l).H.hermitianLieSubmodule) :
    GLSymplectic.cartanInvolution ((symplecticAdjoint l).coverExp X) =
      ((symplecticAdjoint l).coverExp X)⁻¹ := by
  rw [← symplecticAdjoint_cartanInvolution, cartanInvolution_coverExp]

/-- The symplectic inverse transpose sends $`k \cdot \widetilde{\exp}(X)` to
$`k \cdot (\widetilde{\exp}(X))^{-1}` in the adjoint model, for $`k \in K`. -/
@[simp]
theorem cartanInvolution_mul_coverExp_symplecticAdjoint
    (k : (symplecticAdjoint l).compactSubgroup)
    (X : (symplecticAdjoint l).H.hermitianLieSubmodule) :
    GLSymplectic.cartanInvolution ((k : GLSymplectic l ℝ) * (symplecticAdjoint l).coverExp X) =
      k * ((symplecticAdjoint l).coverExp X)⁻¹ := by
  rw [← symplecticAdjoint_cartanInvolution, cartanInvolution_mul_coverExp]

open scoped MatrixOrder in
/-- In the adjoint model, the lifted exponential $`\widetilde{\exp}(Y)` of every
$`Y \in \mathfrak{p}_H` is a positive semidefinite matrix. -/
theorem coe_coverExp_symplecticAdjoint_nonneg (Y : (symplecticAdjoint l).H.hermitianLieSubmodule) :
    0 ≤ ((((symplecticAdjoint l).coverExp Y : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) :
      Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  -- `exp~ Y = F F` for `F = exp~ (Y / 2)`, and `F` is symmetric because the Cartan automorphism
  -- `A ↦ (Aᵀ)⁻¹` inverts it
  set F := (symplecticAdjoint l).coverExp ((2 : ℝ)⁻¹ • Y) with hF
  have hY : (symplecticAdjoint l).coverExp Y = F * F := by
    rw [hF, ← coverExp_add_smul, ← two_mul, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul]
  -- `θ F = F⁻¹`, so `Fᵀ = ((θ F)⁻¹ : Matrix) = F`
  have hθ : GLSymplectic.cartanInvolution F = F⁻¹ := by
    rw [hF, cartanInvolution_coverExp_symplecticAdjoint]
  have hFt : ((F : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ = (F : GL (l ⊕ l) ℝ) := by
    rw [← coe_cartanInvolution_inv, hθ, Subgroup.coe_inv, inv_inv]
  have hstar : star ((F : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = (F : GL (l ⊕ l) ℝ) := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hFt]
  rw [hY, Subgroup.coe_mul, Units.val_mul]
  nth_rw 1 [← hstar]
  exact star_mul_self_nonneg _

open scoped MatrixOrder in
/-- The Cartan factorization $`A = k \cdot \widetilde{\exp}(Y)` of the adjoint model is the right
polar decomposition of the matrix {lean}`A`: $`k` is the orthogonal polar factor and
$`\widetilde{\exp}(Y) = \sqrt{A^T A}`. -/
private theorem symplecticAdjoint_cartanHomeomorph_symm_polar (A : GLSymplectic l ℝ) :
    Units.polarUnitary (A : GL (l ⊕ l) ℝ) =
        (((((symplecticAdjoint l).cartanHomeomorph.symm A).1 : GLSymplectic l ℝ) :
          GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∧
      CFC.sqrt (star ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
          ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)) =
        ((((symplecticAdjoint l).coverExp ((symplecticAdjoint l).cartanHomeomorph.symm A).2 :
          GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
  set p := (symplecticAdjoint l).cartanHomeomorph.symm A with hp
  -- the compact coordinate is an orthogonal matrix
  have hk : (((p.1 : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∈
      unitary (Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    -- forget that `p.1` lives in `K`, so that `K` can be rewritten to `Sp(2n, ℝ) ∩ O(2n)`
    have h := p.1.property
    generalize (p.1 : GLSymplectic l ℝ) = k at h ⊢
    rwa [compactSubgroup_symplecticAdjoint, Subgroup.mem_subgroupOf,
      GLOrthogonal.eq_unitarySubgroup, mem_unitarySubgroup_iff, Units.unitary_eq,
      Submonoid.mem_comap, Units.coeHom_apply] at h
  have hA : (((p.1 : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
      ((((symplecticAdjoint l).coverExp p.2 : GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) :
        Matrix (l ⊕ l) (l ⊕ l) ℝ) = ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, ← cartanHomeomorph_apply, hp,
      Homeomorph.apply_symm_apply]
  have h := (Units.mul_eq_iff_polarUnitary_eq_and_sqrt_star_mul_eq (A : GL (l ⊕ l) ℝ)
    (coe_coverExp_symplecticAdjoint_nonneg p.2) (v := ⟨_, hk⟩)).1 hA
  exact ⟨congrArg Subtype.val h.1, h.2⟩

/-- *The compact coordinate of the adjoint model is the orthogonal polar factor*: in the Cartan
decomposition $`K \times \mathfrak{p}_H \simeq_{t} \operatorname{Sp}(2n, \mathbb{R})` (a
homeomorphism) of {name}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, the $`K`-coordinate of
{lean}`A` is the orthogonal polar factor {lean}`TauCeti.GLSymplectic.polarUnitary A`, the unitary
coordinate of the direct Cartan decomposition
({name (scope := "TauCeti.Analysis.Matrix.Cartan.Realify.Basic")}`TauCeti.GLSymplectic.unitaryGroupEquivSymplecticInfOrthogonal_cartanHomeomorph_symm_apply_fst`).
-/
theorem coe_symplecticAdjoint_cartanHomeomorph_symm_apply_fst (A : GLSymplectic l ℝ) :
    (((symplecticAdjoint l).cartanHomeomorph.symm A).1 : GLSymplectic l ℝ) =
      Subgroup.inclusion inf_le_left (polarUnitary A) :=
  Subtype.ext (Units.ext ((symplecticAdjoint_cartanHomeomorph_symm_polar A).1.symm.trans
    (coe_polarUnitary A).symm))

open scoped MatrixOrder in
/-- *The symmetric coordinate of the adjoint model exponentiates to the positive polar factor*: for
the $`\mathfrak{p}_H`-coordinate $`Y` of {lean}`A` in the Cartan decomposition of
{name}`TauCeti.FiniteCartanMatrixModel.symplecticAdjoint`, the lifted exponential
$`\widetilde{\exp}(Y)` is the positive polar factor $`\sqrt{A^T A}` of {lean}`A`, the exponential of
the symmetric coordinate of the direct Cartan decomposition
({name (scope := "TauCeti.Analysis.Matrix.Cartan.Realify.Basic")}`TauCeti.GLSymplectic.coe_cartanHomeomorph_symm_apply_snd`).
-/
theorem coe_coverExp_symplecticAdjoint_cartanHomeomorph_symm_apply_snd (A : GLSymplectic l ℝ) :
    ((((symplecticAdjoint l).coverExp ((symplecticAdjoint l).cartanHomeomorph.symm A).2 :
      GLSymplectic l ℝ) : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) =
      CFC.sqrt (star ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) *
        ((A : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ)) :=
  (symplecticAdjoint_cartanHomeomorph_symm_polar A).2.symm


end TauCeti.FiniteCartanMatrixModel
