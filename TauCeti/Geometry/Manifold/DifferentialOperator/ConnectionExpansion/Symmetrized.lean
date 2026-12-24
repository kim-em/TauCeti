/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ConnectionExpansion.Symmetric
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetrize
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The expansion $`\sum A_j \circ \operatorname{Sym}^j \nabla^j` in the symmetrized covariant
derivatives

Let $`V` and $`W` be smooth real vector bundles over a finite-dimensional manifold $`M`, with a
smooth connection $`\nabla` on $`V` and a smooth connection $`\nabla^T` on the tangent bundle, for
instance the Levi-Civita connection of a Riemannian metric. The $`j`-th covariant derivative
$`\nabla^j \sigma` of a section $`\sigma` of $`V`
({name}`CovariantDerivative.iteratedCovariantDerivative`) is a section of the bundle
$`\operatorname{Mult}^j(TM, V)` of $`V`-valued covariant tensors of rank $`j`. In general it is not
symmetric: already for $`j = 2` its antisymmetric part involves the curvature of $`\nabla` and the
torsion of $`\nabla^T`. Its *symmetrization*

$`(\operatorname{Sym}^j \nabla^j \sigma)(x)(u_1, \ldots, u_j) = \frac{1}{j!} \sum_\tau (\nabla^j \sigma)(x)(u_{\tau(1)}, \ldots, u_{\tau(j)})`

({forward}`CovariantDerivative.symmetrizedIteratedCovariantDerivative`) is a smooth section of
$`\operatorname{Mult}^j(TM, V)`
({forward}`CovariantDerivative.contMDiff_symmetrizedIteratedCovariantDerivative`) with values in the
symmetric tensors $`\operatorname{Sym}^j(T\cdot M) \otimes V`
({forward}`CovariantDerivative.symmetrizedIteratedCovariantDerivative_mem_symmetric`). In degrees
$`0` and $`1` it is $`\nabla^j \sigma` itself, and in every degree it agrees with $`\nabla^j \sigma`
on the diagonal,
$`(\operatorname{Sym}^j \nabla^j \sigma)(u, \ldots, u) = (\nabla^j \sigma)(u, \ldots, u)`.

This file writes the expansion of a differential operator $`P : \Gamma(V) \to \Gamma(W)` of order at
most $`m` in Grothendieck's sense ({name}`TauCeti.differentialOperators`) through these symmetrized
derivatives:

$`(P \sigma)(x) = \sum_{j \le m} A_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))`

with the expansion coefficients $`A_j` of {name}`CovariantDerivative.expansionCoefficient`
({forward}`CovariantDerivative.apply_eq_sum_expansionCoefficient_symmetrizedIteratedCovariantDerivative`).
In this form the coefficients are unique as maps on the symmetric tensors, with no symmetry
assumption on the coefficients: for arbitrary linear maps
$`B_{j,x} \colon \operatorname{Mult}^j(T_xM, V_x) \to W_x`,
$`(P \sigma)(x) = \sum_{j \le m} B_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))` for all
$`\sigma` and $`x` exactly when every $`B_j` with $`j \le m` agrees with $`A_j` on the symmetric
tensors
({forward}`CovariantDerivative.forall_apply_eq_sum_symmetrizedIteratedCovariantDerivative_iff`). In
the expansion $`\sum B_j \circ \nabla^j` through the unsymmetrized derivatives, uniqueness needs the
coefficients themselves to be symmetric
({name}`CovariantDerivative.forall_sum_iteratedCovariantDerivative_eq_iff`). Conversely, every
operator of the form $`\sum_{j \le m} B_j \circ \operatorname{Sym}^j \nabla^j` has order at most
$`m` ({forward}`CovariantDerivative.mem_differentialOperators_of_forall_apply_eq_sum_symmetrized`),
and its principal symbol is $`\sigma(P)(\xi) v = B_{m,x}(\xi \otimes \cdots \otimes \xi \otimes v)`
({forward}`CovariantDerivative.sectionPrincipalSymbol_eq_of_forall_apply_eq_sum_symmetrized`): the
top coefficient on the symmetric tensors $`\xi \otimes \cdots \otimes \xi \otimes v` is the
principal symbol, whichever connections are used.

All of this follows from the expansion through $`\nabla^j` because the coefficients there are
invariant under permuting the arguments of a tensor
({name}`CovariantDerivative.expansionCoefficient_domDomCongr`), so that they take the same value on
a tensor and on its symmetrization
({name}`ContinuousMultilinearMap.map_symmetrize_of_forall_domDomCongr`), while
$`B \circ \operatorname{Sym}` is invariant under permuting the arguments for every $`B`
({name}`ContinuousMultilinearMap.symmetrize_domDomCongr`).

## Main definitions

* {forward}`CovariantDerivative.symmetrizedIteratedCovariantDerivative` with arguments covT, cov, j
  and σ: the symmetrized covariant derivative $`\operatorname{Sym}^j \nabla^j \sigma`.

## Main results

* {forward}`CovariantDerivative.contMDiff_symmetrizedIteratedCovariantDerivative`:
  $`\operatorname{Sym}^j \nabla^j \sigma` is a smooth section of $`\operatorname{Mult}^j(TM, V)`.
* {forward}`CovariantDerivative.symmetrizedIteratedCovariantDerivative_mem_symmetric`: its values
  are symmetric tensors.
* {forward}`CovariantDerivative.apply_eq_sum_expansionCoefficient_symmetrizedIteratedCovariantDerivative`:
  the expansion
  $`(P \sigma)(x) = \sum_{j \le m} A_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))`.
* {forward}`CovariantDerivative.forall_sum_apply_symmetrizedIteratedCovariantDerivative_eq_iff`,
  {forward}`CovariantDerivative.forall_apply_eq_sum_symmetrizedIteratedCovariantDerivative_iff`:
  uniqueness of the coefficients on the symmetric tensors.
* {forward}`CovariantDerivative.mem_differentialOperators_of_forall_apply_eq_sum_symmetrized`,
  {forward}`CovariantDerivative.sectionPrincipalSymbol_eq_of_forall_apply_eq_sum_symmetrized`: an
  operator $`\sum_{j \le m} B_j \circ \operatorname{Sym}^j \nabla^j` has order at most $`m` and
  principal symbol $`B_m(\xi \otimes \cdots \otimes \xi \otimes \cdot)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §§12, 19 (jets and linear differential operators between vector bundles).
-/

public section

noncomputable section

open Bundle TauCeti ContinuousMultilinearMap
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V)

/-! ### The symmetrized covariant derivatives -/

/-- The *symmetrized covariant derivative* $`\operatorname{Sym}^j \nabla^j \sigma` of a section
{lean}`σ` of {lean}`V`: at each point, the symmetrization
$`\frac{1}{j!} \sum_\tau (\nabla^j \sigma)(x)(u_{\tau(1)}, \ldots, u_{\tau(j)})` of the {lean}`j`-th
covariant derivative $`\nabla^j \sigma` for the connections $`\nabla` on {lean}`V` and $`\nabla^T`
on $`TM`. Its values are symmetric tensors, in $`\operatorname{Sym}^j(T\cdot M) \otimes V`. -/
def symmetrizedIteratedCovariantDerivative (j : ℕ) (σ : Π x : M, V x) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) :=
  symmetrize ℝ (Fin j) (TangentSpace I x) (V x) (iteratedCovariantDerivative covT cov j σ x)

theorem symmetrizedIteratedCovariantDerivative_def (j : ℕ) (σ : Π x : M, V x) (x : M) :
    symmetrizedIteratedCovariantDerivative covT cov j σ x =
      symmetrize ℝ (Fin j) (TangentSpace I x) (V x)
        (iteratedCovariantDerivative covT cov j σ x) :=
  (rfl)

/-- The symmetrized covariant derivative is symmetric: its values are symmetric tensors. -/
@[simp]
theorem symmetrizedIteratedCovariantDerivative_mem_symmetric (j : ℕ) (σ : Π x : M, V x) (x : M) :
    symmetrizedIteratedCovariantDerivative covT cov j σ x ∈
      symmetric ℝ (TangentSpace I x) (V x) (Fin j) := by
  rw [symmetrizedIteratedCovariantDerivative_def]
  exact symmetrize_mem_symmetric _

/-- In degree $`0` there is nothing to symmetrize:
$`\operatorname{Sym}^0 \nabla^0 \sigma = \nabla^0 \sigma`, the value of {lean}`σ`. -/
@[simp]
theorem symmetrizedIteratedCovariantDerivative_zero (σ : Π x : M, V x) :
    symmetrizedIteratedCovariantDerivative covT cov 0 σ =
      iteratedCovariantDerivative covT cov 0 σ :=
  funext fun _ ↦ by
    rw [symmetrizedIteratedCovariantDerivative_def, symmetrize_eq_self_of_subsingleton]

/-- In degree $`1` there is nothing to symmetrize:
$`\operatorname{Sym}^1 \nabla\sigma = \nabla\sigma`. -/
@[simp]
theorem symmetrizedIteratedCovariantDerivative_one (σ : Π x : M, V x) :
    symmetrizedIteratedCovariantDerivative covT cov 1 σ =
      iteratedCovariantDerivative covT cov 1 σ :=
  funext fun _ ↦ by
    rw [symmetrizedIteratedCovariantDerivative_def, symmetrize_eq_self_of_subsingleton]

/-- On the diagonal the symmetrized covariant derivative agrees with the covariant derivative:
$`(\operatorname{Sym}^j \nabla^j \sigma)(x)(u, \ldots, u) = (\nabla^j \sigma)(x)(u, \ldots, u)`. -/
@[simp]
theorem symmetrizedIteratedCovariantDerivative_apply_const (j : ℕ) (σ : Π x : M, V x) (x : M)
    (u : TangentSpace I x) :
    symmetrizedIteratedCovariantDerivative covT cov j σ x (fun _ ↦ u) =
      iteratedCovariantDerivative covT cov j σ x (fun _ ↦ u) := by
  rw [symmetrizedIteratedCovariantDerivative_def, symmetrize_apply_const]

/-- A sum $`\sum_{j \le m} B_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))` is the sum
$`\sum_{j \le m} (B_{j,x} \circ \operatorname{Sym})((\nabla^j \sigma)(x))` of the coefficients
$`B_j \circ \operatorname{Sym}` applied to the unsymmetrized covariant derivatives.
-/
private theorem sum_symmetrizedIteratedCovariantDerivative_eq {m : ℕ}
    (B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (σ : Π x : M, V x) (x : M) :
    ∑ j ∈ Finset.range (m + 1), B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x) =
      ∑ j ∈ Finset.range (m + 1),
        (B j x ∘ₗ (symmetrize ℝ (Fin j) (TangentSpace I x) (V x)).toLinearMap)
          (iteratedCovariantDerivative covT cov j σ x) := by
  simp only [symmetrizedIteratedCovariantDerivative_def, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

variable [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative covT ∞]
  [ContMDiffCovariantDerivative cov ∞]

/-- *The symmetrized covariant derivative is smooth*: $`\operatorname{Sym}^j \nabla^j \sigma` is a
smooth section of the bundle $`\operatorname{Mult}^j(TM, V)`, for a smooth section {lean}`σ` of
{lean}`V`. -/
theorem contMDiff_symmetrizedIteratedCovariantDerivative (j : ℕ) (σ : Cₛ^∞⟮I; F, V⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
        (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I y) (V y)) x
        (symmetrizedIteratedCovariantDerivative covT cov j σ x)) := by
  simp_rw [symmetrizedIteratedCovariantDerivative_def]
  exact contMDiff_totalSpace_symmetrize.comp
    (contMDiff_iteratedCovariantDerivative covT cov (by simpa using σ.contMDiff) j)

/-! ### Uniqueness on the symmetric tensors -/

/-- *Uniqueness of the coefficients of $`\sum_{j \le m} B_j \circ \operatorname{Sym}^j \nabla^j` on
the symmetric tensors.* Let $`B_{j,x}` and $`B'_{j,x}` be any linear maps
$`\operatorname{Mult}^j(T_xM, V_x) \to W_x` at an interior point {lean}`x`. Then
$`\sum_{j \le m} B_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x)) = \sum_{j \le m} B'_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))`
for all smooth sections $`\sigma` if and only if $`B_{j,x}` and $`B'_{j,x}` agree on the symmetric
tensors for all $`j \le m`. No symmetry of the coefficients is assumed. -/
theorem forall_sum_apply_symmetrizedIteratedCovariantDerivative_eq_iff [FiniteDimensional ℝ F]
    {x : M} (hx : I.IsInteriorPoint x) {m : ℕ}
    {B B' : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x} :
    (∀ σ : Cₛ^∞⟮I; F, V⟯,
      ∑ j ∈ Finset.range (m + 1), B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x) =
        ∑ j ∈ Finset.range (m + 1),
          B' j x (symmetrizedIteratedCovariantDerivative covT cov j σ x)) ↔
      ∀ j ≤ m, ∀ a ∈ symmetric ℝ (TangentSpace I x) (V x) (Fin j), B j x a = B' j x a := by
  simp_rw [sum_symmetrizedIteratedCovariantDerivative_eq,
    ← comp_symmetrize_eq_comp_symmetrize_iff (L := B _ x) (L' := B' _ x)]
  -- The coefficients `B_j ∘ Sym` are invariant under permuting the arguments of a tensor.
  exact forall_sum_apply_iteratedCovariantDerivative_eq_iff covT cov
    (A := fun j y ↦ B j y ∘ₗ (symmetrize ℝ (Fin j) (TangentSpace I y) (V y)).toLinearMap)
    (B := fun j y ↦ B' j y ∘ₗ (symmetrize ℝ (Fin j) (TangentSpace I y) (V y)).toLinearMap)
    hx (fun _ _ _ _ ↦ by simp) fun _ _ _ _ ↦ by simp

/-! ### Operators of the form $`\sum B_j \circ \operatorname{Sym}^j \nabla^j` -/

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W]
  [VectorBundle ℝ F' W]

/-- *Operators of the form $`\sum_{j \le m} B_j \circ \operatorname{Sym}^j \nabla^j` have order at
most {lean}`m`.* If
$`(Q \sigma)(x) = \sum_{j \le m} B_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))` for all smooth
sections $`\sigma`, for any fibrewise linear maps
$`B_{j,x} \colon \operatorname{Mult}^j(T_xM, V_x) \to W_x`, then {lean}`Q` is a differential
operator of order at most {lean}`m`. -/
theorem mem_differentialOperators_of_forall_apply_eq_sum_symmetrized {m : ℕ}
    {Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
    (B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ x, Q σ x = ∑ j ∈ Finset.range (m + 1),
      B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x)) :
    Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m :=
  mem_differentialOperators_of_forall_apply_eq_sum covT cov _ fun σ x ↦ by
    rw [h, sum_symmetrizedIteratedCovariantDerivative_eq]

/-- *The principal symbol of $`\sum_{j \le m} B_j \circ \operatorname{Sym}^j \nabla^j`.* If an
operator {lean}`P` of order at most {lean}`m` satisfies
$`(P \sigma)(x) = \sum_{j \le m} B_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))` for all smooth
sections $`\sigma` at an interior point {lean}`x`, then its principal symbol at {lean}`x` is
$`\sigma(P)(\xi) v = B_{m,x}(\xi \otimes \cdots \otimes \xi \otimes v)`, the top coefficient applied
to the symmetric tensor $`(u_1, \ldots, u_m) \mapsto \xi(u_1) \cdots \xi(u_m) v`. -/
theorem sectionPrincipalSymbol_eq_of_forall_apply_eq_sum_symmetrized [FiniteDimensional ℝ F]
    {m : ℕ} {x : M} (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x)
    (h : ∀ σ, (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x = ∑ j ∈ Finset.range (m + 1),
      B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x))
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx P ξ v =
      B m x ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap
        fun _ ↦ ξ) := by
  rw [sectionPrincipalSymbol_eq_of_forall_apply_eq_sum covT cov P _
    (fun σ ↦ by rw [h, sum_symmetrizedIteratedCovariantDerivative_eq]) hx ξ v,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    symmetrize_eq_self_iff.2 (mkPiRing_compContinuousLinearMap_const_mem_symmetric ξ v)]

/-! ### The expansion of a differential operator -/

variable [FiniteDimensional ℝ F] [BoundarylessManifold I M]

/-- *The expansion of a differential operator in the symmetrized covariant derivatives.* For an
operator {lean}`P` of order at most {lean}`m` and smooth connections $`\nabla` on {lean}`V` and
$`\nabla^T` on the tangent bundle,
$`(P \sigma)(x) = \sum_{j \le m} A_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))`, where $`A_j`
are the expansion coefficients of {lean}`P` ({name}`CovariantDerivative.expansionCoefficient`),
smooth bundle maps whose top member $`A_m` is the leading coefficient of {lean}`P`. -/
theorem apply_eq_sum_expansionCoefficient_symmetrizedIteratedCovariantDerivative {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x = ∑ j ∈ Finset.range (m + 1),
      cov.expansionCoefficient covT P j x
        (symmetrizedIteratedCovariantDerivative covT cov j σ x) := by
  rw [apply_eq_sum_expansionCoefficient cov covT P σ x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- The coefficients are invariant under permuting arguments, so they only see `Sym`.
  rw [symmetrizedIteratedCovariantDerivative_def,
    map_symmetrize_of_forall_domDomCongr _ (cov.expansionCoefficient_domDomCongr covT P j x)]

/-- *Characterization of the coefficients of
$`\sum_{j \le m} B_j \circ \operatorname{Sym}^j \nabla^j`.* For an operator {lean}`P` of order at
most {lean}`m` and any linear maps $`B_{j,x} \colon \operatorname{Mult}^j(T_xM, V_x) \to W_x`,
$`(P \sigma)(x) = \sum_{j \le m} B_{j,x}((\operatorname{Sym}^j \nabla^j \sigma)(x))` for all smooth
sections $`\sigma` and points $`x` exactly when, for every $`j \le m`, $`B_j` agrees on the
symmetric tensors $`\operatorname{Sym}^j(T\cdot M) \otimes V` with the expansion coefficient $`A_j`
of {lean}`P` ({name}`CovariantDerivative.expansionCoefficient`). -/
theorem forall_apply_eq_sum_symmetrizedIteratedCovariantDerivative_iff {m : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {B : ∀ (j : ℕ) (x : M),
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x} :
    (∀ (σ : Cₛ^∞⟮I; F, V⟯) (x : M), (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
        ∑ j ∈ Finset.range (m + 1),
          B j x (symmetrizedIteratedCovariantDerivative covT cov j σ x)) ↔
      ∀ j ≤ m, ∀ (x : M), ∀ a ∈ symmetric ℝ (TangentSpace I x) (V x) (Fin j),
        B j x a = cov.expansionCoefficient covT P j x a := by
  simp_rw [apply_eq_sum_expansionCoefficient_symmetrizedIteratedCovariantDerivative covT cov P,
    eq_comm (a := ∑ j ∈ Finset.range (m + 1), cov.expansionCoefficient covT P j _ _)]
  refine ⟨fun h j hj x ↦ ?_, fun h σ x ↦ ?_⟩
  · exact (forall_sum_apply_symmetrizedIteratedCovariantDerivative_eq_iff covT cov
      BoundarylessManifold.isInteriorPoint).1 (h · x) j hj
  · exact (forall_sum_apply_symmetrizedIteratedCovariantDerivative_eq_iff covT cov
      BoundarylessManifold.isInteriorPoint).2 (fun j hj ↦ h j hj x) σ


end CovariantDerivative
