/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Cylinder.Manifold
public import TauCeti.Geometry.Manifold.RegularValue.Component
public import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# Liouville tori as open submanifolds of regular fibres

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M` of dimension $`2n`, and let
$`F : M \to (\iota \to \mathbb{R})`, $`|\iota| = n`, be a smooth family of pairwise
Poisson-commuting functions. Let $`L` be the connected component of a point $`x` in its level
$`F^{-1}(F x)`, and suppose that $`L` consists of regular points of $`F`; other components of the
level need not be regular. Then $`L` is an open subset of the regular fibre over $`F(x)` of the
restriction of $`F` to any open set $`U` of regular points containing it, for instance the open set
of all regular points of $`F`, and so it carries the smooth structure of an open submanifold of that
regular fibre ({name}`TauCeti.regularFiberComponent`).

This file shows that the Liouville–Arnold identification of $`L` with $`\mathbb{R}^n / \Lambda` is a
diffeomorphism for this smooth structure. When the Hamiltonian vector fields are complete, their
flows generate an action $`v \cdot y` of $`\iota \to \mathbb{R}` on $`M`, the stabilizer $`\Lambda`
of $`x` is discrete, and the orbit map descends to a diffeomorphism

{forward}`TauCeti.SmoothTwoForm.IsSymplectic.quotientHamiltonianFlowStabilizerDiffeomorph`, a smooth
diffeomorphism $`(\iota \to \mathbb{R}) / \Lambda \simeq_{m} L`, $`[v] \mapsto v \cdot x`.

It is obtained from the Lagrangian embedding $`[v] \mapsto v \cdot x` of
$`(\iota \to \mathbb{R}) / \Lambda` into $`M` with range $`L`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.isLagrangianEmbedding_ofQuotientHamiltonianFlowStabilizer`):
a smooth embedding onto $`L` is a diffeomorphism onto this open submanifold of the regular fibre
({name}`Manifold.IsSmoothEmbedding.regularFiberComponentDiffeomorph`).

Without any compactness, the discrete stabilizer $`\Lambda` has some rank $`r \le n`, and a real
basis of $`\iota \to \mathbb{R}` adapted to $`\Lambda` identifies
$`(\iota \to \mathbb{R}) / \Lambda` with the cylinder
$`(\mathbb{R} / \mathbb{Z})^r \times \mathbb{R}^{n-r}` as manifolds
({name}`Module.Basis.orbitRelQuotientCylinderDiffeomorph`). So a regular component of a level of a
system with complete Hamiltonian vector fields is diffeomorphic to such a cylinder
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.nonempty_diffeomorph_regularFiberComponent_unitAddTorus_prod`),
the smooth form of
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Torus")}`TauCeti.SmoothTwoForm.IsSymplectic.nonempty_homeomorph_unitAddTorus_prod`.

When $`L` is compact no completeness is needed: then the Hamiltonian flows still act on $`L`, their
stabilizer $`\Lambda` is a full lattice, and $`L` is diffeomorphic to the torus
$`(\iota \to \mathbb{R}) / \Lambda`. This smooth form of the Liouville–Arnold theorem on a single
compact regular component of a level is proved in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.CompactComponent`.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.quotientHamiltonianFlowStabilizerDiffeomorph`: the
  diffeomorphism $`(\iota \to \mathbb{R}) / \Lambda \simeq L`, $`[v] \mapsto v \cdot x`, for
  complete Hamiltonian vector fields.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.coe_quotientHamiltonianFlowStabilizerDiffeomorph_apply`:
  the diffeomorphism is the descended orbit map, sending the class of $`v` to $`v \cdot x`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.nonempty_diffeomorph_regularFiberComponent_unitAddTorus_prod`:
  for complete Hamiltonian vector fields, a regular component of a level whose stabilizer has rank
  $`r` is diffeomorphic to the cylinder $`(\mathbb{R} / \mathbb{Z})^r \times \mathbb{R}^{n-r}`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49 (compact connected regular levels are tori).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.4 (the Arnold–Liouville theorem).
-/

public section

noncomputable section

open Function Set Module TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type*} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))
  {U : Opens M} (hU : ∀ y : U, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)

/-- The model space of the regular fibres of `F`, of dimension `dim M - |ι|`. -/
local notation "Fib" => Fin (finrank ℝ E - finrank ℝ (ι → ℝ)) → ℝ

include hσ hF hcomm hc

/-- *Liouville tori are diffeomorphic to $`\mathbb{R}^n / \Lambda`.* On a manifold of dimension
$`2 \cdot |\iota|`, let the connected component $`L` of {lean}`x` in its level $`F^{-1}(F x)` lie in
an open set {lean}`U` of regular points of {lean}`F`. The orbit map $`[v] \mapsto v \cdot x` of the
Hamiltonian flow action is a diffeomorphism of the quotient $`(\iota \to \mathbb{R}) / \Lambda` by
the stabilizer $`\Lambda` of {lean}`x` onto $`L`, with its structure of an open submanifold of the
regular fibre over {lean}`F x` of the restriction of {lean}`F` to {lean}`U`
({name}`TauCeti.regularFiberComponent`). The stabilizer of a regular point is discrete
({name}`discreteTopology_hamiltonianFlowStabilizer`). -/
def quotientHamiltonianFlowStabilizerDiffeomorph (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M} (hLU : connectedComponentIn (F ⁻¹' {F x}) x ⊆ U)
    [DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x)] :
    letI := regularFiberComponentChartedSpace (x := x) (by simp) hF
      BoundarylessManifold.isInteriorPoint hU
    AddAction.orbitRel.Quotient (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule
        (ι → ℝ) ≃ₘ⟮𝓘(ℝ, ι → ℝ), 𝓘(ℝ, Fib)⟯
      regularFiberComponent (by simp) hF BoundarylessManifold.isInteriorPoint hU hLU :=
  have hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y :=
    fun y hy ↦ hU ⟨y, hLU hy⟩
  (hσ.isSmoothEmbedding_ofQuotientHamiltonianFlowStabilizer hF hcomm hc hdim
    hreg).regularFiberComponentDiffeomorph _ hF _ hU hLU
      (hσ.range_ofQuotientHamiltonianFlowStabilizer hF hcomm hc hdim hreg)

/-- The diffeomorphism $`(\iota \to \mathbb{R}) / \Lambda \simeq L` is the descended orbit map
$`[v] \mapsto v \cdot x`; with {name}`ofQuotientHamiltonianFlowStabilizer_mk` it sends the class of
$`v` to $`v \cdot x`. -/
@[simp]
theorem coe_quotientHamiltonianFlowStabilizerDiffeomorph_apply
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hLU : connectedComponentIn (F ⁻¹' {F x}) x ⊆ U)
    [DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x)]
    (p : AddAction.orbitRel.Quotient (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule
      (ι → ℝ)) :
    letI := regularFiberComponentChartedSpace (x := x) (by simp) hF
      BoundarylessManifold.isInteriorPoint hU
    (((hσ.quotientHamiltonianFlowStabilizerDiffeomorph hF hcomm hc hU hdim hLU p :
      {y : U // F y = F x}) : U) : M) = hσ.ofQuotientHamiltonianFlowStabilizer hF hcomm hc x p :=
  Manifold.IsSmoothEmbedding.coe_regularFiberComponentDiffeomorph_apply _ hF _ hU hLU _ _ p

/-- The inverse of the diffeomorphism $`(\iota \to \mathbb{R}) / \Lambda \simeq L` sends a point
$`y` of $`L` to the class of any $`v` with $`v \cdot x = y`. -/
@[simp]
theorem ofQuotientHamiltonianFlowStabilizer_quotientHamiltonianFlowStabilizerDiffeomorph_symm_apply
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hLU : connectedComponentIn (F ⁻¹' {F x}) x ⊆ U)
    [DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x)]
    (z : regularFiberComponent (by simp) hF BoundarylessManifold.isInteriorPoint hU hLU) :
    letI := regularFiberComponentChartedSpace (x := x) (by simp) hF
      BoundarylessManifold.isInteriorPoint hU
    hσ.ofQuotientHamiltonianFlowStabilizer hF hcomm hc x
        ((hσ.quotientHamiltonianFlowStabilizerDiffeomorph hF hcomm hc hU hdim hLU).symm z) =
      (((z : {y : U // F y = F x}) : U) : M) :=
  Manifold.IsSmoothEmbedding.apply_regularFiberComponentDiffeomorph_symm_apply _ hF _ hU hLU _ _ z

/-- *Regular components of a level are cylinders $`T^r \times \mathbb{R}^{n-r}`.* On a manifold of
dimension $`2n`, $`n = |\iota|`, let the Hamiltonian vector fields of {lean}`F` be complete, and let
the connected component $`L` of {lean}`x` in its level $`F^{-1}(F x)` lie in an open set {lean}`U`
of regular points of {lean}`F`. If the stabilizer $`\Lambda` of {lean}`x` in the Hamiltonian flow
action has rank $`r`, then $`L`, with its structure of an open submanifold of the regular fibre over
{lean}`F x` of the restriction of {lean}`F` to {lean}`U` ({name}`TauCeti.regularFiberComponent`), is
diffeomorphic to the cylinder $`(\mathbb{R} / \mathbb{Z})^r \times \mathbb{R}^{n-r}`. No compactness
is assumed. -/
theorem nonempty_diffeomorph_regularFiberComponent_unitAddTorus_prod
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hLU : connectedComponentIn (F ⁻¹' {F x}) x ⊆ U) :
    letI := regularFiberComponentChartedSpace (x := x) (by simp) hF
      BoundarylessManifold.isInteriorPoint hU
    Nonempty (regularFiberComponent (by simp) hF BoundarylessManifold.isInteriorPoint hU hLU
      ≃ₘ⟮𝓘(ℝ, Fib), (ModelWithCorners.pi fun _ : Fin (finrank ℤ
          (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule) ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, Fin (Fintype.card ι -
          finrank ℤ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule) → ℝ)⟯
      UnitAddTorus (Fin (finrank ℤ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule)) ×
        (Fin (Fintype.card ι -
          finrank ℤ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule) → ℝ)) := by
  let := regularFiberComponentChartedSpace (x := x) (by simp) hF
    BoundarylessManifold.isInteriorPoint hU
  have : DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x) :=
    hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
      (hU ⟨x, hLU (mem_connectedComponentIn (by simp))⟩)
  -- A real basis of `ι → ℝ` whose first `r` vectors span `Λ` over `ℤ`, reindexed so that its
  -- complementary vectors are indexed by `Fin (|ι| - r)`.
  obtain ⟨B, hB⟩ :=
    (hσ.hamiltonianFlowStabilizer hF hcomm hc x).exists_basis_span_range_comp_inl_eq
  let B' := B.reindex (Equiv.sumCongr (Equiv.refl _)
    (finCongr (by rw [finrank_fintype_fun_eq_card])))
  have hL : (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule =
      Submodule.span ℤ (range (B' ∘ Sum.inl)) := by
    have hB' : B' ∘ Sum.inl = B ∘ Sum.inl := by
      funext i
      simp [B']
    rw [hB']
    exact (congrArg AddSubgroup.toIntSubmodule hB).symm
  exact ⟨(hσ.quotientHamiltonianFlowStabilizerDiffeomorph hF hcomm hc hU hdim hLU).symm.trans
    (B'.orbitRelQuotientCylinderDiffeomorph hL ∞)⟩

end IsSymplectic

end SmoothTwoForm

end TauCeti
