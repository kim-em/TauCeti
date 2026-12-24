/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Density

import TauCeti.LinearAlgebra.LinearPMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak exterior derivative and codifferential on $`L^2` forms

A linear map $`T` between compactly supported smooth forms defines a densely defined partial linear
map {forward}`TauCeti.compactlySupportedForms.toL2Operator` applied to $`T` between the spaces
$`L^2\Omega^k(M)` of square-integrable forms, whose domain is the image of the compactly supported
smooth forms. For the exterior derivative $`d` and the codifferential $`d^*` these are the unbounded
operators of the $`L^2` de Rham complex on their smallest natural domain.

Their adjoints are the *weak* operators of distribution theory:

* {forward}`TauCeti.L2Form.weakExtDeriv` for an orientation $`o` and a dimension hypothesis hkl, the
  adjoint of the codifferential on compactly supported smooth forms: $`d\omega = \eta` weakly when
  $`\langle \eta, \beta \rangle = \langle \omega, d^*\beta \rangle` for every compactly supported
  smooth form $`\beta` ({forward}`TauCeti.L2Form.mem_graph_weakExtDeriv_iff`);
* {forward}`TauCeti.L2Form.weakCodifferential` applied to $`I`, $`M` and $`k`, the adjoint of the
  exterior derivative on compactly supported smooth forms: $`d\cdot\omega = \eta` weakly when
  $`\langle \eta, \alpha \rangle = \langle \omega, d\alpha \rangle` for every compactly supported
  smooth form $`\alpha` ({forward}`TauCeti.L2Form.mem_graph_weakCodifferential_iff`).

As adjoints they are closed, and on an oriented boundaryless manifold they are densely defined and
extend $`d` and $`d^*` on compactly supported smooth forms, because $`d^*` is formally adjoint to
$`d` there ({name}`TauCeti.compactlySupportedForms.inner_toL2Form_mextDerivₗ`). In particular $`d`
on compactly supported smooth forms is closable
({forward}`TauCeti.L2Form.isClosable_toL2Operator_mextDerivₗ`), and so is $`d^*`
({forward}`TauCeti.L2Form.isClosable_toL2Operator_codifferential`). These facts hold for any
formally adjoint pair $`T`, $`S` of operators on compactly supported smooth forms: the adjoint of
{forward}`TauCeti.compactlySupportedForms.toL2Operator` applied to $`T` is densely defined and
extends {forward}`TauCeti.compactlySupportedForms.toL2Operator` applied to $`S`
({forward}`TauCeti.compactlySupportedForms.toL2Operator_le_adjoint_toL2Operator`), and
{forward}`TauCeti.compactlySupportedForms.toL2Operator` applied to $`T` is closable
({forward}`TauCeti.compactlySupportedForms.isClosable_toL2Operator`), and the composite
$`A^\dagger A` of $`A = (\operatorname{toL2Operator}(T))^\dagger` with its adjoint extends
$`T \circ S`
({forward}`TauCeti.compactlySupportedForms.toL2Form_mem_graph_adjointComp_adjoint_toL2Operator`).
The weak exterior derivative still squares to zero on smooth exact forms
({forward}`TauCeti.L2Form.range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv`), so these operators
form a Hilbert complex, whose Hodge decomposition is in
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.L2Form.HodgeDecomposition`. A compactly
supported smooth form is weakly closed or weakly coclosed exactly when it is closed or coclosed
({forward}`TauCeti.L2Form.toL2Form_mem_ker_weakExtDeriv_iff`,
{forward}`TauCeti.L2Form.toL2Form_mem_ker_weakCodifferential_iff`).

The weak codifferential is defined without an orientation, for a continuous metric; the weak
exterior derivative is defined through the codifferential of an orientation $`o`. On a manifold
with boundary the compactly supported test forms need not vanish on the boundary, so there these
adjoints also impose a boundary condition; the results relating them to $`d` and $`d^*` assume a
boundaryless manifold.

## Main definitions

* {forward}`TauCeti.compactlySupportedForms.toL2Operator`: the partial linear map on $`L^2` forms
  induced by a linear map of compactly supported smooth forms.
* {forward}`TauCeti.L2Form.weakExtDeriv`: the weak exterior derivative
  $`L^2\Omega^k(M) \to L^2\Omega^{k+1}(M)`.
* {forward}`TauCeti.L2Form.weakCodifferential`: the weak codifferential
  $`L^2\Omega^{k+1}(M) \to L^2\Omega^k(M)`.

## References

* K. Kodaira, _Harmonic fields in Riemannian manifolds (generalized potential theory)_, Ann. of
  Math. 50 (1949), 587–665.
* J. Brüning, M. Lesch, _Hilbert complexes_, J. Funct. Anal. 108 (1992), §3.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace LinearPMap

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {k k' : ℕ}

/-! ### Partial operators on $`L^2` forms from operators on compactly supported forms -/

namespace compactlySupportedForms

section Operator

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (T : compactlySupportedForms I M k →ₗ[ℝ] compactlySupportedForms I M k')

/-- The partial linear map $`L^2\Omega^k(M) \to L^2\Omega^{k'}(M)` induced by a linear map {lean}`T`
of compactly supported smooth forms: its domain is the image of the compactly supported smooth
{lean}`k`-forms in $`L^2\Omega^k(M)`, and it sends the class of $`\alpha` to the class of
$`T \alpha`. -/
def toL2Operator : L2Form I M k →ₗ.[ℝ] L2Form I M k' :=
  (toL2Form I M k).domainOperator (toL2Form I M k' ∘ₗ T) toL2Form_injective

/-- The domain of {lean}`toL2Operator T` is the image of the compactly supported smooth forms. -/
@[simp]
theorem domain_toL2Operator : (toL2Operator T).domain = LinearMap.range (toL2Form I M k) :=
  LinearMap.domain_domainOperator _ _ _

/-- The class of a compactly supported smooth form lies in the domain of {lean}`toL2Operator T`. -/
theorem toL2Form_mem_domain_toL2Operator (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (toL2Operator T).domain :=
  LinearMap.apply_mem_domain_domainOperator _ _ _ α

/-- {lean}`toL2Operator T` sends the class of a compactly supported smooth form {lean}`α` to the
class of {lean}`T α`. -/
@[simp]
theorem toL2Operator_apply (α : compactlySupportedForms I M k)
    (h : toL2Form I M k α ∈ (toL2Operator T).domain) :
    toL2Operator T ⟨toL2Form I M k α, h⟩ = toL2Form I M k' (T α) :=
  LinearMap.domainOperator_apply_mk _ _ _ α h

/-- The graph of {lean}`toL2Operator T` consists of the pairs of classes of $`\alpha` and
$`T \alpha`. -/
theorem mem_graph_toL2Operator_iff {u : L2Form I M k} {v : L2Form I M k'} :
    (u, v) ∈ (toL2Operator T).graph ↔
      ∃ α, toL2Form I M k α = u ∧ toL2Form I M k' (T α) = v :=
  LinearMap.mem_graph_domainOperator_iff _ _ _

/-- The range of {lean}`toL2Operator T` is the image of the classes of $`T \alpha`. -/
theorem range_toL2Operator :
    LinearMap.range (toL2Operator T).toFun = LinearMap.range (toL2Form I M k' ∘ₗ T) :=
  LinearMap.range_domainOperator _ _ _

/-- If {lean}`T` and {lean}`S` are formally adjoint for the $`L^2` inner product on compactly
supported smooth forms, then so are the partial linear maps they induce. -/
theorem isFormalAdjoint_toL2Operator
    {S : compactlySupportedForms I M k' →ₗ[ℝ] compactlySupportedForms I M k}
    (h : ∀ α β, ⟪toL2Form I M k' (T α), toL2Form I M k' β⟫_ℝ =
      ⟪toL2Form I M k α, toL2Form I M k (S β)⟫_ℝ) :
    (toL2Operator T).IsFormalAdjoint (toL2Operator S) :=
  LinearMap.isFormalAdjoint_domainOperator_iff.2 h

end Operator

section Adjoint

variable [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] (T : compactlySupportedForms I M k →ₗ[ℝ] compactlySupportedForms I M k')

/-- {lean}`toL2Operator T` is densely defined, since compactly supported smooth forms are dense in
$`L^2`. -/
theorem dense_domain_toL2Operator :
    Dense ((toL2Operator T).domain : Set (L2Form I M k)) := by
  rw [domain_toL2Operator, LinearMap.coe_range]
  exact denseRange_toL2Form

/-- $`(u, v)` lies on the graph of the adjoint of {lean}`toL2Operator T` exactly when
$`\langle v, \alpha \rangle = \langle u, T\alpha \rangle` for every compactly supported smooth form
$`\alpha`: the adjoint is the weak, or distributional, extension of the formal adjoint of {lean}`T`.
-/
theorem mem_graph_adjoint_toL2Operator_iff {u : L2Form I M k'} {v : L2Form I M k} :
    (u, v) ∈ (toL2Operator T)†.graph ↔ ∀ α : compactlySupportedForms I M k,
      ⟪v, toL2Form I M k α⟫_ℝ = ⟪u, toL2Form I M k' (T α)⟫_ℝ := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (dense_domain_toL2Operator T),
    Submodule.mem_adjoint_iff]
  simp only [mem_graph_toL2Operator_iff, sub_eq_zero]
  constructor
  · intro h α
    simpa only [real_inner_comm] using (h _ _ ⟨α, rfl, rfl⟩).symm
  · intro h a b hab
    obtain ⟨α, rfl, rfl⟩ := hab
    simpa only [real_inner_comm] using (h α).symm

/-- The kernel of the adjoint of {lean}`toL2Operator T` is the orthogonal complement of the classes
of $`T \alpha`. -/
theorem ker_adjoint_toL2Operator :
    (toL2Operator T)†.ker = (LinearMap.range (toL2Form I M k' ∘ₗ T))ᗮ := by
  rw [← LinearPMap.orthogonal_range_eq_ker_adjoint (dense_domain_toL2Operator T),
    range_toL2Operator]

/-! The following results hold for any pair $`T`, $`S` of formally adjoint operators on compactly
supported smooth forms, such as the exterior derivative and the codifferential on an oriented
boundaryless manifold. -/

variable {T} {S : compactlySupportedForms I M k' →ₗ[ℝ] compactlySupportedForms I M k}

/-- If {lean}`S` is formally adjoint to {lean}`T` on compactly supported smooth forms, then the
adjoint of {lean}`toL2Operator T` extends {lean}`toL2Operator S`. -/
theorem toL2Operator_le_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) :
    toL2Operator S ≤ (toL2Operator T)† :=
  h.le_adjoint (dense_domain_toL2Operator T)

/-- If {lean}`S` is formally adjoint to {lean}`T`, the class of a compactly supported smooth form
lies in the domain of the adjoint of {lean}`toL2Operator T`. -/
theorem toL2Form_mem_domain_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) (β : compactlySupportedForms I M k') :
    toL2Form I M k' β ∈ (toL2Operator T)†.domain :=
  (toL2Operator_le_adjoint_toL2Operator h).1 (toL2Form_mem_domain_toL2Operator S β)

/-- If {lean}`S` is formally adjoint to {lean}`T`, the adjoint of {lean}`toL2Operator T` sends the
class of a compactly supported smooth form {lean}`β` to the class of {lean}`S β`. -/
theorem adjoint_toL2Operator_toL2Form (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S))
    (β : compactlySupportedForms I M k') (hβ : toL2Form I M k' β ∈ (toL2Operator T)†.domain) :
    (toL2Operator T)† ⟨toL2Form I M k' β, hβ⟩ = toL2Form I M k (S β) := by
  rw [← toL2Operator_apply S β (toL2Form_mem_domain_toL2Operator S β)]
  exact ((toL2Operator_le_adjoint_toL2Operator h).2 rfl).symm

/-- If {lean}`T` has a formal adjoint on compactly supported smooth forms, the adjoint of
{lean}`toL2Operator T` is densely defined. -/
theorem dense_domain_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) :
    Dense ((toL2Operator T)†.domain : Set (L2Form I M k')) :=
  (dense_domain_toL2Operator S).mono (toL2Operator_le_adjoint_toL2Operator h).1

/-- If {lean}`T` has a formal adjoint on compactly supported smooth forms, {lean}`toL2Operator T` is
extended by its second adjoint. -/
theorem toL2Operator_le_adjoint_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) :
    toL2Operator T ≤ (toL2Operator T)†† :=
  LinearPMap.le_adjoint_adjoint (dense_domain_toL2Operator T) (dense_domain_adjoint_toL2Operator h)

/-- If {lean}`T` has a formal adjoint on compactly supported smooth forms, {lean}`toL2Operator T` is
closable, since its adjoint is densely defined. -/
theorem isClosable_toL2Operator (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) :
    (toL2Operator T).IsClosable :=
  LinearPMap.isClosable_of_dense_adjoint_domain (dense_domain_toL2Operator T)
    (dense_domain_adjoint_toL2Operator h)

/-- If {lean}`S` is formally adjoint to {lean}`T`, the class of a compactly supported smooth form
{lean}`β` lies in the kernel of the adjoint of {lean}`toL2Operator T` exactly when {lean}`S β = 0`.
-/
theorem toL2Form_mem_ker_adjoint_toL2Operator_iff
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) (β : compactlySupportedForms I M k') :
    toL2Form I M k' β ∈ (toL2Operator T)†.ker ↔ S β = 0 := by
  rw [LinearPMap.coe_mem_ker_iff (x := ⟨_, toL2Form_mem_domain_adjoint_toL2Operator h β⟩),
    adjoint_toL2Operator_toL2Form h, LinearMap.map_eq_zero_iff _ toL2Form_injective]

/-- If {lean}`S` is formally adjoint to {lean}`T` and $`S \circ R = 0`, the adjoint of
{lean}`toL2Operator T` vanishes on the classes of $`R \alpha`. -/
theorem range_toL2Operator_le_ker_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) {k'' : ℕ}
    {R : compactlySupportedForms I M k'' →ₗ[ℝ] compactlySupportedForms I M k'} (hSR : S ∘ₗ R = 0) :
    LinearMap.range (toL2Operator R).toFun ≤ (toL2Operator T)†.ker := by
  rw [range_toL2Operator]
  rintro _ ⟨α, rfl⟩
  rw [LinearMap.comp_apply, toL2Form_mem_ker_adjoint_toL2Operator_iff h, ← LinearMap.comp_apply,
    hSR, LinearMap.zero_apply]

/-- If {lean}`S` is formally adjoint to {lean}`T`, then for $`A` the adjoint of
{lean}`toL2Operator T`, the operator $`A^\dagger A` extends $`T \circ S` on compactly supported
smooth forms: {lean}`(β, T (S β))` lies on its graph. -/
theorem toL2Form_mem_graph_adjointComp_adjoint_toL2Operator
    (h : (toL2Operator T).IsFormalAdjoint (toL2Operator S)) (β : compactlySupportedForms I M k') :
    (toL2Form I M k' β, toL2Form I M k' (T (S β))) ∈ (toL2Operator T)†.adjointComp.graph := by
  refine LinearPMap.mem_graph_adjointComp_iff.2 ⟨toL2Form I M k (S β), ?_, ?_⟩
  · rw [← LinearPMap.exists_apply_eq_iff_mem_graph]
    exact ⟨_, adjoint_toL2Operator_toL2Form h β (toL2Form_mem_domain_adjoint_toL2Operator h β)⟩
  · exact LinearPMap.le_graph_iff.2 (toL2Operator_le_adjoint_adjoint_toL2Operator h)
      ((mem_graph_toL2Operator_iff _).2 ⟨_, rfl, rfl⟩)

end Adjoint

end compactlySupportedForms

/-! ### The weak codifferential -/

namespace L2Form

open compactlySupportedForms

section Codifferential

variable [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M k) in
/-- The *weak codifferential* $`L^2\Omega^{k+1}(M) \to L^2\Omega^k(M)` on a Riemannian manifold: the
adjoint of the exterior derivative of compactly supported smooth {lean}`k`-forms. An $`L^2` form
$`\omega` has weak codifferential $`\eta` when
$`\langle \eta, \alpha \rangle = \langle \omega, d\alpha \rangle` for every compactly supported
smooth {lean}`k`-form $`\alpha`. -/
def weakCodifferential : L2Form I M (k + 1) →ₗ.[ℝ] L2Form I M k :=
  (toL2Operator (compactlySupportedForms.mextDerivₗ I M k))†

/-- The weak codifferential is the adjoint of the exterior derivative of compactly supported
smooth forms. -/
theorem weakCodifferential_def :
    weakCodifferential I M k = (toL2Operator (compactlySupportedForms.mextDerivₗ I M k))† :=
  (rfl)

variable [T2Space M]

/-- The weak codifferential is a closed operator. -/
theorem isClosed_weakCodifferential : (weakCodifferential I M k).IsClosed :=
  LinearPMap.adjoint_isClosed (dense_domain_toL2Operator _)

/-- *The weak codifferential*: $`(\omega, \eta)` lies on the graph of the weak codifferential
exactly when $`\langle \eta, \alpha \rangle = \langle \omega, d\alpha \rangle` for every compactly
supported smooth {lean}`k`-form $`\alpha`. -/
theorem mem_graph_weakCodifferential_iff {u : L2Form I M (k + 1)} {v : L2Form I M k} :
    (u, v) ∈ (weakCodifferential I M k).graph ↔ ∀ α : compactlySupportedForms I M k,
      ⟪v, toL2Form I M k α⟫_ℝ =
        ⟪u, toL2Form I M (k + 1) (compactlySupportedForms.mextDerivₗ I M k α)⟫_ℝ :=
  mem_graph_adjoint_toL2Operator_iff _

/-- An $`L^2` form is weakly coclosed exactly when it is orthogonal to the exterior derivatives
of all compactly supported smooth forms. -/
theorem ker_weakCodifferential :
    (weakCodifferential I M k).ker = (LinearMap.range
      (toL2Form I M (k + 1) ∘ₗ compactlySupportedForms.mextDerivₗ I M k))ᗮ :=
  ker_adjoint_toL2Operator _

/-- The weakly coclosed forms make up a closed subspace of $`L^2\Omega^{k+1}(M)`, the orthogonal
complement of the exterior derivatives of compactly supported smooth forms, so it has an orthogonal
projection. -/
instance hasOrthogonalProjection_ker_weakCodifferential :
    (weakCodifferential I M k).ker.HasOrthogonalProjection :=
  have h : IsClosed ((weakCodifferential I M k).ker : Set (L2Form I M (k + 1))) := by
    rw [ker_weakCodifferential]
    exact Submodule.isClosed_orthogonal _
  have := h.completeSpace_coe
  inferInstance

/-- The class of the exterior derivative of a compactly supported smooth form is orthogonal to the
weakly coclosed forms. -/
theorem toL2Form_mextDerivₗ_mem_orthogonal_ker_weakCodifferential
    (α : compactlySupportedForms I M k) :
    toL2Form I M (k + 1) (compactlySupportedForms.mextDerivₗ I M k α) ∈
      (weakCodifferential I M k).kerᗮ := by
  rw [ker_weakCodifferential]
  exact Submodule.le_orthogonal_orthogonal _ ⟨α, rfl⟩

end Codifferential

/-! ### The weak exterior derivative -/

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m l : ℕ}

/-- The Riemannian volume and the $`L^2` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWeak :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- The *weak exterior derivative* $`L^2\Omega^k(M) \to L^2\Omega^{k+1}(M)` on an oriented
Riemannian manifold of dimension $`m = k + 1 + l`: the adjoint of the codifferential of compactly
supported smooth $`(k + 1)`-forms. An $`L^2` form $`\omega` has weak exterior derivative $`\eta`
when $`\langle \eta, \beta \rangle = \langle \omega, d^*\beta \rangle` for every compactly supported
smooth $`(k + 1)`-form $`\beta`. -/
def weakExtDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    L2Form I M k →ₗ.[ℝ] L2Form I M (k + 1) :=
  (toL2Operator (codifferential o hkl))†

/-- The weak exterior derivative is the adjoint of the codifferential of compactly supported
smooth forms. -/
theorem weakExtDeriv_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    weakExtDeriv o hkl = (toL2Operator (codifferential o hkl))† :=
  (rfl)

variable [T2Space M]

/-- The weak exterior derivative is a closed operator. -/
theorem isClosed_weakExtDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    (weakExtDeriv o hkl).IsClosed :=
  LinearPMap.adjoint_isClosed (dense_domain_toL2Operator _)

/-- *The weak exterior derivative*: $`(\omega, \eta)` lies on the graph of the weak exterior
derivative exactly when $`\langle \eta, \beta \rangle = \langle \omega, d^*\beta \rangle` for every
compactly supported smooth $`(k + 1)`-form $`\beta`. -/
theorem mem_graph_weakExtDeriv_iff (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    {u : L2Form I M k} {v : L2Form I M (k + 1)} :
    (u, v) ∈ (weakExtDeriv o hkl).graph ↔ ∀ β : compactlySupportedForms I M (k + 1),
      ⟪v, toL2Form I M (k + 1) β⟫_ℝ = ⟪u, toL2Form I M k (codifferential o hkl β)⟫_ℝ :=
  mem_graph_adjoint_toL2Operator_iff _

/-- An $`L^2` form is weakly closed exactly when it is orthogonal to the codifferentials of all
compactly supported smooth forms. -/
theorem ker_weakExtDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    (weakExtDeriv o hkl).ker =
      (LinearMap.range (toL2Form I M k ∘ₗ codifferential o hkl))ᗮ :=
  ker_adjoint_toL2Operator _

/-- The weakly closed forms make up a closed subspace of $`L^2\Omega^k(M)`, the orthogonal
complement of the codifferentials of compactly supported smooth forms, so it has an orthogonal
projection. -/
instance hasOrthogonalProjection_ker_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : (weakExtDeriv o hkl).ker.HasOrthogonalProjection :=
  have h : IsClosed ((weakExtDeriv o hkl).ker : Set (L2Form I M k)) := by
    rw [ker_weakExtDeriv]
    exact Submodule.isClosed_orthogonal _
  have := h.completeSpace_coe
  inferInstance

/-- The class of the codifferential of a compactly supported smooth form is orthogonal to the
weakly closed forms. -/
theorem toL2Form_codifferential_mem_orthogonal_ker_weakExtDeriv
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (β : compactlySupportedForms I M (k + 1)) :
    toL2Form I M k (codifferential o hkl β) ∈ (weakExtDeriv o hkl).kerᗮ := by
  rw [ker_weakExtDeriv]
  exact Submodule.le_orthogonal_orthogonal _ ⟨β, rfl⟩

variable [BoundarylessManifold I M]

/-- On an oriented boundaryless manifold, the codifferential of compactly supported smooth forms
is formally adjoint in $`L^2` to their exterior derivative. -/
theorem _root_.TauCeti.compactlySupportedForms.isFormalAdjoint_toL2Operator_mextDerivₗ
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    (toL2Operator (compactlySupportedForms.mextDerivₗ I M k)).IsFormalAdjoint
      (toL2Operator (codifferential o hkl)) :=
  isFormalAdjoint_toL2Operator _ (inner_toL2Form_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the weak exterior derivative extends the exterior
derivative of compactly supported smooth forms. -/
theorem toL2Operator_mextDerivₗ_le_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    toL2Operator (compactlySupportedForms.mextDerivₗ I M k) ≤ weakExtDeriv o hkl :=
  toL2Operator_le_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm

/-- On an oriented boundaryless manifold, the weak codifferential extends the codifferential of
compactly supported smooth forms. -/
theorem toL2Operator_codifferential_le_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    toL2Operator (codifferential o hkl) ≤ weakCodifferential I M k :=
  toL2Operator_le_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the class of a compactly supported smooth form lies in
the domain of the weak exterior derivative. -/
theorem toL2Form_mem_domain_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (weakExtDeriv o hkl).domain :=
  toL2Form_mem_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm α

/-- On an oriented boundaryless manifold, the class of a compactly supported smooth form lies in
the domain of the weak codifferential. -/
theorem toL2Form_mem_domain_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : compactlySupportedForms I M (k + 1)) :
    toL2Form I M (k + 1) β ∈ (weakCodifferential I M k).domain :=
  toL2Form_mem_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl) β

/-- On an oriented boundaryless manifold, the weak exterior derivative of the class of a
compactly supported smooth form is the class of its exterior derivative. -/
@[simp]
theorem weakExtDeriv_toL2Form (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (α : compactlySupportedForms I M k) (h : toL2Form I M k α ∈ (weakExtDeriv o hkl).domain) :
    weakExtDeriv o hkl ⟨toL2Form I M k α, h⟩ =
      toL2Form I M (k + 1) (compactlySupportedForms.mextDerivₗ I M k α) :=
  adjoint_toL2Operator_toL2Form (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm α h

/-- On an oriented boundaryless manifold, the weak codifferential of the class of a compactly
supported smooth form is the class of its codifferential. -/
theorem weakCodifferential_toL2Form (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (β : compactlySupportedForms I M (k + 1))
    (h : toL2Form I M (k + 1) β ∈ (weakCodifferential I M k).domain) :
    weakCodifferential I M k ⟨toL2Form I M (k + 1) β, h⟩ =
      toL2Form I M k (codifferential o hkl β) :=
  adjoint_toL2Operator_toL2Form (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl) β h

/-- On an oriented boundaryless manifold, the weak exterior derivative is densely defined. -/
theorem dense_domain_weakExtDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    Dense ((weakExtDeriv o hkl).domain : Set (L2Form I M k)) :=
  dense_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm

/-- On an oriented boundaryless manifold, the weak codifferential is densely defined. -/
theorem dense_domain_weakCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    Dense ((weakCodifferential I M k).domain : Set (L2Form I M (k + 1))) :=
  dense_domain_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the adjoint of the weak codifferential extends the
exterior derivative of compactly supported smooth forms. -/
theorem toL2Operator_mextDerivₗ_le_adjoint_weakCodifferential
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    toL2Operator (compactlySupportedForms.mextDerivₗ I M k) ≤ (weakCodifferential I M k)† :=
  toL2Operator_le_adjoint_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the adjoint of the weak exterior derivative extends the
codifferential of compactly supported smooth forms. -/
theorem toL2Operator_codifferential_le_adjoint_weakExtDeriv
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    toL2Operator (codifferential o hkl) ≤ (weakExtDeriv o hkl)† :=
  toL2Operator_le_adjoint_adjoint_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm

/-- On an oriented boundaryless manifold, the exterior derivative of compactly supported smooth
forms is closable as an operator on $`L^2` forms, since its adjoint, the weak codifferential, is
densely defined. -/
theorem isClosable_toL2Operator_mextDerivₗ (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    (toL2Operator (compactlySupportedForms.mextDerivₗ I M k)).IsClosable :=
  isClosable_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl)

/-- On an oriented boundaryless manifold, the codifferential of compactly supported smooth forms
is closable as an operator on $`L^2` forms, since its adjoint, the weak exterior derivative, is
densely defined. -/
theorem isClosable_toL2Operator_codifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : (toL2Operator (codifferential o hkl)).IsClosable :=
  isClosable_toL2Operator (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm

/-- On an oriented boundaryless manifold, a compactly supported smooth form is weakly closed
exactly when it is closed. -/
@[simp]
theorem toL2Form_mem_ker_weakExtDeriv_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : compactlySupportedForms I M k) :
    toL2Form I M k α ∈ (weakExtDeriv o hkl).ker ↔
      compactlySupportedForms.mextDerivₗ I M k α = 0 :=
  toL2Form_mem_ker_adjoint_toL2Operator_iff (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm α

/-- On an oriented boundaryless manifold, a compactly supported smooth form is weakly coclosed
exactly when it is coclosed. -/
theorem toL2Form_mem_ker_weakCodifferential_iff (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : compactlySupportedForms I M (k + 1)) :
    toL2Form I M (k + 1) β ∈ (weakCodifferential I M k).ker ↔ codifferential o hkl β = 0 :=
  toL2Form_mem_ker_adjoint_toL2Operator_iff (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl) β

/-- *$`d \circ d = 0` weakly*: on an oriented boundaryless manifold, the weak exterior derivative
vanishes on the exterior derivatives of compactly supported smooth forms. -/
theorem range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 1 + l = m) :
    LinearMap.range (toL2Operator (compactlySupportedForms.mextDerivₗ I M k)).toFun ≤
      (weakExtDeriv o hkl).ker :=
  range_toL2Operator_le_ker_adjoint_toL2Operator
    (isFormalAdjoint_toL2Operator_mextDerivₗ o hkl).symm
    (compactlySupportedForms.mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (k := k))

end L2Form

end TauCeti
