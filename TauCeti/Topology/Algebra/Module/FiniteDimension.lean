/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Star.Module
public import Mathlib.Topology.Algebra.Star
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.Star
public import TauCeti.LinearAlgebra.Basis.Semilinear
-- Private: `Subspace.dual_finrank_eq` is used only inside proofs.
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-dimensional topological vector spaces

A compatible star operation on a finite-dimensional Hausdorff topological vector space over a
complete trivially starred field is continuous ({forward}`FiniteDimensional.continuousStar`).

The linear-map conversion API preserves composition and recovers a continuous linear map after
forgetting continuity. {forward}`LinearMap.toContinuousLinearMap_coe` only needs finite dimension on
the source. {forward}`LinearMap.toContinuousLinearMap_comp` needs finite dimension on the source and
intermediate space; the target may be any topological vector space.
{forward}`Module.End.toContinuousLinearMap_apply` identifies the values of an endomorphism and its
continuous version. A linear map $`T` on the algebraic dual of a finite-dimensional normed space is
read as the continuous linear map {forward}`LinearMap.compCoeStrongDual` applied to $`T` on the
continuous dual ({forward}`LinearMap.compCoeStrongDual_apply`).

Since every linear functional on a finite-dimensional Hausdorff topological vector space is
continuous, the continuous dual of continuous $`\mathbb{k}`-linear maps from $`E` to $`\mathbb{k}`
has the same dimension as $`E`: {forward}`ContinuousLinearMap.dual_finrank_eq`. For a basis $`b` of
the continuous dual, {forward}`Module.Basis.predualVector` represents coordinate $`i` as evaluation
at a primal vector ({forward}`Module.Basis.apply_predualVector`), through the inverse double-dual
evaluation map. Every vector $`v` is the combination
$`\sum_i b_i(v) \cdot \operatorname{predualVector}_b(i)` of these vectors
({forward}`Module.Basis.sum_apply_smul_predualVector`).

A continuous linear map into a finite-dimensional Hausdorff topological vector space, from a space
of the same {forward_lean (ns := Module.Basis)}`finrank`, is invertible as soon as it is injective
({forward}`ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq`): the inverse is linear on
a finite-dimensional Hausdorff space, hence continuous.

Continuous $`\mathbb{k}`-linear maps from a finite-dimensional space into a space that is
finite-dimensional over a second division ring $`\mathbb{k}'`, acting continuously and commuting
with $`\mathbb{k}`, form a finite-dimensional space over $`\mathbb{k}'`, for instance over
$`\mathbb{C}` for real-linear maps into a complex space
({forward}`ContinuousLinearMap.finiteDimensional_of_smulCommClass`). No topology on the scalars and
no relation between $`\mathbb{k}` and $`\mathbb{k}'` is needed.

A multilinear map $`f`, a {name}`MultilinearMap` over {name}`RingHom.id` of $`\mathbb{k}` from the
family $`M` to $`N`, on finitely many finite-dimensional Hausdorff topological vector spaces over a
complete nontrivially normed field is continuous when addition and scalar multiplication are
continuous in the codomain: {forward}`MultilinearMap.continuous_of_finiteDimensional`. The codomain
need only be an additive commutative monoid. No norm is required on the domain modules or codomain,
and no bound on the map is assumed.

This is the multilinear companion of {name}`LinearMap.continuous_of_finiteDimensional`. Mathlib's
{name (scope := "Mathlib.Analysis.Normed.Module.Multilinear.Basic")}`MultilinearMap.continuous_of_bound`
asks for an explicit bound, which is exactly what one does not have when the multilinear map arrives
from algebra — a tensor or symmetric-power construction, say — rather than from analysis. In
particular alternating maps on such a space are the same as continuous alternating maps:
{forward}`AlternatingMap.toContinuousAlternatingMap` is the alternating companion of
{name}`LinearMap.toContinuousLinearMap`.

Continuous multilinear and continuous alternating maps between finite free modules over a Noetherian
ring form finite modules, {forward}`ContinuousMultilinearMap.instModuleFinite` and
{forward}`ContinuousAlternatingMap.instModuleFinite`, the multilinear and alternating companions of
Mathlib's {name}`ContinuousLinearMap.instModuleFinite`. No topological assumption beyond what makes
them a module is needed: they embed linearly into the finite module of multilinear maps. Over a
field this says that spaces of continuous multilinear maps between finite-dimensional spaces are
finite-dimensional.

In the same setting every seminorm on a finite-dimensional Hausdorff topological vector space is
continuous: {forward}`Seminorm.continuous_of_finiteDimensional`. Such a seminorm is dominated by a
multiple of the sup norm of the coordinates in a basis, and those coordinates are continuous. This
is how a norm defined by algebra, such as the spectral norm of a finite field extension, is compared
with a topology given in advance.

The inverse of the continuous coordinate equivalence {name}`Module.Basis.equivFunL` of a finite
basis $`v` sends a coordinate vector $`x` to the linear combination $`\sum_i x(i) \cdot v(i)`:
{forward}`Module.Basis.equivFunL_symm_apply`, the continuous counterpart of
{name}`Module.Basis.equivFun_symm_apply`. Over a field with a continuous star, the conjugation of
the coordinates {name}`Module.Basis.coordConj` is continuous: {forward}`Module.Basis.coordConjL`.
The matrix of a continuous endomorphism in a finite basis $`b` is a continuous linear map namely
{forward}`ContinuousLinearMap.toMatrixCLM` $`b` from the continuous $`\mathbb{k}`-linear
endomorphisms of $`E` to the {name}`Matrix` type of $`\iota \times \iota` matrices over
$`\mathbb{k}`, whose determinant is the determinant of the endomorphism
({forward}`ContinuousLinearMap.det_toMatrixCLM`). On a finite free module over a stably finite
semiring, a right inverse of a continuous endomorphism is a left inverse:
{forward}`ContinuousLinearMap.comp_eq_one_comm`, the continuous companion of
{name}`LinearMap.comp_eq_id_comm`. A composition $`S \circ T` of continuous linear maps expands in
the products $`b l \circ a k` of finite bases $`b` and $`a` of the spaces of continuous linear maps
containing $`S` and $`T`, with the products of their coordinates as coefficients:
{forward}`ContinuousLinearMap.comp_eq_sum_coord`. Every continuous linear map $`L` from $`E` to $`G`
out of a finite-dimensional space is the finite sum of the rank-one maps $`e^k \otimes L(e_k)`,
$`w \mapsto e^k(w) L(e_k)` ({name}`ContinuousLinearMap.smulRight`), over a basis $`(e_k)` of $`E`
with coordinate functionals $`(e^k)` ({forward}`Module.Basis.sum_coord_smulRight`). So a linear map
out of the continuous linear maps $`E \to G` ({name}`ContinuousLinearMap`) is determined by its
values on the rank-one maps $`\xi \otimes v` ({forward}`LinearMap.ext_smulRight`), and a linear map
out of the continuous linear maps $`E \to (E' \to G)` by its values on the rank-one maps
$`\xi \otimes \eta \otimes v` ({forward}`LinearMap.ext_smulRight_smulRight`). A
continuous functional $`\xi` is $`\sum_k \xi(e_k) e^k`
({forward}`Module.Basis.sum_apply_smul_coord_toContinuousLinearMap`). Likewise a continuous
multilinear map $`A : E \times \cdots \times E \to G` is the sum of the rank-one maps
$`e^{k_1} \otimes \cdots \otimes e^{k_m} \otimes A(e_{k_1}, \ldots, e_{k_m})`
({forward}`ContinuousMultilinearMap.sum_smulRight_apply_basis`, also for different spaces in each
argument), so a linear map out of these multilinear maps is determined by its values on the rank-one
maps $`\xi_1 \otimes \cdots \otimes \xi_m \otimes v`, built with
{name}`ContinuousMultilinearMap.mkPiRing`
({forward}`LinearMap.ext_mkPiRing_compContinuousLinearMap`).

A closed subspace $`S` of finite codimension has a topological complement inside every dense
subspace $`D`: {forward}`Submodule.exists_le_isTopCompl_of_dense`. Consequently $`S \sqcup D` is the
whole space ({forward}`Submodule.sup_eq_top_of_dense`) and $`S \sqcap D` is dense in $`S`
({forward}`Submodule.closure_inf_eq_of_dense`). For instance, an ideal of finite codimension in a
Banach algebra all of whose ideals are closed is generated by its intersection with a dense
subalgebra.

A linear map with dense range out of a finite-dimensional space into a Hausdorff topological vector
space is surjective, since its range is finite-dimensional and therefore closed:
{forward}`LinearMap.surjective_of_denseRange`. For an algebra map $`f : A \to B` with dense range
into a topological $`K`-algebra, this makes $`A / (J \cap A) \to B / J` bijective whenever $`B / J`
is Hausdorff and $`A / (J \cap A)` is finite over $`K`:
{forward}`Ideal.quotientMapₐ_bijective_of_denseRange`. A dense-range linear map into a
finite-dimensional Hausdorff space sends spanning sets to spanning sets over the larger field, even
when it is only linear over the smaller ring: {forward}`DenseRange.span_image_eq_top`.

A linear map $`\Lambda` vanishing on the kernel of a continuous linear map $`J` into a
finite-dimensional Hausdorff topological vector space is continuous, since it factors through the
finite-dimensional range of $`J`: {forward}`LinearMap.continuous_of_ker_le_ker`. No topological
assumption on the domain is needed.

An injective continuous affine map with finite-dimensional domain is a closed embedding, hence
proper: {forward}`ContinuousAffineMap.isClosedEmbedding_of_injective`, the affine companion of
Mathlib's {name}`LinearMap.isClosedEmbedding_of_injective`.

Every action by $`\mathbb{k}`-linear maps on a finite-dimensional Hausdorff topological vector space
over a complete nontrivially normed field $`\mathbb{k}` is by continuous maps:
{forward}`FiniteDimensional.continuousConstSMul`. This is not an instance, since the field cannot be
inferred from the action. It is one for the action of the linear automorphisms themselves, where the
type of $`\mathbb{k}`-linear equivalences from $`E` to $`E` ({name}`LinearEquiv`) names the field
({forward}`LinearEquiv.continuousConstSMul`), and so, through
{name (scope := "TauCeti.Topology.Algebra.ConstMulAction")}`TauCeti.Subgroup.continuousConstSMul`,
for any of their subgroups.
-/

public section

/-- A star operation compatible with a finite-dimensional Hausdorff topological vector space over
a complete trivially starred field is continuous, since it is linear. -/
theorem FiniteDimensional.continuousStar (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [StarRing 𝕜] [TrivialStar 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    [FiniteDimensional 𝕜 E] [StarAddMonoid E] [StarModule 𝕜 E] : ContinuousStar E :=
  ⟨LinearMap.continuous_of_finiteDimensional (𝕜 := 𝕜)
    { starLinearEquiv 𝕜 (A := E) with map_smul' := fun r x ↦ by simp }⟩

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F]

/-- Passing a continuous linear map to a linear map and back returns the original map. -/
@[simp]
theorem toContinuousLinearMap_coe (T : E →L[𝕜] F) :
    (T : E →ₗ[𝕜] F).toContinuousLinearMap = T :=
  ContinuousLinearMap.ext fun _ ↦ rfl

variable [T2Space F] [FiniteDimensional 𝕜 F]
  {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [Module 𝕜 G] [ContinuousSMul 𝕜 G]

/-- Passing a composition of linear maps to continuous linear maps preserves composition. -/
@[simp]
theorem toContinuousLinearMap_comp (g : F →ₗ[𝕜] G) (f : E →ₗ[𝕜] F) :
    (g ∘ₗ f).toContinuousLinearMap =
      g.toContinuousLinearMap ∘L f.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun _ ↦ rfl

end LinearMap

namespace LinearMap

variable {𝕜 F V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [Module 𝕜 V] [ContinuousSMul 𝕜 V]

/-- A linear map $`T : F^* \to V` on the algebraic dual of a finite-dimensional normed space, read
as a continuous linear map on the continuous dual {lean}`StrongDual 𝕜 F`: the composite of {lean}`T`
with the inclusion of the continuous dual into the algebraic one. -/
noncomputable def compCoeStrongDual (T : Module.Dual 𝕜 F →ₗ[𝕜] V) : StrongDual 𝕜 F →L[𝕜] V :=
  LinearMap.toContinuousLinearMap (T ∘ₗ ContinuousLinearMap.coeLM 𝕜)

@[simp]
theorem compCoeStrongDual_apply (T : Module.Dual 𝕜 F →ₗ[𝕜] V) (ν : StrongDual 𝕜 F) :
    T.compCoeStrongDual ν = T ν := by
  simp [compCoeStrongDual]

/-- On a linear form {lean}`φ` read in the continuous dual, {lean}`T.compCoeStrongDual` is
{lean}`T φ`. -/
theorem compCoeStrongDual_toContinuousLinearMap (T : Module.Dual 𝕜 F →ₗ[𝕜] V)
    (φ : Module.Dual 𝕜 F) : T.compCoeStrongDual (LinearMap.toContinuousLinearMap φ) = T φ := by
  rw [compCoeStrongDual_apply, LinearMap.coe_toContinuousLinearMap]

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]

/-- In finite dimensions the continuous dual {lean}`E →L[𝕜] 𝕜` has the same dimension as {lean}`E`:
every linear functional on a finite-dimensional Hausdorff topological vector space is continuous, so
the continuous dual coincides with the algebraic one. -/
theorem dual_finrank_eq : Module.finrank 𝕜 (E →L[𝕜] 𝕜) = Module.finrank 𝕜 E := by
  rw [← LinearEquiv.finrank_eq
    (LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] E →L[𝕜] 𝕜)]
  exact Subspace.dual_finrank_eq

/-- The matrix in a basis {lean}`b` of a continuous endomorphism of a finite-dimensional space, as a
continuous linear map. -/
noncomputable def toMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) : (E →L[𝕜] E) →L[𝕜] Matrix ι ι 𝕜 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM 𝕜))

/-- {lean}`toMatrixCLM b` evaluates to {lean}`LinearMap.toMatrix b b`. -/
@[simp]
theorem toMatrixCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E)
    (f : E →L[𝕜] E) : toMatrixCLM b f = LinearMap.toMatrix b b (f : E →ₗ[𝕜] E) :=
  (rfl)

/-- The determinant of the matrix of {lean}`f` in any basis is the determinant of {lean}`f`. -/
theorem det_toMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E)
    (f : E →L[𝕜] E) : (toMatrixCLM b f).det = LinearMap.det (f : E →ₗ[𝕜] E) :=
  LinearMap.det_toMatrix b _


/-- Matrix coordinates preserve composition. -/
theorem toMatrixCLM_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) (A B : E →L[𝕜] E) :
    toMatrixCLM b (A.comp B) = toMatrixCLM b A * toMatrixCLM b B := by
  simp only [toMatrixCLM_apply, toLinearMap_comp, LinearMap.toMatrix_comp b b b]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- Forgetting continuity commutes with the total inverse of a finite-dimensional
endomorphism, including its zero value at a nonunit. -/
@[simp] theorem toLinearMap_inverse (A : V →L[𝕜] V) :
    A.inverse.toLinearMap = Ring.inverse A.toLinearMap := by
  have h := map_ringInverse (Module.End.toContinuousLinearMap (𝕜 := 𝕜) V).symm A
  -- The finite-dimensional endomorphism equivalence forgets continuity certificates.
  change (Ring.inverse A).toLinearMap = Ring.inverse A.toLinearMap at h
  simpa only [ContinuousLinearMap.ringInverse_eq_inverse] using h

/-- Matrix coordinates commute with the total inverse, including at singular operators. -/
theorem toMatrixCLM_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 V) (A : V →L[𝕜] V) :
    toMatrixCLM b A.inverse = (toMatrixCLM b A)⁻¹ := by
  simp only [toMatrixCLM_apply, toLinearMap_inverse, LinearMap.toMatrix_ringInverse]

/-- Matrix coordinates of composition with a total inverse. -/
theorem toMatrixCLM_comp_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 V) (A B : V →L[𝕜] V) :
    toMatrixCLM b (A.comp B.inverse) = toMatrixCLM b A * (toMatrixCLM b B)⁻¹ := by
  rw [toMatrixCLM_comp, toMatrixCLM_inverse]

end ContinuousLinearMap

namespace Module.Basis

variable {𝕜 F ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]

/-- The primal vector representing coordinate {lean}`i` of a basis of continuous linear functionals.
It is obtained by applying the inverse double-dual evaluation map to that coordinate. -/
noncomputable def predualVector (b : Basis ι 𝕜 (F →L[𝕜] 𝕜)) (i : ι) : F :=
  (Module.evalEquiv 𝕜 F).symm
    ((b.coord i).comp LinearMap.toContinuousLinearMap.toLinearMap)

/-- Evaluating a continuous functional at the primal coordinate vector gives its basis
coordinate. -/
@[simp]
theorem apply_predualVector (b : Basis ι 𝕜 (F →L[𝕜] 𝕜)) (i : ι) (ℓ : F →L[𝕜] 𝕜) :
    ℓ (b.predualVector i) = b.repr ℓ i := by
  simpa only [predualVector, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.toContinuousLinearMap_coe, Basis.coord_apply, ContinuousLinearMap.coe_coe] using
    Module.apply_evalEquiv_symm_apply 𝕜 F ℓ.toLinearMap
      ((b.coord i).comp LinearMap.toContinuousLinearMap.toLinearMap)

/-- *Reconstruction from a basis of the continuous dual.* A vector is the combination of the
primal coordinate vectors with the values at it of the basis functionals. -/
theorem sum_apply_smul_predualVector [Fintype ι] (b : Basis ι 𝕜 (F →L[𝕜] 𝕜)) (v : F) :
    ∑ i, b i v • b.predualVector i = v := by
  classical
  let w := (b.map LinearMap.toContinuousLinearMap.symm).dualBasis.map (Module.evalEquiv 𝕜 F).symm
  have hw (i : ι) : w i = b.predualVector i := by
    simp only [w, predualVector, Basis.map_apply]
    congr 1
    ext f
    simp
  have hrepr (i : ι) : w.repr v i = b i v := by
    simp [w]
  simpa only [hrepr, hw] using w.sum_repr v

end Module.Basis

namespace ContinuousLinearMap

variable {R M : Type*} [Semiring R] [IsStablyFiniteRing R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [Module.Free R M] [Module.Finite R M]

/-- On a finite free module over a stably finite semiring, such as a finite-dimensional vector
space, continuous endomorphisms are inverse to each other on one side if and only if they are
inverse to each other on the other side. -/
theorem comp_eq_one_comm {f g : M →L[R] M} : f ∘L g = 1 ↔ g ∘L f = 1 := by
  simp only [← coe_inj, one_def, coe_id]
  exact LinearMap.comp_eq_id_comm R M

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 U G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [Module 𝕜 U] [ContinuousSMul 𝕜 U]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [Module 𝕜 G] [ContinuousSMul 𝕜 G] [T2Space G] [FiniteDimensional 𝕜 G]

/-- A continuous linear map into a finite-dimensional Hausdorff topological vector space, from a
topological vector space of the same {forward_lean (ns := Module.Basis)}`finrank`, is invertible
exactly when it is injective. The domain need not be assumed finite-dimensional or Hausdorff: an
injective continuous linear map embeds it into the codomain. -/
theorem isInvertible_iff_injective_of_finrank_eq {A : U →L[𝕜] G}
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 G) : A.IsInvertible ↔ Function.Injective A := by
  refine ⟨IsInvertible.injective, fun hinj ↦ ?_⟩
  have : T2Space U := .of_injective_continuous hinj A.continuous
  have := FiniteDimensional.of_injective (A : U →ₗ[𝕜] G) hinj
  exact ⟨((A : U →ₗ[𝕜] G).linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, by ext; simp⟩

/-- A continuous linear map from a finite-dimensional topological vector space into a
finite-dimensional Hausdorff topological vector space of the same
{forward_lean (ns := Module.Basis)}`finrank` is invertible exactly when it is surjective. -/
theorem isInvertible_iff_surjective_of_finrank_eq [FiniteDimensional 𝕜 U] {A : U →L[𝕜] G}
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 G) :
    A.IsInvertible ↔ Function.Surjective A :=
  (isInvertible_iff_injective_of_finrank_eq hdim).trans
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (A : U →ₗ[𝕜] G)) hdim)

/-- A nonzero continuous linear map between lines over a complete normed field is an
equivalence. -/
noncomputable def continuousLinearEquivOfRankOne {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup X] [AddCommGroup Y] [Module 𝕜 X] [Module 𝕜 Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 X] [ContinuousSMul 𝕜 Y]
    [T2Space X] [T2Space Y] (f : X →L[𝕜] Y)
    (hX : Module.finrank 𝕜 X = 1) (hY : Module.finrank 𝕜 Y = 1) (hf : f ≠ 0) : X ≃L[𝕜] Y :=
  have _hfinX := Module.finite_of_finrank_eq_succ hX
  have _hfinY := Module.finite_of_finrank_eq_succ hY
  have hn : f.toLinearMap ≠ 0 := fun h ↦ hf (ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x)
  have hs := surjective_of_ne_zero_of_finrank_eq_one hY hn
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hX.trans hY.symm)).mpr hs
  (LinearEquiv.ofBijective f.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv

/-- The rank-one equivalence acts by the original continuous linear map. -/
@[simp]
theorem continuousLinearEquivOfRankOne_apply {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
    [ContinuousSMul 𝕜 X] [ContinuousSMul 𝕜 Y] [T2Space X] [T2Space Y]
    (f : X →L[𝕜] Y) (hX : Module.finrank 𝕜 X = 1) (hY : Module.finrank 𝕜 Y = 1)
    (hf : f ≠ 0) (x : X) :
    f.continuousLinearEquivOfRankOne hX hY hf x = f x := by
  rw [continuousLinearEquivOfRankOne]
  rfl

/-- *Completing a surjection to an isomorphism.* A surjective continuous linear map $`A : U \to G`
out of a finite-dimensional Hausdorff topological vector space extends, for every finite-dimensional
Hausdorff {lean}`F` with $`\dim F + \dim G = \dim U`, to an invertible map
$`(c, A) : U \to F \times G`. The map $`c` is a projection onto the kernel of {lean}`A` followed by
an isomorphism of that kernel with {lean}`F`. -/
theorem exists_isInvertible_prod_of_surjective {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜 F] [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]
    [T2Space U] [FiniteDimensional 𝕜 U] {A : U →L[𝕜] G} (hA : Function.Surjective A)
    (hdim : Module.finrank 𝕜 F + Module.finrank 𝕜 G = Module.finrank 𝕜 U) :
    ∃ c : U →L[𝕜] F, (c.prod A).IsInvertible := by
  -- By rank–nullity the kernel `K` of `A` has the dimension of `F`.
  have h := LinearMap.finrank_range_add_finrank_ker (A : U →ₗ[𝕜] G)
  rw [LinearMap.range_eq_top_of_surjective _ hA, finrank_top] at h
  set K := LinearMap.ker (A : U →ₗ[𝕜] G)
  have hK : Module.finrank 𝕜 K = Module.finrank 𝕜 F := by omega
  -- A projection of `U` onto the kernel, followed by an isomorphism of the kernel with `F`.
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  set e : K ≃ₗ[𝕜] F := LinearEquiv.ofFinrankEq K F hK
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ π),
    (isInvertible_iff_injective_of_finrank_eq (by rw [Module.finrank_prod, hdim])).2 ?_⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [prod_apply, Prod.mk_eq_zero] at hz
  -- `z` lies in the kernel of `A`, on which the projection is the identity.
  have hzK : z ∈ K := LinearMap.mem_ker.2 hz.2
  have hπz : π z = ⟨z, hzK⟩ := by simpa using LinearMap.congr_fun hπ ⟨z, hzK⟩
  have h0 : e (π z) = 0 := by simpa using hz.1
  rw [hπz, LinearEquiv.map_eq_zero_iff] at h0
  exact congrArg Subtype.val h0

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 𝕜' E F : Type*} [DivisionRing 𝕜] [DivisionRing 𝕜']
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F] [Module 𝕜' F]
  [SMulCommClass 𝕜 𝕜' F] [ContinuousConstSMul 𝕜' F] [FiniteDimensional 𝕜' F]

/-- Continuous {lean}`𝕜`-linear maps from a finite-dimensional topological module into a space that
is finite-dimensional over a second division ring {lean}`𝕜'`, acting continuously and commuting with
{lean}`𝕜`, form a finite-dimensional space over {lean}`𝕜'`. For instance real-linear maps into a
finite-dimensional complex space form a finite-dimensional complex space. The two scalar rings need
not be related: the maps embed {lean}`𝕜'`-linearly into the finite-dimensional space of
{lean}`𝕜`-linear maps. This generalizes Mathlib's {name}`ContinuousLinearMap.finiteDimensional`, the
case $`\mathbb{k}' = \mathbb{k}` over a field. -/
theorem finiteDimensional_of_smulCommClass : FiniteDimensional 𝕜' (E →L[𝕜] F) :=
  .of_injective (coeLM 𝕜' : (E →L[𝕜] F) →ₗ[𝕜'] E →ₗ[𝕜] F) coe_injective

end ContinuousLinearMap

namespace Module.End

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- An endomorphism and its continuous version have the same values. -/
@[simp]
theorem toContinuousLinearMap_apply (f : E →ₗ[𝕜] E) (v : E) :
    toContinuousLinearMap E f v = f v :=
  rfl

end Module.End

/-- Every action by {lean}`𝕜`-linear maps on a finite-dimensional Hausdorff topological vector space
over a complete nontrivially normed field {lean}`𝕜` is by continuous maps. -/
theorem FiniteDimensional.continuousConstSMul (𝕜 G E : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] [DistribSMul G E]
    [SMulCommClass G 𝕜 E] : ContinuousConstSMul G E :=
  ⟨fun g ↦ (DistribSMul.toLinearMap 𝕜 E g).continuous_of_finiteDimensional⟩

/-- The linear automorphisms of a finite-dimensional Hausdorff topological vector space over a
complete nontrivially normed field act by continuous maps. -/
instance LinearEquiv.continuousConstSMul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] :
    ContinuousConstSMul (E ≃ₗ[𝕜] E) E :=
  FiniteDimensional.continuousConstSMul 𝕜 _ E

namespace MultilinearMap

variable {𝕜 ι : Type*} {M : ι → Type*} {N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Finite ι] [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, IsTopologicalAddGroup (M i)] [∀ i, ContinuousSMul 𝕜 (M i)] [∀ i, T2Space (M i)]
  [∀ i, FiniteDimensional 𝕜 (M i)] [AddCommMonoid N] [Module 𝕜 N] [TopologicalSpace N]
  [ContinuousAdd N] [ContinuousSMul 𝕜 N]

/-- A multilinear map on finitely many finite-dimensional Hausdorff topological vector spaces
over a complete nontrivially normed field is continuous when its codomain is an additive
commutative monoid with continuous addition and scalar multiplication. No bound is required. -/
theorem continuous_of_finiteDimensional (f : MultilinearMap (RingHom.id 𝕜) M N) :
    Continuous f :=
  have := fun i ↦ isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := M i)
  IsModuleTopology.continuous_multilinearMap f

end MultilinearMap

namespace AlternatingMap

variable {𝕜 ι M N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Finite ι]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul 𝕜 M] [T2Space M] [FiniteDimensional 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul 𝕜 N]

/-- On a finite-dimensional Hausdorff topological vector space over a complete nontrivially
normed field, every alternating map is continuous, so alternating maps and continuous alternating
maps form linearly equivalent spaces. -/
def toContinuousAlternatingMap : (M [⋀^ι]→ₗ[𝕜] N) ≃ₗ[𝕜] M [⋀^ι]→L[𝕜] N where
  toFun f := { f with cont := f.toMultilinearMap.continuous_of_finiteDimensional }
  invFun f := f.toAlternatingMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- An alternating map and its continuous version have the same values. -/
@[simp]
theorem coe_toContinuousAlternatingMap (f : M [⋀^ι]→ₗ[𝕜] N) :
    ⇑(toContinuousAlternatingMap f) = f :=
  (rfl)

/-- The inverse of {name}`AlternatingMap.toContinuousAlternatingMap` forgets continuity. -/
@[simp]
theorem toContinuousAlternatingMap_symm_apply (f : M [⋀^ι]→L[𝕜] N) :
    toContinuousAlternatingMap.symm f = f.toAlternatingMap :=
  (rfl)

end AlternatingMap

namespace ContinuousMultilinearMap

variable {R ι N : Type*} {M : ι → Type*} [CommRing R] [IsNoetherianRing R] [Finite ι]
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, Module.Finite R (M i)] [∀ i, Module.Free R (M i)] [AddCommGroup N] [Module R N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N] [Module.Finite R N]
  [Module.Free R N]

/-- The space of continuous multilinear maps between finite free modules over a Noetherian ring
is a finite module. -/
instance instModuleFinite : Module.Finite R (ContinuousMultilinearMap R M N) :=
  .of_injective toMultilinearMapLinear toMultilinearMap_injective

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap

variable {R ι M N : Type*} [CommRing R] [IsNoetherianRing R] [Finite ι] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [Module.Finite R M] [Module.Free R M] [AddCommGroup N]
  [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  [Module.Finite R N] [Module.Free R N]

/-- The space of continuous alternating maps between finite free modules over a Noetherian ring
is a finite module. -/
instance instModuleFinite : Module.Finite R (M [⋀^ι]→L[R] N) :=
  .of_injective (ContinuousMultilinearMap.toMultilinearMapLinear.comp
      (toContinuousMultilinearMapLinear (R := R)))
    (ContinuousMultilinearMap.toMultilinearMap_injective.comp toContinuousMultilinearMap_injective)

end ContinuousAlternatingMap

namespace Seminorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
  [FiniteDimensional 𝕜 E]

/-- A seminorm on a finite-dimensional Hausdorff topological vector space over a complete
nontrivially normed field is continuous. -/
theorem continuous_of_finiteDimensional (p : Seminorm 𝕜 E) : Continuous p := by
  let b := Module.finBasis 𝕜 E
  -- `p` is dominated by `C` times the sup norm of the coordinates in `b`, with `C = ∑ᵢ p (b i)`
  have hle (x : E) : p x ≤ (∑ i, p (b i)) * ‖b.equivFun x‖ :=
    calc p x = p (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
      _ ≤ ∑ i, p (b.equivFun x i • b i) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
      _ = ∑ i, ‖b.equivFun x i‖ * p (b i) := by simp only [map_smul_eq_mul]
      _ ≤ ∑ i, ‖b.equivFun x‖ * p (b i) := by
        gcongr with i
        exact norm_le_pi_norm (b.equivFun x) i
      _ = (∑ i, p (b i)) * ‖b.equivFun x‖ := by
        rw [← Finset.mul_sum, mul_comm]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  refine squeeze_zero (fun x ↦ apply_nonneg p x) hle ?_
  have hc : Continuous fun x ↦ (∑ i, p (b i)) * ‖b.equivFun x‖ :=
    continuous_const.mul (continuous_norm.comp (continuous_equivFun_basis b))
  simpa using hc.tendsto 0

end Seminorm

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]

/-- Forgetting continuity in the coordinate equivalence recovers the algebraic coordinate
equivalence. -/
@[simp] theorem equivFunL_toLinearEquiv [Finite ι] (v : Basis ι 𝕜 E) :
    v.equivFunL.toLinearEquiv = v.equivFun := by
  ext x i
  simp [equivFun_apply]

variable [Fintype ι]

/-- The inverse of the continuous coordinate equivalence of a finite basis {lean}`v` sends a
coordinate vector {lean}`x` to the linear combination {lean}`∑ i, x i • v i`. -/
@[simp] theorem equivFunL_symm_apply (v : Basis ι 𝕜 E) (x : ι → 𝕜) :
    v.equivFunL.symm x = ∑ i, x i • v i :=
  v.equivFunL.symm_apply_eq.2 <| funext fun i ↦ by
    rw [equivFunL_apply, ← equivFun_apply, ← v.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

variable [StarRing 𝕜] [ContinuousStar 𝕜]

/-- The conjugation of the coordinates {name}`Module.Basis.coordConj` in a finite basis {lean}`v`,
as a continuous conjugate-linear automorphism. -/
noncomputable def coordConjL (v : Basis ι 𝕜 E) : E ≃SL[starRingEnd 𝕜] E :=
  v.equivFunL.trans ((starL 𝕜 : (ι → 𝕜) ≃L⋆[𝕜] (ι → 𝕜)).trans v.equivFunL.symm)

/-- Forgetting continuity in the continuous conjugation of the coordinates recovers the algebraic
one. -/
@[simp] theorem coordConjL_toLinearEquiv (v : Basis ι 𝕜 E) :
    v.coordConjL.toLinearEquiv = v.coordConj :=
  LinearEquiv.ext fun x ↦ by
    simp [coordConjL, coordConj_apply]

/-- The continuous conjugation of the coordinates evaluates as the algebraic one. -/
@[simp] theorem coordConjL_apply (v : Basis ι 𝕜 E) (x : E) : v.coordConjL x = v.coordConj x :=
  LinearEquiv.congr_fun v.coordConjL_toLinearEquiv x

/-- The continuous conjugation of the coordinates is its own inverse. -/
@[simp] theorem coordConjL_symm (v : Basis ι 𝕜 E) : v.coordConjL.symm = v.coordConjL :=
  ContinuousLinearEquiv.ext <| funext fun x ↦ v.coordConjL.injective (by simp)

end Module.Basis

namespace ContinuousLinearMap

variable {R F G H : Type*} [CommSemiring R]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]
  [AddCommMonoid G] [Module R G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousConstSMul R G]
  [AddCommMonoid H] [Module R H] [TopologicalSpace H] [ContinuousAdd H] [ContinuousConstSMul R H]

/-- The composition $`S \circ T` expanded in the products $`b l \circ a k` of a finite basis
{lean}`b` of {lean}`G →L[R] H` and a finite basis {lean}`a` of {lean}`F →L[R] G`, with the products
of the coordinates of {lean}`S` and {lean}`T` as coefficients. -/
theorem comp_eq_sum_coord {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : Module.Basis κ R (F →L[R] G)) (b : Module.Basis ι R (G →L[R] H)) (S : G →L[R] H)
    (T : F →L[R] G) :
    S.comp T = ∑ lk : ι × κ, (b.coord lk.1 S * a.coord lk.2 T) • (b lk.1).comp (a lk.2) := by
  ext v
  conv_lhs => rw [← a.sum_repr T, ← b.sum_repr S]
  simp only [comp_apply, sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Fintype.sum_prod_type, Module.Basis.coord_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

end ContinuousLinearMap

section SmulRight

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E] [T2Space E]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G]

/-- A continuous linear functional on a finite-dimensional space is the combination
$`\sum_k \xi(e_k) e^k` of the coordinate functionals $`(e^k)` of a basis $`(e_k)`. -/
theorem Module.Basis.sum_apply_smul_coord_toContinuousLinearMap {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 E) (ξ : E →L[𝕜] 𝕜) :
    ∑ k, ξ (b k) • LinearMap.toContinuousLinearMap (b.coord k) = ξ := by
  ext w
  simpa using LinearMap.congr_fun (b.sum_dual_apply_smul_coord ξ.toLinearMap) w

/-- A continuous linear map out of a finite-dimensional space is the sum of the rank-one maps
$`e^k \otimes L(e_k)` over a basis $`(e_k)` and its coordinate functionals $`(e^k)`. -/
theorem Module.Basis.sum_coord_smulRight {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 E)
    (L : E →L[𝕜] G) :
    ∑ k, (LinearMap.toContinuousLinearMap (b.coord k)).smulRight (L (b k)) = L := by
  ext w
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  simp_rw [← map_smul, ← map_sum, b.sum_repr]

/-- Linear maps out of the continuous linear maps {lean}`E →L[𝕜] G`, for a finite-dimensional
{lean}`E`, agree as soon as they agree on the rank-one maps $`\xi \otimes v`. -/
theorem LinearMap.ext_smulRight {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {T T' : (E →L[𝕜] G) →ₗ[𝕜] W}
    (h : ∀ (ξ : E →L[𝕜] 𝕜) (v : G), T (ξ.smulRight v) = T' (ξ.smulRight v)) : T = T' := by
  refine LinearMap.ext fun L ↦ ?_
  rw [← (Module.finBasis 𝕜 E).sum_coord_smulRight L]
  simp only [map_sum, h]

/-- Linear maps out of the continuous bilinear maps {lean}`E →L[𝕜] E' →L[𝕜] G`, for
finite-dimensional {lean}`E` and {lean}`E'`, agree as soon as they agree on the rank-one maps
$`\xi \otimes \eta \otimes v`, $`(u, w) \mapsto \xi(u) \eta(w) v`. -/
theorem LinearMap.ext_smulRight_smulRight {E' W : Type*} [AddCommGroup E'] [Module 𝕜 E']
    [TopologicalSpace E'] [IsTopologicalAddGroup E'] [ContinuousSMul 𝕜 E'] [FiniteDimensional 𝕜 E']
    [T2Space E'] [AddCommGroup W] [Module 𝕜 W] {T T' : (E →L[𝕜] E' →L[𝕜] G) →ₗ[𝕜] W}
    (h : ∀ (ξ : E →L[𝕜] 𝕜) (η : E' →L[𝕜] 𝕜) (v : G),
      T (ξ.smulRight (η.smulRight v)) = T' (ξ.smulRight (η.smulRight v))) :
    T = T' :=
  LinearMap.ext_smulRight fun ξ L ↦ LinearMap.congr_fun
    (LinearMap.ext_smulRight (T := T ∘ₗ ξ.smulRightₗ) (T' := T' ∘ₗ ξ.smulRightₗ)
      fun η v ↦ h ξ η v) L

/-- A continuous multilinear map on finite-dimensional spaces $`F(j)` with bases $`b(j)` is the sum,
over all tuples $`r` of basis indices, of the product of the coordinate functionals
$`\operatorname{coord}_{b(j)}(r(j))` times its value on the tuple of basis vectors $`b(j)(r(j))`. -/
theorem ContinuousMultilinearMap.sum_smulRight_apply_basis {κ : Type*} {F ι : κ → Type*}
    [Fintype κ] [DecidableEq κ] [∀ j, Fintype (ι j)] [∀ j, AddCommGroup (F j)] [∀ j, Module 𝕜 (F j)]
    [∀ j, TopologicalSpace (F j)] [∀ j, IsTopologicalAddGroup (F j)]
    [∀ j, ContinuousSMul 𝕜 (F j)] [∀ j, FiniteDimensional 𝕜 (F j)] [∀ j, T2Space (F j)]
    (T : ContinuousMultilinearMap 𝕜 F G) (b : ∀ j, Module.Basis (ι j) 𝕜 (F j)) :
    ∑ r : ∀ j, ι j, ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 κ 𝕜).compContinuousLinearMap fun j ↦
        LinearMap.toContinuousLinearMap ((b j).coord (r j))).smulRight (T fun j ↦ b j (r j)) =
      T := by
  classical
  refine ContinuousMultilinearMap.toMultilinearMap_injective <|
    Module.Basis.ext_multilinear b fun r ↦ ?_
  simp only [ContinuousMultilinearMap.coe_coe, sum_apply,
    ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hr'
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_smul]
  · simp

/-- Linear maps out of the continuous multilinear maps $`E \times \cdots \times E \to G`, for a
finite-dimensional {lean}`E`, agree as soon as they agree on the rank-one maps
$`\xi_1 \otimes \cdots \otimes \xi_m \otimes v`,
$`(u_1, \ldots, u_m) \mapsto \xi_1(u_1) \cdots \xi_m(u_m) v`. -/
theorem LinearMap.ext_mkPiRing_compContinuousLinearMap {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module 𝕜 W] {T T' : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →ₗ[𝕜] W}
    (h : ∀ (ξ : ι → E →L[𝕜] 𝕜) (v : G),
      T ((ContinuousMultilinearMap.mkPiRing 𝕜 ι v).compContinuousLinearMap ξ) =
        T' ((ContinuousMultilinearMap.mkPiRing 𝕜 ι v).compContinuousLinearMap ξ)) :
    T = T' := by
  classical
  refine LinearMap.ext fun A ↦ ?_
  rw [← A.sum_smulRight_apply_basis fun _ ↦ Module.finBasis 𝕜 E, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  -- Each summand is the rank-one map `mkPiRing` built from the coordinate functionals.
  convert h (fun i ↦ LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 E).coord (r i)))
    (A fun i ↦ Module.finBasis 𝕜 E (r i)) using 2 <;>
  · ext u
    simp [ContinuousMultilinearMap.mkPiRing_apply]

end SmulRight

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  {S D : Submodule 𝕜 E}

/-- A closed subspace of finite codimension and a dense subspace together span the whole space. -/
theorem sup_eq_top_of_dense (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)]
    (hD : Dense (D : Set E)) : S ⊔ D = ⊤ := by
  -- The image of `D` in the finite-dimensional Hausdorff quotient `E ⧸ S` is dense and closed.
  have hmap : D.map S.mkQ = ⊤ := by
    rw [← coe_eq_univ, ← (D.map S.mkQ).isClosed_of_finiteDimensional.closure_eq, map_coe]
    exact (S.mkQ_surjective.denseRange.dense_image S.continuous_mkQ hD).closure_eq
  rw [← comap_map_mkQ, hmap, comap_top]

/-- A closed subspace of finite codimension has a topological complement contained in any given
dense subspace. -/
theorem exists_le_isTopCompl_of_dense (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)]
    (hD : Dense (D : Set E)) : ∃ F ≤ D, IsTopCompl S F := by
  -- Complement `S ⊓ D` inside `D`.
  obtain ⟨F, hdisj, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : S ⊓ D ≤ D)
  have hFD : F ≤ D := hsup ▸ le_sup_right
  refine ⟨F, hFD, IsCompl.isTopCompl_of_finiteDimensional_quotient ⟨?_, ?_⟩ hS⟩
  · rw [disjoint_iff, ← inf_eq_right.mpr hFD, ← inf_assoc, ← disjoint_iff]
    exact hdisj
  · rw [codisjoint_iff, ← sup_eq_top_of_dense hS hD, ← hsup, ← sup_assoc,
      sup_inf_self]

/-- The intersection of a closed subspace {lean}`S` of finite codimension with a dense subspace is
dense in {lean}`S`. -/
theorem closure_inf_eq_of_dense (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)]
    (hD : Dense (D : Set E)) : closure ((S ⊓ D : Submodule 𝕜 E) : Set E) = S := by
  obtain ⟨F, hFD, hF⟩ := exists_le_isTopCompl_of_dense hS hD
  -- The continuous projection onto `S` along `F ≤ D` maps `D` into `S ⊓ D` and fixes `S`.
  have hPD : S.projection F hF.isCompl '' D ⊆ (S ⊓ D : Submodule 𝕜 E) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨projection_apply_mem hF.isCompl x, ?_⟩
    rw [SetLike.mem_coe, projection_eq_self_sub_projection hF.isCompl.symm x]
    exact D.sub_mem hx (hFD (projection_apply_mem _ x))
  refine (closure_minimal (by simp) hS).antisymm fun x hx ↦ ?_
  rw [← (projection_eq_self_iff hF.isCompl x).mpr hx]
  exact closure_mono hPD (mem_closure_image hF.continuous_projection.continuousAt (hD x))

end Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousSMul 𝕜 F] [T2Space F]

/-- *A linear map with dense range out of a finite-dimensional space is surjective*, since its
range is a finite-dimensional, hence closed, subspace of the Hausdorff topological vector space. -/
theorem surjective_of_denseRange {f : E →ₗ[𝕜] F} (hf : DenseRange f) :
    Function.Surjective f := fun y ↦
  LinearMap.mem_range.mp <| (LinearMap.range f).isClosed_of_finiteDimensional.closure_subset_iff.mpr
    (LinearMap.coe_range f).ge (hf y)

end LinearMap

/-- A dense-range linear map sends a spanning set to a spanning set over the larger field in a
finite-dimensional Hausdorff target. -/
theorem DenseRange.span_image_eq_top {R 𝕜 E F : Type*} [Semiring R]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [SMul R 𝕜]
    [AddCommMonoid E] [Module R E] [AddCommGroup F] [Module R F] [Module 𝕜 F]
    [IsScalarTower R 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    [ContinuousSMul 𝕜 F] [FiniteDimensional 𝕜 F] {f : E →ₗ[R] F} (hf : DenseRange f)
    {t : Set E} (ht : Submodule.span R t = ⊤) : Submodule.span 𝕜 (f '' t) = ⊤ := by
  have himage := Submodule.image_span_subset_span f t
  rw [ht, Submodule.top_coe, Set.image_univ] at himage
  let P := Submodule.span 𝕜 (f '' t)
  have hd : Dense (P : Set F) := hf.mono (himage.trans (Submodule.span_subset_span R 𝕜 _))
  exact SetLike.coe_injective (P.isClosed_of_finiteDimensional.dense_iff.mp hd)

namespace LinearMap

variable {𝕜 X F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [Module 𝕜 G]
  [ContinuousSMul 𝕜 G]

/-- *A linear map vanishing on the kernel of a continuous finite-rank map is continuous.* If
{lean}`J` is continuous into a finite-dimensional Hausdorff topological vector space and {lean}`Λ`
vanishes on the kernel of {lean}`J`, then {lean}`Λ` factors through the finite-dimensional range of
{lean}`J`, hence is continuous. -/
theorem continuous_of_ker_le_ker {J : X →ₗ[𝕜] F} {Λ : X →ₗ[𝕜] G} (hJ : Continuous J)
    (h : ker J ≤ ker Λ) : Continuous Λ := by
  let L : range J →ₗ[𝕜] G := (ker J).liftQ Λ h ∘ₗ J.quotKerEquivRange.symm.toLinearMap
  have hΛ : ⇑Λ = L ∘ J.rangeRestrict := by
    ext x
    have hx : J.quotKerEquivRange.symm (J.rangeRestrict x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (J.quotKerEquivRange_apply_mk x).symm
    simp [L, hx]
  rw [hΛ]
  exact L.continuous_of_finiteDimensional.comp (hJ.subtype_mk _)

end LinearMap

namespace ContinuousAffineMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F] [T2Space F]

/-- An injective continuous affine map with finite-dimensional domain is a closed embedding: it is
the translate of its linear part, which is an injective linear map, by {lean}`f 0`. This is the
affine companion of {name}`LinearMap.isClosedEmbedding_of_injective`. -/
theorem isClosedEmbedding_of_injective {f : E →ᴬ[𝕜] F} (hf : Function.Injective f) :
    Topology.IsClosedEmbedding f := by
  have : T2Space E := T2Space.of_injective_continuous hf f.cont
  have hker : LinearMap.ker (f.contLinear : E →ₗ[𝕜] F) = ⊥ :=
    LinearMap.ker_eq_bot.2 (f.toAffineMap.linear_injective_iff.2 hf)
  have hf' : ⇑f = (· + f 0) ∘ f.contLinear := by
    ext x
    have h := (f : E →ᵃ[𝕜] F).linear_apply_vsub x 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    simp [h]
  rw [hf']
  exact (Homeomorph.addRight (f 0)).isClosedEmbedding.comp
    (LinearMap.isClosedEmbedding_of_injective hker)

end ContinuousAffineMap

/-- The affine line $`t \mapsto y + t \cdot e` through {lean}`y` in a nonzero direction {lean}`e` of
a Hausdorff topological vector space is a closed embedding of the scalars. -/
theorem TauCeti.isClosedEmbedding_add_smul_left {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
    [ContinuousSMul 𝕜 E] [T2Space E] (y : E) {e : E} (he : e ≠ 0) :
    Topology.IsClosedEmbedding fun t : 𝕜 => y + t • e :=
  (Homeomorph.addLeft y).isClosedEmbedding.comp (isClosedEmbedding_smul_left he)

/-- A function continuous along an affine line parametrization is continuous on its range. -/
theorem Continuous.continuousOn_range_affineLine {𝕜 E Y : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [TopologicalSpace Y]
    {f : E → Y} {a v : E} (h : Continuous fun t : 𝕜 ↦ f (a + t • v)) :
    ContinuousOn f (Set.range fun t : 𝕜 ↦ a + t • v) := by
  by_cases hv : v = 0
  · simp [hv]
  · have he := TauCeti.isClosedEmbedding_add_smul_left (𝕜 := 𝕜) a hv
    rw [← Set.image_univ]
    exact he.isInducing.continuousOn_image_iff.mpr h.continuousOn

/-- *Finite quotients along a dense algebra map.* Let $`f : A \to B` be a {lean}`K`-algebra map with
dense range into a topological {lean}`K`-algebra, and {lean}`J` an ideal of {lean}`B` with $`B / J`
Hausdorff. If $`A / (J \cap A)` is finite over {lean}`K`, then the induced map
$`A / (J \cap A) \to B / J` is bijective. -/
theorem Ideal.quotientMapₐ_bijective_of_denseRange {K A B : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [TopologicalSpace B]
    [IsTopologicalRing B] [ContinuousSMul K B] {f : A →ₐ[K] B} (hf : DenseRange f) (J : Ideal B)
    [T2Space (B ⧸ J)] [Module.Finite K (A ⧸ J.comap (f : A →+* B))] :
    Function.Bijective (Ideal.quotientMapₐ J f le_rfl) := by
  have : ContinuousSMul K (B ⧸ J) := continuousSMul_of_algebraMap K (B ⧸ J) <| by
    rw [IsScalarTower.algebraMap_eq K B (B ⧸ J), RingHom.coe_comp, Ideal.Quotient.algebraMap_eq]
    exact continuous_quot_mk.comp (continuous_algebraMap K B)
  -- The range contains the dense image of `A` in `B ⧸ J`.
  refine ⟨Ideal.quotientMap_injective, LinearMap.surjective_of_denseRange
    (f := (Ideal.quotientMapₐ J f le_rfl).toLinearMap) (Dense.mono ?_
      ((Ideal.Quotient.mk_surjective (I := J)).denseRange.comp hf continuous_quotient_mk'))⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩
