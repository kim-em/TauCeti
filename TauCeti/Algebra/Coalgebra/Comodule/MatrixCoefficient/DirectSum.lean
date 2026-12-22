/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Isotypic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Simple
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.DirectSum.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums of coefficient spaces

For a family of right comodules $`M_i` over a coalgebra $`C`, the coefficient maps
$`M_i^* \otimes M_i \to C`, $`\varphi \otimes m \mapsto (\varphi \otimes id) \rho(m)`, assemble into
one linear map $`\bigoplus_i M_i^* \otimes M_i \to C`
({forward}`TauCeti.Comodule.directSumMatrixCoefficientTensor`). For the coordinate Hopf algebra of
an affine group $`G`, the image of $`\varphi \otimes m` in the summand of $`M_i` is the regular
function $`g \mapsto \varphi(g m)`. The range of the map is the sum of the coefficient spaces of the
$`M_i`.

Let the $`M_i` be simple comodules over a field, no two of which are isomorphic. The coefficient
spaces of the $`M_i` are independent
({name}`TauCeti.Comodule.iSupIndep_matrixCoefficientSubmodule`), and the relations among the matrix
coefficients of one simple comodule are the balancing relations
$`\varphi \otimes f m - (\varphi \circ f) \otimes m` for its comodule endomorphisms $`f`
({name}`TauCeti.Comodule.ker_matrixCoefficientTensor`). So an element of
$`\bigoplus_i M_i^* \otimes M_i` has matrix coefficient zero exactly when each component is a
combination of balancing relations
({forward}`TauCeti.Comodule.directSumMatrixCoefficientTensor_eq_zero_iff`): the map identifies the
direct sum of the tensor products of $`M_i^*` and $`M_i`, balanced over the endomorphism rings, with
the sum of the coefficient spaces. Explicitly, the induced map on the direct sum of the balanced
tensor products $`M_i^* \otimes_{E_i} M_i` over the rings $`E_i` of comodule endomorphisms
({forward}`TauCeti.Comodule.directSumBalancedMatrixCoefficientTensor`) is injective over any field
({forward}`TauCeti.Comodule.directSumBalancedMatrixCoefficientTensor_injective`). When the
endomorphisms of each $`M_i` are scalars, as they are over an algebraically closed field, there are
no balancing relations, so the map on $`\bigoplus_i M_i^* \otimes M_i` is itself injective
({forward}`TauCeti.Comodule.directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id`).
Neither step uses linear reductivity, so this holds in every characteristic and for every coalgebra;
what can fail without linear reductivity is surjectivity. For a linearly reductive coalgebra the map
is surjective on a family containing exactly one copy of each simple right coideal of $`C` up to
isomorphism (such a family exists by
{name}`TauCeti.Comodule.exists_simple_family_pairwise_complete`), so the balanced map is bijective,
and the map on $`\bigoplus_i M_i^* \otimes M_i` is bijective when the field is algebraically closed;
these algebraic Peter–Weyl theorems are
{name (scope := "TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.PeterWeyl")}`TauCeti.Coalgebra.IsLinearlyReductive.balancedPeterWeylEquiv`
and
{name (scope := "TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.PeterWeyl")}`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquiv`.

## Main declarations

* {forward}`TauCeti.Comodule.directSumMatrixCoefficientTensor`: the map
  $`\bigoplus_i M_i^* \otimes M_i \to C`.
* {forward}`TauCeti.Comodule.range_directSumMatrixCoefficientTensor`: its range is
  $`\bigsqcup_i C(M_i)`.
* {forward}`TauCeti.Comodule.directSumMatrixCoefficientTensor_eq_zero_iff`: over any field, the
  kernel for pairwise non-isomorphic simple comodules consists of the componentwise balancing
  relations.
* {forward}`TauCeti.Comodule.directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id`:
  injectivity over any field for pairwise non-isomorphic simple comodules whose endomorphisms are
  scalars.
* {forward}`TauCeti.Comodule.directSumMatrixCoefficientTensor_injective`: injectivity over an
  algebraically closed field for pairwise non-isomorphic simple comodules.
* {forward}`TauCeti.Comodule.directSumBalancedMatrixCoefficientTensor`: the induced map on the
  direct sum of the tensor products of $`M_i^*` and $`M_i` balanced over the comodule endomorphisms
  of $`M_i`.
* {forward}`TauCeti.Comodule.directSumBalancedMatrixCoefficientTensor_injective`: its injectivity
  over any field for pairwise non-isomorphic simple comodules.

## References

* M. Sweedler, _Hopf Algebras_ (1969), Chapters II and XIV.
* J. S. Milne, _Algebraic Groups_ (2017), §12, matrix coefficients.
-/

public noncomputable section

open scoped TensorProduct DirectSum

namespace TauCeti.Comodule

section CommSemiring

variable {R C ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, Comodule R C (M i)]

/-- The coefficient maps $`M_i^* \otimes M_i \to C` of a family of right comodules, assembled on the
direct sum $`\bigoplus_i M_i^* \otimes M_i`. On the summand of $`M_i` it sends $`\varphi \otimes m`
to the matrix coefficient $`(\varphi \otimes id) \rho(m)`. -/
def directSumMatrixCoefficientTensor : (⨁ i, Module.Dual R (M i) ⊗[R] M i) →ₗ[R] C :=
  DirectSum.toModule R ι C fun i ↦ matrixCoefficientTensor (R := R) (C := C) (M := M i)

/-- On the summand of $`M_i`, {name}`directSumMatrixCoefficientTensor` is the coefficient map of
$`M_i`. -/
@[simp]
theorem directSumMatrixCoefficientTensor_lof (i : ι) (z : Module.Dual R (M i) ⊗[R] M i) :
    directSumMatrixCoefficientTensor (C := C) M (DirectSum.lof R ι _ i z) =
      matrixCoefficientTensor (R := R) (C := C) z := by
  rw [directSumMatrixCoefficientTensor, DirectSum.toModule_lof]

/-- The coefficient map of $`M_i`, with its codomain restricted to the coefficient space. -/
private def matrixCoefficientTensorCodRestrict (i : ι) :
    Module.Dual R (M i) ⊗[R] M i →ₗ[R] matrixCoefficientSubmodule (R := R) (C := C) (M := M i) :=
  (matrixCoefficientTensor (R := R) (C := C) (M := M i)).codRestrict _ fun z ↦ by
    rw [← range_matrixCoefficientTensor]
    exact LinearMap.mem_range_self _ z

omit [DecidableEq ι] in
private theorem matrixCoefficientTensorCodRestrict_surjective (i : ι) :
    Function.Surjective (matrixCoefficientTensorCodRestrict (R := R) (C := C) M i) := by
  rintro ⟨c, hc⟩
  rw [← range_matrixCoefficientTensor] at hc
  obtain ⟨z, rfl⟩ := hc
  exact ⟨z, Subtype.ext (by simp [matrixCoefficientTensorCodRestrict])⟩

/-- The assembled coefficient map factors through the direct sum of the coefficient spaces. -/
private theorem directSumMatrixCoefficientTensor_eq_comp :
    directSumMatrixCoefficientTensor (C := C) M =
      DirectSum.coeLinearMap (fun i ↦ matrixCoefficientSubmodule (R := R) (C := C) (M := M i)) ∘ₗ
        DirectSum.lmap (matrixCoefficientTensorCodRestrict (R := R) (C := C) M) := by
  ext i z
  simp [matrixCoefficientTensorCodRestrict]

/-- The range of the assembled coefficient map is the sum of the coefficient spaces. -/
theorem range_directSumMatrixCoefficientTensor :
    LinearMap.range (directSumMatrixCoefficientTensor (C := C) M) =
      ⨆ i, matrixCoefficientSubmodule (R := R) (C := C) (M := M i) := by
  rw [directSumMatrixCoefficientTensor_eq_comp, LinearMap.range_comp_of_range_eq_top,
    DirectSum.range_coeLinearMap]
  exact LinearMap.range_eq_top.mpr <|
    (DirectSum.lmap_surjective _).mpr (matrixCoefficientTensorCodRestrict_surjective M)

end CommSemiring

section CommRing

variable {R C ι : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, Comodule R C (M i)]

/-- The coefficient maps of a family of right comodules, assembled on the direct sum of the tensor
products $`M_i^* \otimes_{E_i} M_i` of $`M_i^*` and $`M_i` balanced over the ring $`E_i` of comodule
endomorphisms of $`M_i`. On the summand of $`M_i` it sends $`\varphi \otimes m` to the matrix
coefficient $`(\varphi \otimes id) \rho(m)`. -/
def directSumBalancedMatrixCoefficientTensor :
    (⨁ i, BalancedTensorProduct R (Hom R C (M i) (M i)) (Module.Dual R (M i)) (M i)) →ₗ[R] C :=
  DirectSum.toModule R ι C fun i ↦ balancedMatrixCoefficientTensor R C (M i)

/-- On the summand of $`M_i`, {name}`directSumBalancedMatrixCoefficientTensor` is the balanced
coefficient map of $`M_i`. -/
@[simp]
theorem directSumBalancedMatrixCoefficientTensor_lof (i : ι)
    (x : BalancedTensorProduct R (Hom R C (M i) (M i)) (Module.Dual R (M i)) (M i)) :
    directSumBalancedMatrixCoefficientTensor (C := C) M (DirectSum.lof R ι _ i x) =
      balancedMatrixCoefficientTensor R C (M i) x := by
  rw [directSumBalancedMatrixCoefficientTensor, DirectSum.toModule_lof]

/-- The assembled coefficient map is the assembled balanced coefficient map composed with the
componentwise quotient maps. -/
@[simp]
theorem directSumBalancedMatrixCoefficientTensor_comp_lmap_mkQ :
    directSumBalancedMatrixCoefficientTensor (C := C) M ∘ₗ
        DirectSum.lmap (fun i ↦ BalancedTensorProduct.mkQ R (Hom R C (M i) (M i))) =
      directSumMatrixCoefficientTensor M := by
  ext i z
  simp

omit [DecidableEq ι] in
/-- The componentwise quotient maps onto the balanced tensor products are jointly surjective. -/
private theorem lmap_mkQ_surjective :
    Function.Surjective (DirectSum.lmap fun i ↦
      BalancedTensorProduct.mkQ R (Hom R C (M i) (M i)) (M := Module.Dual R (M i)) (N := M i)) :=
  (DirectSum.lmap_surjective _).mpr fun i ↦
    BalancedTensorProduct.mkQ_surjective R (Hom R C (M i) (M i))

/-- The range of the assembled balanced coefficient map is the sum of the coefficient spaces. -/
theorem range_directSumBalancedMatrixCoefficientTensor :
    LinearMap.range (directSumBalancedMatrixCoefficientTensor (C := C) M) =
      ⨆ i, matrixCoefficientSubmodule (R := R) (C := C) (M := M i) := by
  rw [← range_directSumMatrixCoefficientTensor,
    ← directSumBalancedMatrixCoefficientTensor_comp_lmap_mkQ,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (lmap_mkQ_surjective M))]

end CommRing

section Field

universe u v

variable {k : Type u} {C : Type v} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- *The relations among the matrix coefficients of non-isomorphic simple comodules.* Over any
field, for a family of simple comodules with no nonzero morphism between distinct members, an
element of $`\bigoplus_i M_i^* \otimes M_i` has matrix coefficient zero exactly when each of its
components is a combination of the balancing relations
$`\varphi \otimes f m - (\varphi \circ f) \otimes m` of that summand, for comodule endomorphisms
$`f` of $`M_i`. So there are no relations between different summands, and the relations within one
summand are those of the tensor product balanced over its endomorphism ring. -/
theorem directSumMatrixCoefficientTensor_eq_zero_iff {ι : Type*} [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Comodule k C (M i)]
    [∀ i, IsSimpleOrder (Subcomodule k C (M i))]
    (hM : Pairwise fun i j ↦ ∀ f : Hom k C (M i) (M j), f = 0)
    {x : ⨁ i, Module.Dual k (M i) ⊗[k] M i} :
    directSumMatrixCoefficientTensor (C := C) M x = 0 ↔
      ∀ i, x i ∈ balancingSubmodule k C (M i) := by
  have hinj : Function.Injective (DirectSum.coeLinearMap fun i ↦
      matrixCoefficientSubmodule (R := k) (C := C) (M := M i)) :=
    (iSupIndep_matrixCoefficientSubmodule M hM).dfinsupp_lsum_injective
  rw [directSumMatrixCoefficientTensor_eq_comp, LinearMap.comp_apply, map_eq_zero_iff _ hinj,
    DirectSum.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have : Module.Finite k (M i) := finite_of_isSimpleOrder (C := C)
  rw [DirectSum.lmap_apply, DirectSum.zero_apply,
    ← ker_matrixCoefficientTensor isCompletelyReducible_of_isSimpleOrder, LinearMap.mem_ker,
    Subtype.ext_iff]
  simp [matrixCoefficientTensorCodRestrict]

/-- *The balanced coefficient maps of non-isomorphic simple comodules are jointly injective.*
Over any field, for a family of simple comodules with no nonzero morphism between distinct
members, the coefficient map is injective on the direct sum of the tensor products of $`M_i^*` and
$`M_i` balanced over the division rings of comodule endomorphisms of the $`M_i`. -/
theorem directSumBalancedMatrixCoefficientTensor_injective {ι : Type*} [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Comodule k C (M i)]
    [∀ i, IsSimpleOrder (Subcomodule k C (M i))]
    (hM : Pairwise fun i j ↦ ∀ f : Hom k C (M i) (M j), f = 0) :
    Function.Injective (directSumBalancedMatrixCoefficientTensor (R := k) (C := C) M) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := lmap_mkQ_surjective M x
  rw [← LinearMap.comp_apply, directSumBalancedMatrixCoefficientTensor_comp_lmap_mkQ,
    directSumMatrixCoefficientTensor_eq_zero_iff M hM] at hx
  ext i
  rw [DirectSum.lmap_apply, DirectSum.zero_apply, BalancedTensorProduct.mkQ_eq_zero_iff,
    balancedTensorRelations_eq_balancingSubmodule]
  exact hx i

/-- *The coefficient maps of non-isomorphic simple comodules with scalar endomorphisms are
jointly injective.* Over any field, for a family of simple comodules with no nonzero morphism
between distinct members, each of which has only the scalars as comodule endomorphisms, the map
$`\bigoplus_i M_i^* \otimes M_i \to C` is injective. -/
theorem directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id {ι : Type*}
    [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, Comodule k C (M i)] [∀ i, IsSimpleOrder (Subcomodule k C (M i))]
    (hM : Pairwise fun i j ↦ ∀ f : Hom k C (M i) (M j), f = 0)
    (hend : ∀ i, ∀ f : Hom k C (M i) (M i), ∃ c : k, f = c • Hom.id k C (M i)) :
    Function.Injective (directSumMatrixCoefficientTensor (R := k) (C := C) M) := by
  rw [directSumMatrixCoefficientTensor]
  refine iSupIndep.directSum_toModule_injective (M := fun i ↦ Module.Dual k (M i) ⊗[k] M i) ?_
    fun i ↦ matrixCoefficientTensor_injective_of_forall_exists_eq_smul_id (hend i)
  simpa only [range_matrixCoefficientTensor] using iSupIndep_matrixCoefficientSubmodule M hM

/-- *The coefficient maps of non-isomorphic simple comodules are jointly injective.* Over an
algebraically closed field, for a family of simple comodules with no nonzero morphism between
distinct members, the map $`\bigoplus_i M_i^* \otimes M_i \to C` is injective. -/
theorem directSumMatrixCoefficientTensor_injective [IsAlgClosed k] {ι : Type*} [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Comodule k C (M i)]
    [∀ i, IsSimpleOrder (Subcomodule k C (M i))]
    (hM : Pairwise fun i j ↦ ∀ f : Hom k C (M i) (M j), f = 0) :
    Function.Injective (directSumMatrixCoefficientTensor (R := k) (C := C) M) :=
  directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id M hM
    fun _ f ↦ f.exists_eq_smul_id

end Field

end TauCeti.Comodule
