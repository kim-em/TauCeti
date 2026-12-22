/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cosemisimple
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Biregular
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.LinearAlgebra.TensorProduct.Balanced.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic Peter–Weyl theorem

Let $`C` be a linearly reductive coalgebra over a field $`k`, for instance the coordinate Hopf
algebra $`O(G)` of a linearly reductive affine group. Let $`(V_i)` be a family of simple comodules
containing exactly one copy of each simple comodule up to isomorphism: there is no nonzero
morphism between distinct members, and every simple right coideal of $`C` admits a nonzero
morphism to some member. Over an algebraically closed field the coefficient maps
$`\varphi \otimes v \mapsto (\varphi \otimes id) \rho(v)` then identify

```
⨁ᵢ Vᵢ* ⊗ Vᵢ ≃ C
```

({forward}`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquiv`). For $`C = O(G)`, the element
$`\varphi \otimes v` of the summand of $`V_i` goes to the regular function
$`g \mapsto \varphi(g v)`. Surjectivity holds over every field, since a linearly reductive coalgebra
is spanned by the coefficient spaces of its simple right coideals; injectivity is
{name}`TauCeti.Comodule.directSumMatrixCoefficientTensor_injective` and uses only that $`k` is
algebraically closed. In particular, a finite family gives $`\dim C = \sum_i (\dim V_i)^2`
({forward}`TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_sq`).

Algebraic closure is used only to make the comodule endomorphisms of each $`V_i` scalars. Over any
field, a family of simple comodules with scalar endomorphisms gives the same isomorphism
({forward}`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId`); this covers
a split group such as $`\operatorname{SL}_2` over a field of characteristic zero which is not
algebraically closed.

The coaction of $`C` on itself by comultiplication corresponds to the coaction on the right factors
$`V_i` ({name}`TauCeti.Comodule.comul_matrixCoefficient`), and for a Hopf algebra the left regular
coaction corresponds to the dual coaction on the left factors $`V_i^*`
({name}`TauCeti.Comodule.leftRegularCoact_matrixCoefficient`). Together: for a linearly reductive
Hopf algebra $`H = O(G)`, the Peter–Weyl isomorphism is an isomorphism of representations of
$`G \times G`, for the two-sided regular action $`((a, b) \cdot f)(g) = f(a^{-1} g b)` on $`H` and
the action on $`\bigoplus_i V_i^* \otimes V_i` in which the first factor acts on the $`V_i^*` and
the second on the $`V_i`
({forward}`TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquiv`).

Over a field which is not algebraically closed the summand $`V_i^* \otimes V_i` is larger than the
coefficient space of $`V_i` as soon as $`V_i` has endomorphisms other than scalars. The assembled
coefficient map is still surjective, and an element is in its kernel exactly when each component is
a combination of the balancing relations $`\varphi \otimes f v - (\varphi \circ f) \otimes v`, for
comodule endomorphisms $`f` of $`V_i`
({name}`TauCeti.Comodule.directSumMatrixCoefficientTensor_eq_zero_iff`). So over any field the
coefficient maps identify

```
⨁ᵢ Vᵢ* ⊗_{Eᵢ} Vᵢ ≃ C,
```

where $`E_i` is the division algebra of comodule endomorphisms of $`V_i`, acting on $`V_i` by
evaluation and on $`V_i^*` on the right by precomposition, and the balanced tensor product is
{name}`TauCeti.BalancedTensorProduct`
({forward}`TauCeti.Coalgebra.IsLinearlyReductive.balancedPeterWeylEquiv`). No assumption that the
simple comodules have scalar commutant is made. The summand of $`V_i` has dimension
$`(\dim V_i)^2 / \dim E_i`, so a finite family gives $`\dim C = \sum_i (\dim V_i)^2 / \dim E_i`
({forward}`TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_sq_div_finrank_hom`). For the
norm-one torus of $`\mathbb{C}` over $`\mathbb{R}`, the rotation representation on $`\mathbb{R}^2`
has $`E_i = \mathbb{C}` and contributes a two-dimensional summand, not a four-dimensional one. The
decomposition into the actual simple coefficient spaces is
{name (scope := "TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Decomposition")}`TauCeti.Coalgebra.IsLinearlyReductive.isInternal_simpleCoefficientSubmodules`.

For a linearly reductive Hopf algebra $`H = O(G)` over any field, this isomorphism is again an
isomorphism of representations of $`G \times G`. The balancing relations are stable under
$`G \times G`, so $`G \times G` acts on each $`V_i^* \otimes_{E_i} V_i`, the first factor on
$`V_i^*` and the second on $`V_i` ({name}`TauCeti.Comodule.balancedDualTensor`), and the isomorphism
intertwines the direct sum of these actions with the two-sided regular action
({forward}`TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_balancedPeterWeylEquiv`).

## Main declarations

* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.directSumMatrixCoefficientTensor_surjective`: the
  coefficient maps of a complete family of simple comodules are jointly surjective.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId`: the
  algebraic Peter–Weyl isomorphism over any field, for simple comodules with only scalar
  endomorphisms, and
  {forward}`TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquivOfForallExistsEqSmulId`,
  its two-sided equivariance for a Hopf algebra.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquiv`: the algebraic Peter–Weyl
  isomorphism.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquiv_symm_matrixCoefficient`: its
  inverse on a matrix coefficient.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.exists_peterWeylEquiv`: such an isomorphism exists
  for some family of simple comodules.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_sq`: the dimension formula.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquiv`: for a Hopf
  algebra, the Peter–Weyl isomorphism intertwines the two-sided regular coaction with the direct sum
  of the external coactions of the dual comodules $`V_i^*` and the $`V_i`.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.balancedPeterWeylEquiv`: the algebraic Peter–Weyl
  isomorphism over an arbitrary field, on the direct sum of the tensor products of $`V_i^*` and
  $`V_i` balanced over the comodule endomorphisms of $`V_i`.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.balancedPeterWeylEquiv_symm_matrixCoefficient`:
  its inverse on a matrix coefficient.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.exists_balancedPeterWeylEquiv`: such an
  isomorphism exists for some family of simple comodules.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_finrank_matrixCoefficientSubmodule`
  and {forward}`TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_sq_div_finrank_hom`: the
  dimension formulas over an arbitrary field.
* {forward}`TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_balancedPeterWeylEquiv`: for a Hopf
  algebra over an arbitrary field, the Peter–Weyl isomorphism intertwines the two-sided regular
  coaction with the direct sum of the coactions of $`H \otimes H` on the balanced tensor products of
  the dual comodules $`V_i^*` and the $`V_i`.

## References

* M. Sweedler, _Hopf Algebras_ (1969), Chapter XIV, cosemisimple coalgebras.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 12, the regular representation of a linearly
  reductive group.
-/

public noncomputable section

open scoped TensorProduct DirectSum

namespace TauCeti.Coalgebra.IsLinearlyReductive

universe u v

variable {k : Type u} [Field k]
  {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
  {ι : Type*} [DecidableEq ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Comodule k C (V i)] [∀ i, IsSimpleOrder (Subcomodule k C (V i))]

/-- For a linearly reductive coalgebra over any field, the coefficient maps of a family of simple
comodules to which every simple right coideal admits a nonzero morphism are jointly
surjective. -/
theorem directSumMatrixCoefficientTensor_surjective (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Function.Surjective (Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) V) := by
  rw [← LinearMap.range_eq_top, Comodule.range_directSumMatrixCoefficientTensor, eq_top_iff,
    ← hC.iSup_matrixCoefficientSubmodule_eq_top]
  refine iSup₂_le fun S hS ↦ ?_
  have := Subcomodule.isSimpleOrder_of_isAtom hS
  obtain ⟨i, f, hf⟩ := hV S hS
  rw [Comodule.matrixCoefficientSubmodule_eq_of_ne_zero hf]
  exact le_iSup (fun i ↦ Comodule.matrixCoefficientSubmodule (R := k) (C := C) (M := V i)) i

/-- *The algebraic Peter–Weyl theorem for simple comodules with scalar endomorphisms.* Over any
field, a linearly reductive coalgebra {lean}`C` is the direct sum of the spaces
$`V_i^* \otimes V_i`, for any family $`(V_i)` of pairwise non-isomorphic simple comodules, each with
only the scalars as comodule endomorphisms, to one of which every simple right coideal admits a
nonzero morphism. The isomorphism sends $`\varphi \otimes v` in the summand of $`V_i` to the matrix
coefficient $`(\varphi \otimes id) \rho(v)`. -/
def peterWeylEquivOfForallExistsEqSmulId (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hend : ∀ i, ∀ f : Comodule.Hom k C (V i) (V i), ∃ c : k, f = c • Comodule.Hom.id k C (V i))
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    (⨁ i, Module.Dual k (V i) ⊗[k] V i) ≃ₗ[k] C :=
  LinearEquiv.ofBijective (Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) V)
    ⟨Comodule.directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id V hV hend,
      directSumMatrixCoefficientTensor_surjective V hC hV'⟩

/-- The Peter–Weyl isomorphism for simple comodules with scalar endomorphisms is the assembled
coefficient map. -/
@[simp]
theorem coe_peterWeylEquivOfForallExistsEqSmulId (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hend : ∀ i, ∀ f : Comodule.Hom k C (V i) (V i), ∃ c : k, f = c • Comodule.Hom.id k C (V i))
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    ⇑(peterWeylEquivOfForallExistsEqSmulId V hC hV hend hV') =
      Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) V :=
  (rfl)

/-- The inverse Peter–Weyl isomorphism for simple comodules with scalar endomorphisms sends the
matrix coefficient of $`\varphi \otimes v` to $`\varphi \otimes v` in the summand of $`V_i`. -/
@[simp]
theorem peterWeylEquivOfForallExistsEqSmulId_symm_matrixCoefficient
    (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hend : ∀ i, ∀ f : Comodule.Hom k C (V i) (V i), ∃ c : k, f = c • Comodule.Hom.id k C (V i))
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0)
    (i : ι) (φ : Module.Dual k (V i)) (v : V i) :
    (peterWeylEquivOfForallExistsEqSmulId V hC hV hend hV').symm
        (Comodule.matrixCoefficient (C := C) φ v) =
      DirectSum.lof k ι (fun i ↦ Module.Dual k (V i) ⊗[k] V i) i (φ ⊗ₜ v) := by
  rw [LinearEquiv.symm_apply_eq, coe_peterWeylEquivOfForallExistsEqSmulId,
    Comodule.directSumMatrixCoefficientTensor_lof, Comodule.matrixCoefficientTensor_tmul]

/-- *The algebraic Peter–Weyl theorem.* Over an algebraically closed field, a linearly reductive
coalgebra {lean}`C` is the direct sum of the spaces $`V_i^* \otimes V_i`, for any family $`(V_i)` of
pairwise non-isomorphic simple comodules to one of which every simple right coideal admits a nonzero
morphism. The isomorphism sends $`\varphi \otimes v` in the summand of $`V_i` to the matrix
coefficient $`(\varphi \otimes id) \rho(v)`. -/
def peterWeylEquiv [IsAlgClosed k] (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    (⨁ i, Module.Dual k (V i) ⊗[k] V i) ≃ₗ[k] C :=
  peterWeylEquivOfForallExistsEqSmulId V hC hV (fun _ f ↦ f.exists_eq_smul_id) hV'

/-- The Peter–Weyl isomorphism is the assembled coefficient map. -/
@[simp]
theorem coe_peterWeylEquiv [IsAlgClosed k] (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    ⇑(peterWeylEquiv V hC hV hV') = Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) V :=
  (rfl)

/-- The inverse Peter–Weyl isomorphism sends the matrix coefficient of $`\varphi \otimes v` to
$`\varphi \otimes v` in the summand of $`V_i`. -/
@[simp]
theorem peterWeylEquiv_symm_matrixCoefficient [IsAlgClosed k]
    (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0)
    (i : ι) (φ : Module.Dual k (V i)) (v : V i) :
    (peterWeylEquiv V hC hV hV').symm (Comodule.matrixCoefficient (C := C) φ v) =
      DirectSum.lof k ι (fun i ↦ Module.Dual k (V i) ⊗[k] V i) i (φ ⊗ₜ v) :=
  peterWeylEquivOfForallExistsEqSmulId_symm_matrixCoefficient V hC hV
    (fun _ f ↦ f.exists_eq_smul_id) hV' i φ v

omit [DecidableEq ι] in
/-- *Dimension formula.* Over an algebraically closed field, the dimension of a linearly
reductive coalgebra is the sum of the squares of the dimensions of a finite family of
representatives of its simple comodules. -/
theorem finrank_eq_sum_sq [IsAlgClosed k] [Fintype ι] (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Module.finrank k C = ∑ i, Module.finrank k (V i) ^ 2 := by
  classical
  have (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := C)
  rw [← (peterWeylEquiv V hC hV hV').finrank_eq, Module.finrank_directSum]
  simp [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, sq]

/-- Over an algebraically closed field, every linearly reductive coalgebra is isomorphic to
$`\bigoplus_i V_i^* \otimes V_i` for some family of simple comodules, by the assembled coefficient
map. -/
theorem exists_peterWeylEquiv [IsAlgClosed k] (hC : IsLinearlyReductive.{u, v, u} k C) :
    ∃ (ι : Type v) (_ : DecidableEq ι) (V : ι → ComoduleCat.{u, v, v} k C)
      (_ : ∀ i, IsSimpleOrder (Subcomodule k C (V i)))
      (e : (⨁ i, Module.Dual k (V i) ⊗[k] V i) ≃ₗ[k] C),
      ⇑e = Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) (fun i ↦ V i) := by
  classical
  obtain ⟨ι, V, hsimple, hV, hV'⟩ :=
    Comodule.exists_simple_family_pairwise_complete (k := k) (C := C)
  exact ⟨ι, inferInstance, V, hsimple, peterWeylEquiv _ hC hV hV', coe_peterWeylEquiv _ hC hV hV'⟩

/-! ### Arbitrary fields -/

/-- For a linearly reductive coalgebra over any field, the balanced coefficient maps of a family
of simple comodules to which every simple right coideal admits a nonzero morphism are jointly
surjective. -/
theorem directSumBalancedMatrixCoefficientTensor_surjective
    (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Function.Surjective
      (Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := C) V) := by
  have h := directSumMatrixCoefficientTensor_surjective V hC hV
  rw [← Comodule.directSumBalancedMatrixCoefficientTensor_comp_lmap_mkQ, LinearMap.coe_comp] at h
  exact h.of_comp

/-- *The algebraic Peter–Weyl theorem over an arbitrary field.* A linearly reductive coalgebra
{lean}`C` over any field is the direct sum of the tensor products of $`V_i^*` and $`V_i` balanced
over the division algebras of comodule endomorphisms of the $`V_i`, for any family $`(V_i)` of
pairwise non-isomorphic simple comodules to one of which every simple right coideal admits a nonzero
morphism. The isomorphism sends $`\varphi \otimes v` in the summand of $`V_i` to the matrix
coefficient $`(\varphi \otimes id) \rho(v)`. No simple comodule is assumed to have only scalar
endomorphisms. -/
def balancedPeterWeylEquiv (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    (⨁ i, BalancedTensorProduct k (Comodule.Hom k C (V i) (V i)) (Module.Dual k (V i)) (V i))
      ≃ₗ[k] C :=
  LinearEquiv.ofBijective (Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := C) V)
    ⟨Comodule.directSumBalancedMatrixCoefficientTensor_injective V hV,
      directSumBalancedMatrixCoefficientTensor_surjective V hC hV'⟩

/-- The Peter–Weyl isomorphism over an arbitrary field is the assembled balanced coefficient
map. -/
@[simp]
theorem coe_balancedPeterWeylEquiv (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    ⇑(balancedPeterWeylEquiv V hC hV hV') =
      Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := C) V :=
  (rfl)

/-- The inverse Peter–Weyl isomorphism over an arbitrary field sends the matrix coefficient of
{lean}`φ` and {lean}`v` to $`\varphi \otimes v` in the summand of $`V_i`. -/
@[simp]
theorem balancedPeterWeylEquiv_symm_matrixCoefficient (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0)
    (i : ι) (φ : Module.Dual k (V i)) (v : V i) :
    (balancedPeterWeylEquiv V hC hV hV').symm (Comodule.matrixCoefficient (C := C) φ v) =
      DirectSum.lof k ι
        (fun i ↦ BalancedTensorProduct k (Comodule.Hom k C (V i) (V i)) (Module.Dual k (V i)) (V i))
        i (BalancedTensorProduct.tmul k (Comodule.Hom k C (V i) (V i)) φ v) := by
  rw [LinearEquiv.symm_apply_eq, coe_balancedPeterWeylEquiv,
    Comodule.directSumBalancedMatrixCoefficientTensor_lof,
    Comodule.balancedMatrixCoefficientTensor_tmul]

omit [DecidableEq ι] in
/-- Over any field, the dimension of a linearly reductive coalgebra is the sum of the dimensions
of the coefficient spaces of a finite family of representatives of its simple comodules. -/
theorem finrank_eq_sum_finrank_matrixCoefficientSubmodule [Fintype ι]
    (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Module.finrank k C =
      ∑ i, Module.finrank k (Comodule.matrixCoefficientSubmodule (R := k) (C := C) (M := V i)) := by
  classical
  have (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := C)
  rw [← (balancedPeterWeylEquiv V hC hV hV').finrank_eq, Module.finrank_directSum]
  exact Finset.sum_congr rfl fun i _ ↦ (Comodule.balancedMatrixCoefficientEquiv
    Comodule.isCompletelyReducible_of_isSimpleOrder).finrank_eq

omit [DecidableEq ι] in
/-- *Dimension formula over an arbitrary field.* The dimension of a linearly reductive
coalgebra over any field is the sum, over a finite family of representatives of its simple
comodules, of the squares of their dimensions divided by the dimensions of their division algebras
of comodule endomorphisms; each division is exact. -/
theorem finrank_eq_sum_sq_div_finrank_hom [Fintype ι] (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Module.finrank k C =
      ∑ i, Module.finrank k (V i) ^ 2 / Module.finrank k (Comodule.Hom k C (V i) (V i)) := by
  rw [finrank_eq_sum_finrank_matrixCoefficientSubmodule V hC hV hV']
  exact Finset.sum_congr rfl fun i _ ↦ Comodule.finrank_matrixCoefficientSubmodule

/-- Over any field, every linearly reductive coalgebra is isomorphic, by the assembled balanced
coefficient map, to the direct sum of the tensor products of $`V_i^*` and $`V_i` balanced over the
comodule endomorphisms of $`V_i`, for some family of simple comodules. -/
theorem exists_balancedPeterWeylEquiv (hC : IsLinearlyReductive.{u, v, u} k C) :
    ∃ (ι : Type v) (_ : DecidableEq ι) (V : ι → ComoduleCat.{u, v, v} k C)
      (_ : ∀ i, IsSimpleOrder (Subcomodule k C (V i)))
      (e : (⨁ i, BalancedTensorProduct k (Comodule.Hom k C (V i) (V i)) (Module.Dual k (V i))
        (V i)) ≃ₗ[k] C),
      ⇑e = Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := C) (fun i ↦ V i) := by
  classical
  obtain ⟨ι, V, hsimple, hV, hV'⟩ :=
    Comodule.exists_simple_family_pairwise_complete (k := k) (C := C)
  exact ⟨ι, inferInstance, V, hsimple, balancedPeterWeylEquiv _ hC hV hV',
    coe_balancedPeterWeylEquiv _ hC hV hV'⟩

/-! ### Two-sided equivariance -/

section Biregular

variable {H : Type v} [Ring H] [HopfAlgebra k H]
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Comodule k H (V i)] [∀ i, IsSimpleOrder (Subcomodule k H (V i))]

/-- *Two-sided equivariance of the Peter–Weyl isomorphism for simple comodules with scalar
endomorphisms.* For a linearly reductive Hopf algebra {lean}`H` over any field and simple comodules
$`V_i` with only scalar endomorphisms, the Peter–Weyl isomorphism
$`\bigoplus_i V_i^* \otimes V_i \simeq H` intertwines the direct sum of the external coactions of
the dual comodules $`V_i^*` and the $`V_i` with the two-sided regular coaction of $`H \otimes H` on
{lean}`H`. For $`H = O(G)`, it is an isomorphism of representations of $`G \times G`, where
$`(a, b)` acts on a function $`f` by $`((a, b) \cdot f)(g) = f(a^{-1} g b)`, the first factor of
$`G \times G` acts on the $`V_i^*` and the second on the $`V_i`. -/
theorem biregularCoact_peterWeylEquivOfForallExistsEqSmulId
    (hH : IsLinearlyReductive.{u, v, u} k H)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k H (V i) (V j), f = 0)
    (hend : ∀ i, ∀ f : Comodule.Hom k H (V i) (V i), ∃ c : k, f = c • Comodule.Hom.id k H (V i))
    (hV' : ∀ S : Subcomodule k H H, IsAtom S → ∃ i, ∃ f : Comodule.Hom k H S (V i), f ≠ 0)
    (x : ⨁ i, Module.Dual k (V i) ⊗[k] V i) :
    haveI (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
    letI : ∀ i, Comodule k (H ⊗[k] H) (Module.Dual k (V i) ⊗[k] V i) := fun i ↦
      letI := Comodule.dual k H (V i)
      Comodule.externalTensor
    Comodule.biregularCoact k H (peterWeylEquivOfForallExistsEqSmulId V hH hV hend hV' x) =
      (peterWeylEquivOfForallExistsEqSmulId V hH hV hend hV').toLinearMap.rTensor (H ⊗[k] H)
        (Comodule.directSumCoact (R := k) (C := H ⊗[k] H)
          (fun i ↦ Module.Dual k (V i) ⊗[k] V i) x) := by
  have (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
  have he : (peterWeylEquivOfForallExistsEqSmulId V hH hV hend hV').toLinearMap =
      Comodule.directSumMatrixCoefficientTensor (R := k) (C := H) V :=
    LinearMap.ext fun y ↦ by
      rw [LinearEquiv.coe_toLinearMap, coe_peterWeylEquivOfForallExistsEqSmulId]
  rw [he, coe_peterWeylEquivOfForallExistsEqSmulId]
  exact Comodule.biregularCoact_directSumMatrixCoefficientTensor V x

/-- *Two-sided equivariance of the Peter–Weyl isomorphism.* For a linearly reductive Hopf algebra
{lean}`H` over an algebraically closed field, the Peter–Weyl isomorphism
$`\bigoplus_i V_i^* \otimes V_i \simeq H` intertwines the direct sum of the external coactions of
the dual comodules $`V_i^*` and the $`V_i` with the two-sided regular coaction of $`H \otimes H` on
{lean}`H`. For $`H = O(G)`, it is an isomorphism of representations of $`G \times G`, where
$`(a, b)` acts on a function $`f` by $`((a, b) \cdot f)(g) = f(a^{-1} g b)`, the first factor of
$`G \times G` acts on the $`V_i^*` and the second on the $`V_i`. -/
theorem biregularCoact_peterWeylEquiv [IsAlgClosed k] (hH : IsLinearlyReductive.{u, v, u} k H)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k H (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k H H, IsAtom S → ∃ i, ∃ f : Comodule.Hom k H S (V i), f ≠ 0)
    (x : ⨁ i, Module.Dual k (V i) ⊗[k] V i) :
    haveI (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
    letI : ∀ i, Comodule k (H ⊗[k] H) (Module.Dual k (V i) ⊗[k] V i) := fun i ↦
      letI := Comodule.dual k H (V i)
      Comodule.externalTensor
    Comodule.biregularCoact k H (peterWeylEquiv V hH hV hV' x) =
      (peterWeylEquiv V hH hV hV').toLinearMap.rTensor (H ⊗[k] H)
        (Comodule.directSumCoact (R := k) (C := H ⊗[k] H)
          (fun i ↦ Module.Dual k (V i) ⊗[k] V i) x) :=
  biregularCoact_peterWeylEquivOfForallExistsEqSmulId V hH hV (fun _ f ↦ f.exists_eq_smul_id)
    hV' x

/-- *Two-sided equivariance of the Peter–Weyl isomorphism over an arbitrary field.* For a linearly
reductive Hopf algebra {lean}`H` over any field, the Peter–Weyl isomorphism
$`\bigoplus_i V_i^* \otimes_{E_i} V_i \simeq H`, on the tensor products balanced over the division
algebras $`E_i` of comodule endomorphisms of the $`V_i`, intertwines the direct sum of the coactions
of $`H \otimes H` on the $`V_i^* \otimes_{E_i} V_i` with the two-sided regular coaction of
$`H \otimes H` on {lean}`H`. For $`H = O(G)`, it is an isomorphism of representations of
$`G \times G`, where $`(a, b)` acts on a function $`f` by $`((a, b) \cdot f)(g) = f(a^{-1} g b)`,
the first factor of $`G \times G` acts on the $`V_i^*` and the second on the $`V_i`. No simple
comodule is assumed to have only scalar endomorphisms. -/
theorem biregularCoact_balancedPeterWeylEquiv (hH : IsLinearlyReductive.{u, v, u} k H)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k H (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k H H, IsAtom S → ∃ i, ∃ f : Comodule.Hom k H S (V i), f ≠ 0)
    (x : ⨁ i, BalancedTensorProduct k (Comodule.Hom k H (V i) (V i)) (Module.Dual k (V i))
      (V i)) :
    haveI (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
    letI : ∀ i, Comodule k (H ⊗[k] H)
        (BalancedTensorProduct k (Comodule.Hom k H (V i) (V i)) (Module.Dual k (V i)) (V i)) :=
      fun i ↦ Comodule.balancedDualTensor k H (V i)
    Comodule.biregularCoact k H (balancedPeterWeylEquiv V hH hV hV' x) =
      (balancedPeterWeylEquiv V hH hV hV').toLinearMap.rTensor (H ⊗[k] H)
        (Comodule.directSumCoact (R := k) (C := H ⊗[k] H)
          (fun i ↦ BalancedTensorProduct k (Comodule.Hom k H (V i) (V i)) (Module.Dual k (V i))
            (V i)) x) := by
  have (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
  have he : (balancedPeterWeylEquiv V hH hV hV').toLinearMap =
      Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := H) V :=
    LinearMap.ext fun y ↦ by rw [LinearEquiv.coe_toLinearMap, coe_balancedPeterWeylEquiv]
  rw [he, coe_balancedPeterWeylEquiv]
  exact Comodule.biregularCoact_directSumBalancedMatrixCoefficientTensor V x

end Biregular

end TauCeti.Coalgebra.IsLinearlyReductive
