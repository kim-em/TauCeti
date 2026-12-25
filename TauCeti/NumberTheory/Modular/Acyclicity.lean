/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.Modular.Relations
import scripts.DocRoles

set_option doc.verso true

/-!
# Acyclicity of permutation modules of free $`\operatorname{PSL}(2, \mathbb{Z})`-sets

In $`\Gamma = \operatorname{PSL}(2, \mathbb{Z})` the classes of
$`S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` and
$`U = T \cdot S = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}` satisfy $`S^2 = 1`, $`U^3 = 1` and
$`U \cdot S = T`; these relations are in {module}`TauCeti.NumberTheory.Modular.Relations`, where
$`U` is written $`(T : \operatorname{PSL}(2, \mathbb{Z})) \cdot S`. Let $`X` be a set on which
$`\Gamma` acts freely and $`k[X]` its permutation module over a ring $`k`. Then no nonzero
$`\xi \in k[X]` is killed by both $`1 + S` and $`1 + U + U^2`; Choie and Zagier call this
_acyclicity_. Popa and Zagier prove it for $`\mathbb{Q}[\mathcal{M}]`, where $`\mathcal{M}` is the
set of integral matrices of positive determinant modulo $`\pm1`; their descent applies to any free
$`X` and any ring $`k`. Freeness of the action is Mathlib's
$`\operatorname{IsCancelSMul}(\operatorname{PSL}(2, \mathbb{Z}), X)`. The same holds for a free
right action, that is, a free action of $`\operatorname{PSL}(2, \mathbb{Z})^{mop}`, with $`S` and
$`U` acting by right multiplication: this is the left version for the free left action
$`g \cdot x = x \cdot g^{-1}`.

The proof is a descent. If $`\xi` is killed by both operators then $`\xi = (T^{-1} + T'^{-1}) \xi`,
where $`T' = U^2 \cdot S` is the class of $`\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}`, so the
coefficients of $`\xi` satisfy $`c(x) = c(T x) + c(T' x)`. Every point of the support of $`\xi`
therefore has its $`T`- or its $`T'`-translate in the support. Iterating, a point of the finite
support returns to itself under the class of a product $`g` of copies of
$`\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}` and $`\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}`
in $`\operatorname{SL}(2, \mathbb{Z})`. Such a product has non-negative entries and is not $`\pm1`,
so its class is not $`1`, contradicting freeness.

## Main results

* {forward}`TauCeti.ModularGroup.disjoint_ker_one_add_S_ker_one_add_T_mul_S_add_sq`: for a free
  $`\operatorname{PSL}(2, \mathbb{Z})`-set $`X`, the kernels of $`1 + S` and $`1 + U + U^2` on
  $`k[X]` are disjoint.
* {forward}`TauCeti.ModularGroup.disjoint_ker_one_add_op_S_ker_one_add_op_T_mul_S_add_sq`: the same
  for a free right $`\operatorname{PSL}(2, \mathbb{Z})`-set.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler--Selberg trace formula_,
  J. Reine Angew. Math. 762 (2020), 105--122, arXiv:1711.00327, Section 3, Lemma 2.
* Y. J. Choie and D. Zagier, _Rational period functions for PSL(2, Z)_, Contemp. Math. 143
  (1993), 89--108.
-/

public section

open Matrix MonoidAlgebra
open scoped MatrixGroups

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-! ### The descent

{name}`TauCeti.ModularGroup.tPrime` is Popa--Zagier's
$`T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}`, whose class in
$`\operatorname{PSL}(2, \mathbb{Z})` is $`U^2 \cdot S`. The descent is
{name}`MulAction.eq_empty_of_forall_exists_smul_mem` with $`E = \{T, T'\}` and $`P` the set of
classes of the matrices in $`\operatorname{SL}(2, \mathbb{Z})` with non-negative entries.
-/

private lemma coe_mul_ne_one {t g : SL(2, ℤ)} (ht : t ∈ ({T, tPrime} : Set SL(2, ℤ)))
    (hg : ∀ i j, 0 ≤ g i j) : ((t * g : SL(2, ℤ)) : PSL(2, ℤ)) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff, SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  rintro (h | h) <;> obtain rfl := eq_inv_mul_iff_mul_eq.mpr h <;> rcases ht with rfl | rfl <;>
    revert hg <;> simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_tPrime] <;>
    decide +kernel

private lemma eq_zero_of_coeff_eq_add {k X : Type*} [Ring k] [MulAction PSL(2, ℤ) X]
    [IsCancelSMul PSL(2, ℤ) X] {ξ : k[X]} (h : ∀ x, ξ.coeff x = ξ.coeff ((T : PSL(2, ℤ)) • x) +
      ξ.coeff ((tPrime : PSL(2, ℤ)) • x)) : ξ = 0 := by
  have hE : ∀ t ∈ ({1, T, tPrime} : Set SL(2, ℤ)), ∀ i j, 0 ≤ t i j := by
    rintro _ (rfl | rfl | rfl) i j <;> fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T]
  rw [← coeff_eq_zero, ← Finsupp.support_eq_empty]
  refine MulAction.eq_empty_of_forall_exists_smul_mem (G := PSL(2, ℤ)) (E := (↑) '' {T, tPrime})
    (P := (↑) '' {g : SL(2, ℤ) | ∀ i j, 0 ≤ g i j}) ⟨1, hE 1 (.inl rfl), rfl⟩ ?_ fun x hx ↦ ?_
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨g, hg, rfl⟩
    rw [← QuotientGroup.mk_mul]
    refine ⟨⟨_, fun i j ↦ ?_, rfl⟩, coe_mul_ne_one ht hg⟩
    rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hE t (.inr ht) i l) (hg l j)
  · rw [Finsupp.mem_support_iff, h] at hx
    by_cases hTx : ξ.coeff ((T : PSL(2, ℤ)) • x) = 0
    · refine ⟨_, ⟨tPrime, .inr rfl, rfl⟩, Finsupp.mem_support_iff.mpr fun h' ↦ hx ?_⟩
      rw [hTx, h', add_zero]
    · exact ⟨_, ⟨T, .inl rfl, rfl⟩, Finsupp.mem_support_iff.mpr hTx⟩

/-- *Acyclicity* (Popa--Zagier, Lemma 2): if $`\operatorname{PSL}(2, \mathbb{Z})` acts freely on
{lean}`X`, then on the permutation module $`k[X]` the kernels of $`1 + S` and $`1 + U + U^2`, with
$`U = T \cdot S`, are disjoint: their intersection is $`0`.

Freeness is needed: for a nontrivial ring {lean}`k`, on $`k[\mathbb{P}^1(\mathbb{Q})]`, where
{name}`T` fixes $`\infty`, the nonzero element $`[0] - [\infty]` lies in both kernels, since
{name}`S` swaps $`0` and $`\infty` while $`U` permutes $`0`, $`\infty`, $`1` cyclically. -/
theorem disjoint_ker_one_add_S_ker_one_add_T_mul_S_add_sq {k X : Type*} [Ring k]
    [MulAction PSL(2, ℤ) X] [IsCancelSMul PSL(2, ℤ) X] :
    Disjoint (LinearMap.ker (1 + Representation.ofMulAction k PSL(2, ℤ) X (S : PSL(2, ℤ))))
      (LinearMap.ker
        (1 + Representation.ofMulAction k PSL(2, ℤ) X ((T : PSL(2, ℤ)) * S) +
          Representation.ofMulAction k PSL(2, ℤ) X ((T : PSL(2, ℤ)) * S) ^ 2)) := by
  refine Submodule.disjoint_def.mpr fun ξ h₁ h₂ ↦ eq_zero_of_coeff_eq_add fun x ↦ ?_
  -- the coefficients of `(1 + S) ξ = 0` at `x` and of `(1 + U + U²) ξ = 0` at `S x`
  have e₁ := congrArg (fun η ↦ η.coeff x) (LinearMap.mem_ker.mp h₁)
  have e₂ := congrArg (fun η ↦ η.coeff ((S : PSL(2, ℤ)) • x)) (LinearMap.mem_ker.mp h₂)
  simp only [LinearMap.add_apply, one_apply_eq_self, coeff_add, FunLike.coe_add, Pi.add_apply,
    Representation.coeff_ofMulAction, coeff_zero, FunLike.coe_zero, Pi.zero_apply, ← map_pow,
    coe_S_inv, coe_T_mul_coe_S_inv, coe_T_mul_coe_S_sq_inv] at e₁ e₂
  rw [smul_smul, smul_smul, Matrix.ProjectiveSpecialLinearGroup.mul_coe_S_mul_coe_S,
    coe_T_mul_coe_S_sq_mul_coe_S] at e₂
  rw [eq_neg_of_add_eq_zero_left e₁, add_comm (ξ.coeff _)]
  exact neg_eq_of_add_eq_zero_right ((add_assoc _ _ _).symm.trans e₂)

/-- *Acyclicity for the right action* (Popa--Zagier, Lemma 2): if
$`\operatorname{PSL}(2, \mathbb{Z})` acts freely on {lean}`X` from the right, that is,
$`\operatorname{PSL}(2, \mathbb{Z})^{mop}` acts freely on {lean}`X`, then on the permutation module
$`k[X]` the kernels of $`1 + S` and $`1 + U + U^2`, with {name}`S` and $`U = T \cdot S` acting by
right multiplication, are disjoint: their intersection is $`0`. -/
theorem disjoint_ker_one_add_op_S_ker_one_add_op_T_mul_S_add_sq {k X : Type*} [Ring k]
    [MulAction PSL(2, ℤ)ᵐᵒᵖ X] [IsCancelSMul PSL(2, ℤ)ᵐᵒᵖ X] :
    Disjoint (LinearMap.ker (1 + Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ X (.op S)))
      (LinearMap.ker (1 + Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ X (.op ((T : PSL(2, ℤ)) * S)) +
        Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ X (.op ((T : PSL(2, ℤ)) * S)) ^ 2)) := by
  -- the free left action `g • x = x · g⁻¹`, in which `S`, `U` and `U²` act as right
  -- multiplication by `S⁻¹ = S`, `U⁻¹ = U²` and `(U²)⁻¹ = U`; apply the left version to it
  let _ : MulAction PSL(2, ℤ) X := .compHom X (MulEquiv.inv' PSL(2, ℤ)).toMonoidHom
  have : IsCancelSMul PSL(2, ℤ) X := isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ _ h ↦
    inv_eq_one.mp ((MulOpposite.op_eq_one_iff _).mp (IsCancelSMul.eq_one_of_smul h))
  have hρ (g : PSL(2, ℤ)) : Representation.ofMulAction k PSL(2, ℤ) X g =
      Representation.ofMulAction k PSL(2, ℤ)ᵐᵒᵖ X (.op g⁻¹) := rfl
  have h := disjoint_ker_one_add_S_ker_one_add_T_mul_S_add_sq (k := k) (X := X)
  rw [← map_pow] at h
  simp only [hρ, coe_S_inv, coe_T_mul_coe_S_inv, coe_T_mul_coe_S_sq_inv] at h
  rwa [add_right_comm, MulOpposite.op_pow, map_pow] at h

end TauCeti.ModularGroup
