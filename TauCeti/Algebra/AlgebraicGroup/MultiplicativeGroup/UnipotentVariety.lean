/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Variety
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Character

set_option doc.verso true

/-!
# The reduced unipotent variety of the multiplicative group

The unipotent variety of $`\mathbb{G}_m` is the identity scheme: its ideal is $`(T - 1)` and its
points over every coefficient algebra consist only of the identity. This is stronger
than a field-valued assertion.

The universal matrices of the faithful representations $`t \mapsto t` and
$`t \mapsto \operatorname{diag}(t, t^{-1})` have characteristic-polynomial ideals $`(T - 1)` and
$`((T - 1)^2)`, respectively. Their radicals agree, but their points over the dual
numbers do not: $`t = 1 + \varepsilon` satisfies the latter equations and not the former.
Thus taking the radical before evaluating on a nonreduced algebra is essential.

We use the intrinsic ideal
{name (full := TauCeti.HopfAlgebra.unipotentVarietyIdeal)}`HopfAlgebra.unipotentVarietyIdeal`, not a
new reduction after extension of the coefficient algebra.

## References

* A. Bertoloni Meli, N. Imai and A. Youcis, *The Jacobson–Morozov morphism for
  Langlands parameters in the relative setting*, §2.1, Proposition 2.3.
-/

public section

noncomputable section

open LaurentPolynomial WithConv

namespace TauCeti.MultiplicativeGroup

universe u v

variable {k : Type u} [Field k]

/-- The reduced unipotent variety of the multiplicative group is the identity scheme. -/
theorem unipotentVarietyIdeal_eq_span :
    HopfAlgebra.unipotentVarietyIdeal k k[T;T⁻¹] = Ideal.span {(T 1 - 1 : k[T;T⁻¹])} := by
  apply le_antisymm
  · simpa only [ker_counitAlgHom] using
      (HopfAlgebra.unipotentVarietyIdeal_le_ker_counitAlgHom (k := k) (H := k[T;T⁻¹]))
  · rw [Ideal.span_singleton_le_iff_mem, HopfAlgebra.mem_unipotentVarietyIdeal_iff]
    intro g hg
    have h := hg.apply_groupLike_eq_one (groupLikeT k)
    simpa [sub_eq_zero] using h

/-- Laurent evaluation annihilates the fixed reduced unipotent variety ideal of $`\mathbb{G}_m`
exactly at the identity unit, over any value algebra. -/
@[simp]
theorem unipotentVarietyIdeal_le_ker_laurentEval_iff {A : Type v} [Ring A] [Algebra k A]
    (u : Aˣ) :
    HopfAlgebra.unipotentVarietyIdeal k k[T;T⁻¹] ≤
      RingHom.ker (laurentEval (R := k) u : k[T;T⁻¹] →+* A) ↔ u = 1 := by
  rw [unipotentVarietyIdeal_eq_span, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
    RingHom.coe_coe]
  simp only [map_sub, map_one, laurentEval_T, zpow_one, sub_eq_zero]
  constructor
  · exact fun h ↦ Units.ext h
  · rintro rfl
    rfl

/-- Over any commutative value algebra, the fixed reduced unipotent variety of $`\mathbb{G}_m`
contains only the identity point. -/
@[simp]
theorem unipotentVarietyIdeal_le_ker_iff {A : Type v} [CommRing A] [Algebra k A]
    (g : WithConv (k[T;T⁻¹] →ₐ[k] A)) :
    HopfAlgebra.unipotentVarietyIdeal k k[T;T⁻¹] ≤
      RingHom.ker (g.ofConv : k[T;T⁻¹] →+* A) ↔ g = 1 := by
  have h := unipotentVarietyIdeal_le_ker_laurentEval_iff (k := k) (laurentEvalEquiv.symm g.ofConv)
  rw [laurentEval_laurentEvalEquiv_symm] at h
  simpa only [← pointsMulEquiv_apply, MulEquiv.map_eq_one_iff] using h

section Equations

variable {R : Type*} [CommRing R]

/-- The characteristic-polynomial equations of the one-dimensional faithful character
of $`\mathbb{G}_m` generate $`(T - 1)`. -/
theorem contentIdeal_charpoly_standard :
    ((Matrix.diagonal (fun _ : Fin 1 ↦ (T 1 : R[T;T⁻¹]))).charpoly -
      (Polynomial.X - 1) ^ 1).contentIdeal = Ideal.span {(T 1 - 1 : R[T;T⁻¹])} := by
  have hpoly : (Matrix.diagonal (fun _ : Fin 1 ↦ (T 1 : R[T;T⁻¹]))).charpoly -
      (Polynomial.X - 1) ^ 1 = Polynomial.C (-(T 1 - 1)) := by
    simp [Matrix.charpoly_diagonal]
  rw [hpoly, Polynomial.contentIdeal_C, Ideal.span_singleton_neg]

/-- The characteristic-polynomial equations of $`t \mapsto \operatorname{diag}(t, t^{-1})` generate
$`((T - 1)^2)`, with their nonreduced scheme structure retained. -/
theorem contentIdeal_charpoly_paired :
    ((Matrix.diagonal ![(T 1 : R[T;T⁻¹]), T (-1)]).charpoly -
      (Polynomial.X - 1) ^ 2).contentIdeal = Ideal.span {((T 1 - 1 : R[T;T⁻¹]) ^ 2)} := by
  have hunit : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  have hpoly : (Matrix.diagonal ![(T 1 : R[T;T⁻¹]), T (-1)]).charpoly -
      (Polynomial.X - 1) ^ 2 =
      Polynomial.monomial 1 (-(T (-1) * (T 1 - 1) ^ 2)) := by
    simp only [Matrix.charpoly_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Polynomial.C_mul_X_eq_monomial,
      map_neg, map_mul, map_pow, map_sub, map_one]
    have hc : Polynomial.C (T 1 : R[T;T⁻¹]) * Polynomial.C (T (-1)) = 1 := by
      rw [← map_mul, hunit, map_one]
    linear_combination
      (Polynomial.X * Polynomial.C (T 1 : R[T;T⁻¹]) - 2 * Polynomial.X + 1) * hc
  rw [hpoly, Polynomial.contentIdeal_monomial, Ideal.span_singleton_neg]
  exact Ideal.span_singleton_mul_left_unit (isUnit_T (-1)) _

/-- Both faithful-character equation ideals have the same radical. -/
theorem radical_contentIdeal_charpoly_paired :
    (((Matrix.diagonal ![(T 1 : R[T;T⁻¹]), T (-1)]).charpoly -
      (Polynomial.X - 1) ^ 2).contentIdeal).radical =
      (Ideal.span {(T 1 - 1 : R[T;T⁻¹])}).radical := by
  rw [contentIdeal_charpoly_paired, ← Ideal.span_singleton_pow, Ideal.radical_pow _ (by decide)]

end Equations

/-- The radical of the paired-character equations is precisely the intrinsic unipotent
variety ideal, not just an ideal with the same field-valued points. -/
theorem radical_contentIdeal_charpoly_paired_eq_unipotentVarietyIdeal :
    (((Matrix.diagonal ![(T 1 : k[T;T⁻¹]), T (-1)]).charpoly -
      (Polynomial.X - 1) ^ 2).contentIdeal).radical =
      HopfAlgebra.unipotentVarietyIdeal k k[T;T⁻¹] := by
  rw [radical_contentIdeal_charpoly_paired, ← unipotentVarietyIdeal_eq_span,
    HopfAlgebra.radical_unipotentVarietyIdeal]

section Comodules

variable (R : Type*) [CommSemiring R]

/-- The rank-one comodule of the standard character of the multiplicative group. -/
@[instance_reducible]
noncomputable def standardComodule : Comodule R R[T;T⁻¹] (Fin 1 → R) :=
  Comodule.ofGroupLike (Pi.basisFun R (Fin 1)) (fun _ ↦ (T 1 : R[T;T⁻¹]))
    (fun _ ↦ by simpa using (groupLikeT R).isGroupLikeElem_val)

/-- The rank-two comodule of the characters {name}`T` and $`T^{-1}` of the multiplicative group. -/
@[instance_reducible]
noncomputable def pairedComodule : Comodule R R[T;T⁻¹] (Fin 2 → R) :=
  Comodule.ofGroupLike (Pi.basisFun R (Fin 2)) ![(T 1 : R[T;T⁻¹]), T (-1)]
    (fun i ↦ ⟨by fin_cases i <;> simp, by fin_cases i <;> simp [LaurentPolynomial.comul_T]⟩)

/-- In the standard basis, the standard comodule has coefficient matrix $`\operatorname{diag}(T)`.
-/
@[simp]
theorem coefficientMatrix_standardComodule :
    letI := standardComodule R
    Comodule.coefficientMatrix (C := R[T;T⁻¹]) (Pi.basisFun R (Fin 1)) =
      Matrix.diagonal (fun _ ↦ T 1) := by
  exact Comodule.coefficientMatrix_ofGroupLike _ _ _

/-- In the standard basis, the paired comodule has coefficient matrix
$`\operatorname{diag}(T, T^{-1})`. -/
@[simp]
theorem coefficientMatrix_pairedComodule :
    letI := pairedComodule R
    Comodule.coefficientMatrix (C := R[T;T⁻¹]) (Pi.basisFun R (Fin 2)) =
      Matrix.diagonal ![T 1, T (-1)] := by
  exact Comodule.coefficientMatrix_ofGroupLike _ _ _

variable {R : Type*} [CommRing R]

/-- For the native rank-one comodule with character {name}`T`, the unipotence ideal is $`(T - 1)`.
-/
theorem unipotenceIdeal_standard :
    letI := standardComodule R
    Comodule.unipotenceIdeal R R[T;T⁻¹] (Fin 1 → R) = Ideal.span {(T 1 - 1 : R[T;T⁻¹])} := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R R[T;T⁻¹]
    exact Subsingleton.elim _ _
  let := standardComodule R
  rw [Comodule.unipotenceIdeal_eq_contentIdeal_coefficientMatrix_charpoly (Pi.basisFun R (Fin 1)),
    coefficientMatrix_standardComodule, Module.finrank_fin_fun]
  exact contentIdeal_charpoly_standard

/-- For the native comodule with characters {name}`T` and $`T^{-1}`, the unipotence ideal is
$`((T - 1)^2)`. In particular the unreduced ideal really depends on the representation. -/
theorem unipotenceIdeal_paired :
    letI := pairedComodule R
    Comodule.unipotenceIdeal R R[T;T⁻¹] (Fin 2 → R) =
      Ideal.span {((T 1 - 1 : R[T;T⁻¹]) ^ 2)} := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R R[T;T⁻¹]
    exact Subsingleton.elim _ _
  let := pairedComodule R
  rw [Comodule.unipotenceIdeal_eq_contentIdeal_coefficientMatrix_charpoly (Pi.basisFun R (Fin 2)),
    coefficientMatrix_pairedComodule, Module.finrank_fin_fun]
  exact contentIdeal_charpoly_paired

end Comodules

/-- Every infinitesimal unit satisfies the unsaturated equations of the paired representation. -/
theorem contentIdeal_charpoly_paired_le_ker_laurentEval_dualNumberUnit
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (c : A) :
    ((Matrix.diagonal ![(T 1 : R[T;T⁻¹]), T (-1)]).charpoly -
      (Polynomial.X - 1) ^ 2).contentIdeal ≤
      RingHom.ker (laurentEval (R := R) (dualNumberUnit c) : R[T;T⁻¹] →+* DualNumber A) := by
  rw [contentIdeal_charpoly_paired, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
    RingHom.coe_coe]
  rw [map_pow, map_sub, map_one, laurentEval_T, zpow_one, coe_dualNumberUnit,
    add_sub_cancel_left, pow_two, TrivSqZeroExt.inr_mul_inr]

/-- A nonzero infinitesimal parameter gives a point outside the fixed reduced unipotent variety. -/
theorem not_unipotentVarietyIdeal_le_ker_laurentEval_dualNumberUnit_of_ne_zero
    {A : Type v} [Ring A] [Algebra k A] {c : A} (hc : c ≠ 0) :
    ¬ HopfAlgebra.unipotentVarietyIdeal k k[T;T⁻¹] ≤
      RingHom.ker (laurentEval (R := k) (dualNumberUnit c) : k[T;T⁻¹] →+* DualNumber A) := by
  rw [unipotentVarietyIdeal_le_ker_laurentEval_iff]
  intro h
  exact hc (by simpa using congrArg (fun u : (DualNumber A)ˣ ↦ (u : DualNumber A).snd) h)

end TauCeti.MultiplicativeGroup
