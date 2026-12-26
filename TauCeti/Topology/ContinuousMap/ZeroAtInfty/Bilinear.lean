/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry
import scripts.DocRoles

set_option doc.verso true

/-!
# Outer products and two-variable functionals on $`C_0`

The currying isometry {name}`ZeroAtInftyContinuousMap.curryEquiv`, a linear isometric equivalence
$`C_0(I \times J, E) \simeq_{\ell i}[R] C_0(I, C_0(J, E))`, turns operations in one variable at a
time into two-variable operations on the product space without auxiliary topological tensor
products. The constructions below work for any topological spaces $`I` and $`J`:

* {forward}`ZeroAtInftyContinuousMap.prodMul`: the outer product
  $`(a, b) \mapsto ((i, j) \mapsto a(i) b(j))` of two scalar functions vanishing at infinity,
  satisfying $`\|\operatorname{prodMul}(a, b)\| \le \|a\| \|b\|`;
* {forward}`ZeroAtInftyContinuousMap.prodFunctional`: the continuous linear functional on
  $`C_0(I \times J, R)` (a continuous $`R`-linear map from $`C_0(I \times J, R)` to $`R`) built from
  $`u`, a continuous $`R`-linear map from $`C_0(I, R)` to $`R`, and a bounded $`v`, a continuous
  $`R`-linear map from $`C_0(J, R)` to $`R`, by applying $`v` to the rows and $`u` to the resulting
  column.

On outer products
$`\operatorname{prodFunctional}(u, v, \mathit{hv}, \operatorname{prodMul}(a, b)) = u(a) v(b)`. Over
a nontrivially normed field, the operator norm is multiplicative:
$`\|\operatorname{prodFunctional}(u, v, \mathit{hv})\| = \|u\| \|v\|`. The results about coordinate
vectors on discrete indices, including Fubini symmetry, are in
{module -checked}`TauCeti.Topology.ContinuousMap.ZeroAtInfty.Bilinear.Discrete`.

## References

* P. Schneider, _Nonarchimedean Functional Analysis_, Springer, 2002, §§10 and 17.
-/

public section

open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section OuterProduct

variable {I J R : Type*} [TopologicalSpace I] [TopologicalSpace J]

section SeminormedRing

variable [SeminormedRing R]

/-- *Outer product of scalar null families.* Given $`a \in C_0(I, R)` and $`b \in C_0(J, R)`, the
two-variable family {lean}`fun ((i, j) : I × J) => a i * b j` vanishes at infinity on $`I \times J`.
-/
noncomputable def prodMul (a : C₀(I, R)) (b : C₀(J, R)) : C₀(I × J, R) :=
  (curryEquiv R R).symm
    (compLeft (ContinuousLinearMap.toSpanSingleton R b)
      (ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le R b) a)

/-- {lean}`prodMul a b` evaluates at $`(i, j)` to $`a(i) \cdot b(j)`. -/
@[simp]
theorem prodMul_apply (a : C₀(I, R)) (b : C₀(J, R)) (p : I × J) :
    prodMul a b p = a p.1 * b p.2 := by
  simp [prodMul]

/-- The sup norm of an outer product is at most the product of the sup norms. -/
theorem norm_prodMul_le (a : C₀(I, R)) (b : C₀(J, R)) :
    ‖prodMul a b‖ ≤ ‖a‖ * ‖b‖ :=
  (norm_le (by positivity)).2 fun p ↦ by
    rw [prodMul_apply]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_coe_le_norm a p.1) (norm_coe_le_norm b p.2)
        (norm_nonneg _) (norm_nonneg _))

/-- An outer product with $`0` on the left is $`0`. -/
@[simp]
theorem prodMul_zero_left (b : C₀(J, R)) : prodMul (0 : C₀(I, R)) b = 0 := by
  ext; simp

/-- An outer product with $`0` on the right is $`0`. -/
@[simp]
theorem prodMul_zero_right (a : C₀(I, R)) : prodMul a (0 : C₀(J, R)) = 0 := by
  ext; simp

/-- {name}`prodMul` is additive in its first argument. -/
theorem prodMul_add_left (a₁ a₂ : C₀(I, R)) (b : C₀(J, R)) :
    prodMul (a₁ + a₂) b = prodMul a₁ b + prodMul a₂ b := by
  ext; simp [add_mul]

/-- {name}`prodMul` is additive in its second argument. -/
theorem prodMul_add_right (a : C₀(I, R)) (b₁ b₂ : C₀(J, R)) :
    prodMul a (b₁ + b₂) = prodMul a b₁ + prodMul a b₂ := by
  ext; simp [mul_add]

/-- {name}`prodMul` commutes with left scalar multiplication in its first argument. -/
theorem prodMul_smul_left (r : R) (a : C₀(I, R)) (b : C₀(J, R)) :
    prodMul (r • a) b = r • prodMul a b := by
  ext; simp [mul_assoc]

/-- Currying an outer product scales the second factor by the coordinates of the first. -/
@[simp]
theorem curryEquiv_prodMul (a : C₀(I, R)) (b : C₀(J, R)) (i : I) :
    curryEquiv R R (prodMul a b) i = a i • b := by
  ext j; simp

/-- Currying an outer product applies coordinatewise right scalar multiplication by {lean}`b` to
{lean}`a`. -/
theorem curryEquiv_prodMul_eq_compLeft (a : C₀(I, R)) (b : C₀(J, R)) :
    curryEquiv R R (prodMul a b) =
      compLeft (ContinuousLinearMap.toSpanSingleton R b)
        (ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le R b) a :=
  (curryEquiv R R).apply_symm_apply _

end SeminormedRing

section SeminormedCommRing

variable [SeminormedCommRing R]

/-- Over a commutative seminormed ring, {name}`prodMul` commutes with scalar multiplication in its
second argument. -/
theorem prodMul_smul_right (r : R) (a : C₀(I, R)) (b : C₀(J, R)) :
    prodMul a (r • b) = r • prodMul a b := by
  ext; simp [mul_left_comm]

/-- Swapping the two indices swaps the factors of an outer product. -/
@[simp]
theorem congrLeft_prodComm_prodMul (a : C₀(I, R)) (b : C₀(J, R)) :
    congrLeft R R (Homeomorph.prodComm I J) (prodMul a b) = prodMul b a := by
  ext ⟨j, i⟩; simp [mul_comm]

end SeminormedCommRing

end OuterProduct

section ProdFunctional

variable {I J R : Type*} [TopologicalSpace I] [TopologicalSpace J]

section SeminormedRing

variable [SeminormedRing R]

/-- *Product of two continuous linear functionals.* Given {lean}`u : C₀(I, R) →L[R] R` and a
uniformly bounded {lean}`v : C₀(J, R) →L[R] R`, {lean}`prodFunctional u v hv` applies {lean}`v` to
each row $`j \mapsto f (i, j)` via {name}`curryEquiv` and then applies {lean}`u` to the resulting
family on {lean}`I`. -/
noncomputable def prodFunctional (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) : C₀(I × J, R) →L[R] R :=
  u ∘L compLeft v hv ∘L (curryEquiv (X := I) (Y := J) R R).toLinearIsometry.toContinuousLinearMap

/-- {lean}`prodFunctional u v hv` evaluates {lean}`v` on the curried rows and {lean}`u` on the
result. -/
theorem prodFunctional_apply (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) (f : C₀(I × J, R)) :
    prodFunctional u v hv f = u (compLeft v hv (curryEquiv R R f)) := (rfl)

/-- A product functional does not depend on the witness of boundedness of its second factor. -/
theorem prodFunctional_congr_bound (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv₁ hv₂ : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    prodFunctional u v hv₁ = prodFunctional u v hv₂ := (rfl)

/-- A product functional with $`0` on the left is $`0`. -/
@[simp]
theorem prodFunctional_zero_left (v : C₀(J, R) →L[R] R) (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    prodFunctional (0 : C₀(I, R) →L[R] R) v hv = 0 := by
  ext; simp [prodFunctional_apply]

/-- A product functional with $`0` on the right is $`0`. -/
@[simp]
theorem prodFunctional_zero_right (u : C₀(I, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖(0 : C₀(J, R) →L[R] R) y‖ ≤ C * ‖y‖) :
    prodFunctional u (0 : C₀(J, R) →L[R] R) hv = 0 := by
  ext f
  simp [prodFunctional_apply]

/-- {name}`prodFunctional` is additive in its first factor. -/
theorem prodFunctional_add_left (u₁ u₂ : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    prodFunctional (u₁ + u₂) v hv = prodFunctional u₁ v hv + prodFunctional u₂ v hv := by
  ext; simp [prodFunctional_apply]

/-- {name}`prodFunctional` is additive in its second factor. -/
theorem prodFunctional_add_right (u : C₀(I, R) →L[R] R) (v₁ v₂ : C₀(J, R) →L[R] R)
    (hv₁ : ∃ C, ∀ y, ‖v₁ y‖ ≤ C * ‖y‖) (hv₂ : ∃ C, ∀ y, ‖v₂ y‖ ≤ C * ‖y‖)
    (hv : ∃ C, ∀ y, ‖(v₁ + v₂) y‖ ≤ C * ‖y‖) :
    prodFunctional u (v₁ + v₂) hv = prodFunctional u v₁ hv₁ + prodFunctional u v₂ hv₂ := by
  ext f
  simp [prodFunctional_apply, compLeft_add v₁ v₂ hv₁ hv₂ hv]

/-- If {lean}`u` is bounded by $`C_1 \ge 0` and {lean}`v` is bounded by {lean}`C₂`, then
{lean}`prodFunctional u v hv` is bounded by $`C_1 \cdot C_2`. -/
theorem norm_prodFunctional_apply_le (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) {C₁ C₂ : ℝ} (hC₁₀ : 0 ≤ C₁)
    (hC₁ : ∀ x, ‖u x‖ ≤ C₁ * ‖x‖) (hC₂ : ∀ y, ‖v y‖ ≤ C₂ * ‖y‖) (f : C₀(I × J, R)) :
    ‖prodFunctional u v hv f‖ ≤ (C₁ * C₂) * ‖f‖ := by
  rw [prodFunctional_apply, mul_assoc]
  refine (hC₁ _).trans (mul_le_mul_of_nonneg_left ?_ hC₁₀)
  exact (norm_compLeft_apply_le v hC₂ (curryEquiv R R f)).trans_eq
    (by rw [(curryEquiv R R).norm_map])

end SeminormedRing

section SeminormedCommRing

variable [SeminormedCommRing R]

/-- On an outer product, {lean}`prodFunctional u v hv` multiplies the values of {lean}`u` and
{lean}`v`. -/
@[simp]
theorem prodFunctional_prodMul (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) (a : C₀(I, R)) (b : C₀(J, R)) :
    prodFunctional u v hv (prodMul a b) = u a * v b := by
  have hrow : compLeft v hv (curryEquiv R R (prodMul a b)) = v b • a := by
    ext i
    simp [mul_comm]
  rw [prodFunctional_apply, hrow, map_smul, smul_eq_mul, mul_comm]

/-- {name}`prodFunctional` commutes with scalar multiplication in its first factor. -/
theorem prodFunctional_smul_left (r : R) (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    prodFunctional (r • u) v hv = r • prodFunctional u v hv := by
  ext; simp [prodFunctional_apply]

/-- {name}`prodFunctional` commutes with scalar multiplication in its second factor. -/
theorem prodFunctional_smul_right (r : R) (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) (hrv : ∃ C, ∀ y, ‖(r • v) y‖ ≤ C * ‖y‖) :
    prodFunctional u (r • v) hrv = r • prodFunctional u v hv := by
  ext f
  simp [prodFunctional_apply, compLeft_smul r v hv hrv]

end SeminormedCommRing

section NontriviallyNormedField

variable {K : Type*} [NontriviallyNormedField K]

/-- Over a nontrivially normed field, the operator norm of {lean}`prodFunctional u v` equals the
product of the operator norms $`\|u\| \cdot \|v\|`. -/
@[simp]
theorem opNorm_prodFunctional (u : C₀(I, K) →L[K] K) (v : C₀(J, K) →L[K] K)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    ‖prodFunctional u v hv‖ = ‖u‖ * ‖v‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (norm_prodFunctional_apply_le u v hv (norm_nonneg u) u.le_opNorm v.le_opNorm)
  · rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu0
    · rw [← hu0, zero_mul]
      exact norm_nonneg (prodFunctional u v hv)
    · have hvb (b : C₀(J, K)) : ‖u‖ * ‖v b‖ ≤ ‖prodFunctional u v hv‖ * ‖b‖ := by
        rcases eq_or_lt_of_le (norm_nonneg (v b)) with hvb0 | hvb0
        · rw [← hvb0, mul_zero]
          exact mul_nonneg (norm_nonneg (prodFunctional u v hv)) (norm_nonneg b)
        · rw [← le_div_iff₀ hvb0]
          refine ContinuousLinearMap.opNorm_le_bound u
            (div_nonneg (mul_nonneg (norm_nonneg (prodFunctional u v hv)) (norm_nonneg b))
              hvb0.le) fun a ↦ ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hvb0]
          calc
            ‖u a‖ * ‖v b‖ = ‖u a * v b‖ := (norm_mul (u a) (v b)).symm
            _ = ‖prodFunctional u v hv (prodMul a b)‖ := by rw [prodFunctional_prodMul]
            _ ≤ ‖prodFunctional u v hv‖ * ‖prodMul a b‖ :=
              (prodFunctional u v hv).le_opNorm (prodMul a b)
            _ ≤ ‖prodFunctional u v hv‖ * (‖a‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_left (norm_prodMul_le a b)
                (norm_nonneg (prodFunctional u v hv))
            _ = ‖prodFunctional u v hv‖ * ‖b‖ * ‖a‖ := by ring
      rw [← le_div_iff₀' hu0]
      refine ContinuousLinearMap.opNorm_le_bound v
        (div_nonneg (norm_nonneg (prodFunctional u v hv)) hu0.le) fun b ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀' hu0]
      exact hvb b

end NontriviallyNormedField

end ProdFunctional

end ZeroAtInftyContinuousMap
