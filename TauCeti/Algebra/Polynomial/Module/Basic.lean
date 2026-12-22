/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficients and evaluation of polynomial modules

This file records facts on the polynomial module $`\operatorname{PolynomialModule}(R, M)` of an
$`R`-module $`M`.

* The coefficients of $`s \cdot x` are those of $`x` multiplied by $`s`, for every commutative
  semiring $`S` acting on $`M` ({forward}`PolynomialModule.coeff_smul`).
* The action of $`R[X]` has a top coefficient formula: if the coefficients of $`f : R[X]` above $`l`
  kill $`x \in \operatorname{PolynomialModule}(R, M)` and the coefficients of $`x` above $`d`
  vanish, the coefficient of $`f \cdot x` in degree $`l + d` is
  $`\operatorname{coeff}(f, l) \cdot \operatorname{coeff}(x, d)`
  ({forward}`PolynomialModule.coeff_smul_add_of_forall_lt`). This is the polynomial-module form of
  Mathlib's {name}`Polynomial.coeff_mul_add_eq_of_natDegree_le`, with the weaker hypothesis on $`f`
  that its coefficients above $`l` kill $`x` rather than vanish.
* For a commutative ring $`R`, the polynomial module $`\operatorname{PolynomialModule}(R, R)` is
  identified with the polynomial ring $`R[X]` by {name}`PolynomialModule.equivPolynomial`, and the
  identification is compatible with evaluation at a point $`t : R`
  ({forward}`PolynomialModule.eval_equivPolynomial`), the {name}`Polynomial.eval` form of Mathlib's
  {name}`PolynomialModule.aeval_equivPolynomial`.
* For a commutative ring $`R`, an $`R`-linear map $`\varphi : M \to M'` induces the $`R[X]`-linear
  map
  $`\operatorname{mapLinear}(\varphi) : \operatorname{PolynomialModule}(R, M) \to \operatorname{PolynomialModule}(R, M')`,
  Mathlib's {name}`PolynomialModule.map` bundled with its compatibility with the action of $`R[X]`.
  It sends the identity to the identity and composites to composites
  ({forward}`PolynomialModule.mapLinear_id`, {forward}`PolynomialModule.mapLinear_comp`).
* For a family of submodules $`P` of $`M`, every coefficient of a monomial $`m t^n` with
  $`m \in P n` lies in the corresponding member of the family
  ({forward}`PolynomialModule.coeff_single_mem`).
-/

public section

open scoped Polynomial

namespace PolynomialModule

variable {R : Type*} [CommRing R]

section Coeff

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The coefficients of $`s \cdot x` are those of {lean}`x` multiplied by {lean}`s`. -/
@[simp]
theorem coeff_smul {S : Type*} [CommSemiring S] [Module S M] (s : S) (x : PolynomialModule R M) :
    (s • x).coeff = s • x.coeff :=
  rfl

/-- If the coefficients of {lean}`f` above {lean}`l` kill {lean}`x` and the coefficients of
{lean}`x` above {lean}`d` vanish, the coefficient of $`f \cdot x` in degree $`l + d` is
{lean}`f.coeff l • x.coeff d`. -/
theorem coeff_smul_add_of_forall_lt {f : R[X]} {x : PolynomialModule R M} {l d : ℕ}
    (hf : ∀ i, l < i → f.coeff i • x = 0) (hx : ∀ j, d < j → x.coeff j = 0) :
    (f • x).coeff (l + d) = f.coeff l • x.coeff d := by
  -- This follows the top-coefficient step in the proof of Mathlib's
  -- `Polynomial.eq_zero_of_mul_eq_zero_of_smul`.
  rw [smul_apply, Finset.sum_eq_single (l, d) _ (by simp)]
  rintro ⟨i, j⟩ hij hne
  rw [Finset.mem_antidiagonal] at hij
  obtain hi | rfl | hi := lt_trichotomy i l
  · rw [hx j (by lia), smul_zero]
  · exact absurd (by simp only [Prod.mk.injEq, true_and]; lia) hne
  · simpa using congr($(hf i hi).coeff j)

/-- For a family of submodules {lean}`P`, every coefficient of the monomial $`m t^n` with
{lean}`m ∈ P n` lies in the corresponding member of the family. -/
theorem coeff_single_mem {P : ℕ → Submodule R M} {n : ℕ} {m : M} (hm : m ∈ P n) (i : ℕ) :
    (single R n m).coeff i ∈ P i := by
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hm
  · exact zero_mem _

end Coeff

/-- *Evaluation commutes with {name}`equivPolynomial`.* Evaluating the polynomial named by an
element {lean}`q` of {lean}`PolynomialModule R R` at {lean}`t` is evaluating {lean}`q` itself at
{lean}`t`. -/
@[simp]
theorem eval_equivPolynomial (q : PolynomialModule R R) (t : R) :
    (equivPolynomial q).eval t = eval t q := by
  rw [← Polynomial.coe_aeval_eq_eval, aeval_equivPolynomial, Algebra.linearMap_self,
    eval_map', LinearMap.id_apply]

section Map

variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- {name}`PolynomialModule.map` along an {lean}`R`-linear map $`\varphi : M \to M'`, as an
$`R[X]`-linear map $`M[X] \to M'[X]`. It applies {lean}`φ` to every coefficient, which commutes with
the action of $`R[X]` ({name}`PolynomialModule.map_smul`). -/
noncomputable def mapLinear (φ : M →ₗ[R] M') :
    PolynomialModule R M →ₗ[R[X]] PolynomialModule R M' where
  toFun := map R φ
  map_add' := map_add (map R φ)
  map_smul' p x := by simpa using map_smul R φ p x

@[simp]
theorem mapLinear_apply (φ : M →ₗ[R] M') (x : PolynomialModule R M) :
    mapLinear φ x = map R φ x := by
  simp [mapLinear]

/-- Mapping along the identity is the identity. -/
@[simp]
theorem mapLinear_id : mapLinear (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m => simp

/-- Mapping along a composite is the composite of the maps. -/
theorem mapLinear_comp (ψ : M' →ₗ[R] M'') (φ : M →ₗ[R] M') :
    mapLinear (ψ.comp φ) = (mapLinear ψ).comp (mapLinear φ) := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m => simp

end Map

end PolynomialModule
