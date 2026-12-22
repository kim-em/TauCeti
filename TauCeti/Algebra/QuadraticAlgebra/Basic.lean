/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about quadratic algebras

For the quadratic algebra $`R[\sqrt{r}]` over any commutative semiring, powers of the generator
alternate between scalars at even exponents and scalar multiples of the generator at odd exponents.
These formulas include exponent zero and do not require finite-field hypotheses. The real coordinate
projection also transfers {lean}`NeZero (2)` from the base semiring to the quadratic algebra, and a
quadratic algebra over a finite type is a {name}`Fintype` through its coordinates. An element with
zero imaginary part is the image of its real part
({forward}`QuadraticAlgebra.algebraMap_re_of_im_eq_zero`). For
$`\operatorname{QuadraticAlgebra}(R, -1, b)`, the generator is the unit
{forward (full := QuadraticAlgebra.omegaUnit)}`omegaUnit` of $`b`. The square formulas for $`b = 0`
and $`b = 1` specialize
{name (full := QuadraticAlgebra.omega_pow_two_eq_add)}`omega_pow_two_eq_add`, and
{forward (full := QuadraticAlgebra.omega_one_pow_three)}`omega_one_pow_three` computes the cube of
the generator at $`b = 1`.

Over any commutative semiring $`R`, every $`R`-algebra map $`\sigma` from
$`\operatorname{QuadraticAlgebra}(R, a, b)` to $`A` is determined in coordinates by its value on the
generator:
$`\sigma(z) = \operatorname{algebraMap}_{R,A}(\operatorname{re}(z)) + \operatorname{im}(z) \cdot \sigma(\omega)`
({forward}`QuadraticAlgebra.algHom_apply`). The universal lift evaluates on the generator by
{forward}`TauCeti.QuadraticAlgebra.lift_omega`. The base change map agrees with the structure map
for {name}`QuadraticAlgebra.algebra` by {forward}`QuadraticAlgebra.baseChange_apply_eq_algebraMap`.

Over any semiring $`R` and arbitrary parameters $`a, b \in R`, {forward}`QuadraticAlgebra.famCoords`
bundles the $`R`-linear coordinate equivalence
$`(\kappa \to \operatorname{QuadraticAlgebra}(R, a, b)) \simeq_{R} (\kappa \times \operatorname{Fin}(2) \to R)`.
-/

public section

namespace QuadraticAlgebra

/-- Nonvanishing of $`2` in the base semiring implies nonvanishing in the quadratic algebra. -/
instance {R : Type*} [AddCommMonoidWithOne R] [NeZero (2 : R)] (a b : R) :
    NeZero (2 : QuadraticAlgebra R a b) :=
  ⟨fun h => NeZero.ne (2 : R) (by simpa using congrArg re h)⟩

/-- A quadratic algebra over a finite type is finite, enumerated through its two coordinates.
This is computable, so equalities in a quadratic algebra over a finite base can be decided by
evaluation. -/
instance instFintype {R : Type*} [Fintype R] (a b : R) : Fintype (QuadraticAlgebra R a b) :=
  Fintype.ofEquiv _ (equivProd a b).symm

/-- For odd {lean}`n`, the {lean}`n`-th power of the generator of $`R[\sqrt{r}]` is
$`r^{n / 2} \cdot \omega`. -/
theorem omega_pow_of_odd {R : Type*} [CommSemiring R] {r : R} {n : ℕ} (hn : Odd n) :
    (ω : QuadraticAlgebra R r 0) ^ n = r ^ (n / 2) • ω := by
  conv_lhs => rw [← Nat.two_mul_div_two_add_one_of_odd hn]
  rw [pow_succ, pow_mul, sq, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero,
    ← map_pow, ← Algebra.smul_def]

/-- For even {lean}`n`, the {lean}`n`-th power of the generator of $`R[\sqrt{r}]` is the scalar
$`r^{n / 2}`. -/
theorem omega_pow_of_even {R : Type*} [CommSemiring R] {r : R} {n : ℕ} (hn : Even n) :
    (ω : QuadraticAlgebra R r 0) ^ n = algebraMap R _ (r ^ (n / 2)) := by
  conv_lhs => rw [← Nat.two_mul_div_two_of_even hn]
  rw [pow_mul, sq, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero, ← map_pow]

/-- An element of {lean}`QuadraticAlgebra R a b` with zero imaginary part is the image of its real
part. -/
theorem algebraMap_re_of_im_eq_zero {R : Type*} [CommSemiring R] {a b : R}
    {z : QuadraticAlgebra R a b} (h : z.im = 0) :
    algebraMap R (QuadraticAlgebra R a b) z.re = z :=
  QuadraticAlgebra.ext (by simp) (by simp [h])

/-- The generator $`\omega` as a unit of {lean}`QuadraticAlgebra R (-1) b`, with inverse
$`\langle b, -1\rangle`. -/
def omegaUnit {R : Type*} [CommRing R] (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  have h : (ω : QuadraticAlgebra R (-1) b) * ⟨b, -1⟩ = 1 := by
    rw [omega_mul_mk]
    ext <;> simp
  ⟨ω, ⟨b, -1⟩, h, mul_eq_one_symm h⟩

/-- The underlying element of {lean}`omegaUnit b` is $`\omega`. -/
@[simp] theorem val_omegaUnit {R : Type*} [CommRing R] (b : R) :
    ↑(omegaUnit b) = (ω : QuadraticAlgebra R (-1) b) := by
  rw [omegaUnit]

/-- The inverse of {lean}`omegaUnit b` has coordinates $`\langle b, -1\rangle`. -/
@[simp] theorem val_inv_omegaUnit {R : Type*} [CommRing R] (b : R) :
    ↑((omegaUnit b)⁻¹) = (⟨b, -1⟩ : QuadraticAlgebra R (-1) b) := by
  rw [omegaUnit, Units.inv_mk]

/-- In the Gaussian coordinate model, the generator satisfies $`\omega^2 = -1`. -/
@[simp] theorem omega_sq_eq_neg_one_neg_one_zero {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 0) ^ 2 = -1 := by
  rw [omega_pow_two_eq_add]
  simp

/-- In the Eisenstein coordinate model, the generator satisfies $`\omega^2 = \omega - 1`. -/
@[simp] theorem omega_sq_eq_omega_sub_one_neg_one_one {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 1) ^ 2 = ω - 1 := by
  rw [omega_pow_two_eq_add]
  simp [sub_eq_add_neg, add_comm]

/-- In the Eisenstein coordinate model, the generator cubes to $`-1`. -/
theorem omega_one_pow_three {R : Type*} [CommRing R] :
    (ω : QuadraticAlgebra R (-1) 1) ^ 3 = -1 := by
  linear_combination ((ω : QuadraticAlgebra R (-1) 1) + 1) *
    (omega_sq_eq_omega_sub_one_neg_one_one (R := R))

/-- Coordinate evaluation of any {lean}`R`-algebra map {lean}`σ : QuadraticAlgebra R a b →ₐ[R] A`:
{lean}`σ z = algebraMap R A z.re + z.im • σ ω`. -/
theorem algHom_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {a b : R}
    (σ : QuadraticAlgebra R a b →ₐ[R] A) (z : QuadraticAlgebra R a b) :
    σ z = algebraMap R A z.re + z.im • σ ω := by
  conv_lhs => rw [← z.mk_eta, mk_eq_add_smul_omega]
  rw [map_add, map_smul, AlgHom.commutes]

attribute [local instance] QuadraticAlgebra.algebra in
/-- For the algebra structure induced by base change along $`R \to S`, applying {name}`baseChange`
agrees definitionally with applying the structure map of the quadratic algebras. -/
theorem baseChange_apply_eq_algebraMap {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] {a b : R} (x : QuadraticAlgebra R a b) :
    baseChange S a b x =
      algebraMap (QuadraticAlgebra R a b)
        (QuadraticAlgebra S (algebraMap R S a) (algebraMap R S b)) x :=
  rfl

/-- Bundled {lean}`R`-linear coordinate equivalence
{lean}`(κ → QuadraticAlgebra R a b) ≃ₗ[R] (κ × Fin 2 → R)`, sending $`v` to
$`(k, 0) \mapsto \operatorname{re}(v(k))` and $`(k, 1) \mapsto \operatorname{im}(v(k))`, with
inverse {lean}`fun (f : κ × Fin 2 → R) ↦ fun k ↦ (⟨f (k, 0), f (k, 1)⟩ : QuadraticAlgebra R a b)`.
-/
def famCoords {R : Type*} [Semiring R] (a b : R) (κ : Type*) :
    (κ → QuadraticAlgebra R a b) ≃ₗ[R] (κ × Fin 2 → R) :=
  (LinearEquiv.piCongrRight fun _ : κ ↦ QuadraticAlgebra.linearEquivTuple a b).trans
    (LinearEquiv.curry R R κ (Fin 2)).symm

/-- First-coordinate extraction of {name}`QuadraticAlgebra.famCoords`. -/
@[simp]
theorem famCoords_zero {R : Type*} [Semiring R] {a b : R} {κ : Type*}
    (v : κ → QuadraticAlgebra R a b) (k : κ) :
    famCoords a b κ v (k, 0) = (v k).re := by
  simp [famCoords, linearEquivTuple_apply]

/-- Second-coordinate extraction of {name}`QuadraticAlgebra.famCoords`. -/
@[simp]
theorem famCoords_one {R : Type*} [Semiring R] {a b : R} {κ : Type*}
    (v : κ → QuadraticAlgebra R a b) (k : κ) :
    famCoords a b κ v (k, 1) = (v k).im := by
  simp [famCoords, linearEquivTuple_apply]

/-- Reconstruction of a {lean}`QuadraticAlgebra R a b`-tuple from its coordinates under
{lean}`(QuadraticAlgebra.famCoords a b κ).symm`. -/
@[simp]
theorem famCoords_symm_apply {R : Type*} [Semiring R] (a b : R) {κ : Type*}
    (f : κ × Fin 2 → R) (k : κ) :
    (famCoords a b κ).symm f k = ⟨f (k, 0), f (k, 1)⟩ := by
  simp [famCoords, linearEquivTuple_symm_apply]

end QuadraticAlgebra

namespace TauCeti.QuadraticAlgebra

open _root_.QuadraticAlgebra

/-- The universal map from a quadratic algebra sends $`\omega` to the chosen root. -/
@[simp high] -- Prefer the generator formula to the general coordinate formula.
theorem lift_omega {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {a b : R}
    (u : {x : A // x * x = a • 1 + b • x}) :
    lift u (ω : _root_.QuadraticAlgebra R a b) = (u : A) := by
  rw [lift_apply_apply]
  simp

end TauCeti.QuadraticAlgebra
