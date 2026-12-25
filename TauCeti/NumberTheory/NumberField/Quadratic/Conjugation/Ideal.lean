/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic conjugation of explicit ideals

Let $`K` be a quadratic number field with an algebraic integer generator $`\theta` of minimal
polynomial $`X^2 - d`, and let $`\sigma` = {name}`NumberField.ringOfIntegersQuadraticConj` be the
quadratic conjugation of $`\mathcal{O} K`. This file records how $`\sigma` acts on the explicit
generators and ideals of $`\mathcal{O} K`:

* {forward}`NumberField.ringOfIntegersQuadraticConj_halfGen`: for
  $`d \equiv 1 (\operatorname{mod}(4))`, $`\sigma` sends the half-integer generator
  $`\eta = (1 + \theta)/2` to $`1 - \eta`;
* {forward}`QuadraticAlgebra.map_ringOfIntegersQuadraticConj_span_natCast_halfGen_sub`: in the model
  $`\mathbb{Q}(\sqrt{d})` with $`d \equiv 1 (\operatorname{mod}(4))`, $`\sigma` maps
  $`(p, \eta - r)` to $`(p, \eta - (1 - r))`, the conjugate prime ideal in the decomposition of
  $`p`;
* {forward}`NumberField.natCast_absNorm_span_singleton_eq_mul_ringOfIntegersQuadraticConj`: for
  $`d < 0`, the absolute norm of the principal ideal $`(x)` is $`x \cdot \sigma(x)`.
-/

public section

open Polynomial NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- Quadratic conjugation sends the half-integer generator $`\eta = (1 + \theta)/2` to $`1 - \eta`.
-/
@[simp] theorem ringOfIntegersQuadraticConj_halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd4 : d % 4 = 1) :
    ringOfIntegersQuadraticConj hmin hgen (halfGen hmin hd4) = 1 - halfGen hmin hd4 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap (1 - _), map_sub, map_one,
    ← RingOfIntegers.coe_eq_algebraMap]
  simp only [coe_ringOfIntegersQuadraticConj, coe_halfGen, map_div₀, map_add, map_one, map_ofNat,
    quadraticConj_gen]
  ring

/-- *The norm of a principal ideal in an imaginary quadratic field.* For a negative radicand
{lean}`d`, the absolute norm of $`(x)` is $`x \cdot \sigma(x)`, where $`\sigma` is the quadratic
conjugation. -/
theorem natCast_absNorm_span_singleton_eq_mul_ringOfIntegersQuadraticConj
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : d < 0)
    (x : 𝓞 K) :
    ((Ideal.span {x}).absNorm : 𝓞 K) = x * ringOfIntegersQuadraticConj hmin hgen x := by
  have h0 : 0 ≤ Algebra.norm ℤ x := by
    have : 0 ≤ Algebra.norm ℚ (x : K) := by
      rcases eq_or_ne (x : K) 0 with hx | hx
      · rw [hx, Algebra.norm_zero]
      · exact (norm_pos_of_radicand_neg hmin hgen hd hx).le
    exact_mod_cast (Algebra.coe_norm_int x) ▸ this
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap (x * _),
    ← algebraMap_norm_eq_mul_ringOfIntegersQuadraticConj, ← Algebra.coe_norm_int,
    Ideal.absNorm_span_singleton]
  simp [abs_of_nonneg h0]

end NumberField

namespace QuadraticAlgebra

variable {d r : ℤ} {p : ℕ} [Fact (¬ IsSquare d)]

/-- For $`d \equiv 1 (\operatorname{mod}(4))`, quadratic conjugation maps the ideal $`(p, \eta - r)`
of $`\mathcal{O} \mathbb{Q}(\sqrt{d})` to $`(p, \eta - (1 - r))`, where $`\eta = (1 + \sqrt{d})/2`.
-/
theorem map_ringOfIntegersQuadraticConj_span_natCast_halfGen_sub (hd4 : d % 4 = 1) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - r}).map
      (ringOfIntegersQuadraticConj (minpoly_integralSqrt_omega (d := d)) adjoin_integralSqrt_omega :
        𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) →+* 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)),
        halfGen minpoly_integralSqrt_omega hd4 - (1 - r : ℤ)} := by
  rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_intCast, RingHom.coe_coe,
    ringOfIntegersQuadraticConj_halfGen, ← Ideal.span_pair_neg]
  congr 3
  push_cast
  ring

end QuadraticAlgebra
