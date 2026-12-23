/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Conjugation
public import TauCeti.Analysis.Normed.Operator.IntrinsicStar
public import TauCeti.Analysis.Pseudodifferential.Elliptic
public import TauCeti.Analysis.Pseudodifferential.LinearChange
public import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.InnerProductSpace.Adjoint.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation of quantizations

Let $`a` be a scalar coefficient on $`\mathbb{R}^n`, with values in {lean}`ℂ →L[ℂ] ℂ`. Conjugating
the output and the input of its left quantization $`\operatorname{Op}(a)` gives again a left
quantization:

$`\operatorname{conj}(\operatorname{Op}(a)(u)) = \operatorname{Op}(\tilde{a})(\operatorname{conj}(u))`,
$`\tilde{a}(x, \xi) = \operatorname{conj}(a(x, -\xi))`

({forward}`TauCeti.quantizeSchwartzValue_conjCLM`). The frequency changes sign because conjugation
reverses the phase $`\exp(i x\cdot\xi)`, while the position is unchanged. In the coefficient space
the conjugate of a scalar operator is its adjoint, so $`\tilde{a}(x, \xi)` is written
$`a(x, -\xi)^\dagger`. For a classical symbol $`a`, the symbol {forward_lean}`ã` is the pointwise
adjoint of the change of frequency $`\xi \mapsto -\xi`, again classical of the same order, with
principal symbol $`\operatorname{conj}(\sigma(a)(x, -\xi))`
({forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_conjCLM`,
{forward}`TauCeti.ClassicalSymbol.coefficient_principal_pointwiseAdjoint_compProdMap_neg`).

This is the compatibility of the Fourier convention with conjugation through which real operators
are recovered from complex ones: an operator preserving real-valued functions commutes with
conjugation, so its symbol satisfies $`a(x, -\xi) = \operatorname{conj}(a(x, \xi))`.

## Vector-valued coefficients

More generally, let $`V` and $`W` carry a conjugation, a continuous conjugate-linear involution
{name}`star`, such as complex conjugation on $`\mathbb{C}` or componentwise conjugation on
$`\mathbb{C}^r`. For a coefficient $`a` with values in the continuous $`\mathbb{C}`-linear maps
$`V \to W`, the conjugate of $`T = a(x, \xi)` is its intrinsic star
$`\operatorname{star} \circ T \circ \operatorname{star}`
({name}`ContinuousLinearMap.intrinsicStarL`), which for scalar coefficients is the complex conjugate
number, and

$`\operatorname{star}(\operatorname{Op}(a)(\operatorname{star}(u))) = \operatorname{Op}(b)(u)`,
$`b(x, \xi) = \operatorname{conj}(a(x, -\xi))`

({forward}`TauCeti.quantizeSchwartzValue_conjPostcompCLM_starL`). This is the pseudodifferential
form of {name}`SchwartzMap.fourierMultiplierCLM_conjPostcompCLM`, the case of coefficients
independent of $`x`. For instance the conjugate of $`D = -i\partial`, of symbol $`\xi`, is $`-D`, of
symbol $`\operatorname{conj}(-\xi) = -\xi`, while the real operator $`\partial = iD`, of symbol
$`i\xi`, is its own conjugate.

For a classical symbol $`a` of order $`m`, $`b` is the classical symbol
$`\operatorname{intrinsicStar}(a)` of the same order
({forward}`TauCeti.ClassicalSymbol.intrinsicStar`), whose homogeneous terms, and in particular whose
principal symbol, are those of $`a` conjugated and reflected in the same way
({forward}`TauCeti.ClassicalSymbol.principal_intrinsicStar`). It is elliptic exactly when $`a` is
({forward}`TauCeti.ClassicalSymbol.isElliptic_intrinsicStar_iff`).

## Main results

* {forward}`TauCeti.quantizeSchwartzValue_conjCLM`:
  $`\operatorname{Op}(\tilde{a})(\operatorname{conj}(u)) = \operatorname{conj}(\operatorname{Op}(a)(u))`
  for every coefficient $`a`, on Schwartz functions.
* {forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_conjCLM`: the same identity for a
  classical symbol, with {forward_lean}`ã` the classical symbol
  $`(a \circ (\operatorname{id} \times -\operatorname{id}))^\dagger`.
* {forward}`TauCeti.ClassicalSymbol.coefficient_principal_pointwiseAdjoint_compProdMap_neg`: the
  principal symbol of {forward_lean}`ã` is $`\operatorname{conj}(\sigma(a)(x, -\xi))`.
* {forward}`TauCeti.quantizeSchwartzValue_conjPostcompCLM_starL`:
  $`\operatorname{Op}(a)(\operatorname{star}(u)) = \operatorname{star}(\operatorname{Op}(b)(u))`
  with $`b(x, \xi) = \operatorname{conj}(a(x, -\xi))`, for every coefficient $`a` with values in
  the continuous $`\mathbb{C}`-linear maps $`V \to W`.
* {forward}`TauCeti.ClassicalSymbol.intrinsicStar`: the conjugated and reflected vector-valued
  classical symbol, with its coefficient
  ({forward}`TauCeti.ClassicalSymbol.coefficient_intrinsicStar`), homogeneous terms, principal
  symbol and quantization ({forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_intrinsicStar`).
  It is a conjugate-linear involution
  ({forward}`TauCeti.ClassicalSymbol.intrinsicStar_intrinsicStar`,
  {forward}`TauCeti.ClassicalSymbol.intrinsicStar_smul`).
* {forward}`TauCeti.ClassicalSymbol.isElliptic_intrinsicStar_iff`: conjugation preserves
  ellipticity.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (1.1)–(1.4).
-/

public section

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
open MeasureTheory Real FourierTransform WithConv

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *Conjugation of a quantization.* For a scalar coefficient {lean}`a`, conjugating the input and
the output of $`\operatorname{Op}(a)` gives the quantization of
$`\tilde{a}(x, \xi) = a(x, -\xi)^\dagger = \operatorname{conj}(a(x, -\xi))`:

$`\operatorname{Op}(\tilde{a})(\operatorname{conj}(u))(x) = \operatorname{conj}(\operatorname{Op}(a)(u)(x))`.
-/
theorem quantizeSchwartzValue_conjCLM (a : E × E → ℂ →L[ℂ] ℂ) (u : 𝓢(E, ℂ)) (x : E) :
    quantizeSchwartzValue (fun p ↦ ContinuousLinearMap.adjoint (a (p.1, -p.2)))
        (SchwartzMap.conjCLM u) x =
      conj (quantizeSchwartzValue a u x) := by
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← integral_conj,
    ← integral_neg_eq_self]
  congr 1 with ζ
  -- Conjugation reverses the phase.
  have hphase : ((𝐞 ⟪-ζ, x⟫ : Circle) : ℂ) = conj (𝐞 ⟪ζ, x⟫ : ℂ) := by
    simp [Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]
  -- The sign change of the frequency in `ã` undoes the substitution `ζ ↦ -ζ`.
  have hfreq : -((2 * π) • -ζ) = (2 * π) • ζ := by simp
  -- `𝓕 (conj u) (-ζ) = conj (𝓕⁻ u (-ζ)) = conj (𝓕 u ζ)`.
  have hfourier : 𝓕 (SchwartzMap.conjCLM u) (-ζ) = conj (𝓕 u ζ) := by
    rw [SchwartzMap.fourier_conjCLM_apply, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq_fourier_neg, neg_neg, SchwartzMap.fourier_coe]
  rw [Circle.smul_def, Circle.smul_def, hphase, hfreq, hfourier]
  simp [ContinuousLinearMap.adjoint_apply_eq_star_apply_star]

namespace ClassicalSymbol

variable {n : ℕ} {m : ℝ}

/-- The coefficient of $`(a \circ (\operatorname{id} \times -\operatorname{id}))^\dagger` at
$`(x, \xi)` is the adjoint of $`a(x, -\xi)`. -/
theorem coefficient_pointwiseAdjoint_compProdMap_neg (a : ClassicalSymbol n ℂ ℂ m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (compProdMap (.id ℝ _) (.neg ℝ) a).pointwiseAdjoint.toSymbol.coefficient p =
      ContinuousLinearMap.adjoint (a.toSymbol.coefficient (p.1, -p.2)) := by
  simp [ContinuousLinearMap.adjointRealCLM_apply, toSymbol_compProdMap,
    Symbol.coefficient_compProdMap]

/-- *Conjugation of the quantization of a classical symbol.* For a classical symbol {lean}`a` of
order {lean}`m`,
$`\operatorname{conj}(\operatorname{Op}(a)(u)) = \operatorname{Op}(\tilde{a})(\operatorname{conj}(u))`
for the classical symbol
$`\tilde{a} = (a \circ (\operatorname{id} \times -\operatorname{id}))^\dagger` of order {lean}`m`,
whose coefficient is $`\tilde{a}(x, \xi) = \operatorname{conj}(a(x, -\xi))`. -/
theorem quantizeSchwartzValue_conjCLM (a : ClassicalSymbol n ℂ ℂ m)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (compProdMap (.id ℝ _) (.neg ℝ) a).pointwiseAdjoint.toSymbol.coefficient
        (SchwartzMap.conjCLM u) x =
      conj (quantizeSchwartzValue a.toSymbol.coefficient u x) := by
  rw [← TauCeti.quantizeSchwartzValue_conjCLM]
  exact quantizeSchwartzValue_congr_left
    (fun ξ ↦ coefficient_pointwiseAdjoint_compProdMap_neg a (x, ξ)) _

/-- The principal symbol of
$`\tilde{a} = (a \circ (\operatorname{id} \times -\operatorname{id}))^\dagger` is
$`\operatorname{conj}(\sigma(a)(x, -\xi))`. -/
theorem coefficient_principal_pointwiseAdjoint_compProdMap_neg (a : ClassicalSymbol n ℂ ℂ m)
    (x ξ : CoordinateSpace n) :
    (compProdMap (.id ℝ _) (.neg ℝ) a).pointwiseAdjoint.principal.coefficient (x, ξ) 1 =
      conj (a.principal.coefficient (x, -ξ) 1) := by
  simp [ContinuousLinearMap.adjoint_apply_eq_star_apply_star, principal_compProdMap,
    HomogeneousSymbol.coefficient_compProdMap]

end ClassicalSymbol

/-! ### Vector-valued coefficients -/

section Quantization

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [StarAddMonoid V]
  [StarModule ℂ V] [ContinuousStar V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [StarAddMonoid W] [StarModule ℂ W] [ContinuousStar W]

/-- *Conjugation of a vector-valued quantization.* For every coefficient {lean}`a`, the quantization
of {lean}`a` applied to the conjugate {lean}`star ∘ u` of a Schwartz function is the conjugate of
the quantization of the conjugated and reflected coefficient
$`b(x, \xi) = \operatorname{conj}(a(x, -\xi))` applied to {lean}`u`:

$`\operatorname{Op}(a)(\operatorname{star}(u))(x) = \operatorname{star}(\operatorname{Op}(b)(u)(x))`.
-/
theorem quantizeSchwartzValue_conjPostcompCLM_starL (a : E × E → V →L[ℂ] W) (u : 𝓢(E, V))
    (x : E) :
    quantizeSchwartzValue a
        (SchwartzMap.conjPostcompCLM (starL ℂ : V ≃L⋆[ℂ] V).toContinuousLinearMap u) x =
      star (quantizeSchwartzValue (fun p ↦ (star (toConv (a (p.1, -p.2)))).ofConv) u x) := by
  -- The star of a Bochner integral is the integral of the star.
  have hstar (g : E → W) : star (∫ ζ, g ζ) = ∫ ζ, star (g ζ) :=
    ((starL' ℝ : W ≃L[ℝ] W).integral_comp_comm g).symm
  -- `𝓕 (star u) ζ = star (𝓕 u (-ζ))`; then substitute `ζ ↦ -ζ`.
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, hstar, ← integral_neg_eq_self]
  congr 1 with ζ
  rw [SchwartzMap.fourier_conjPostcompCLM_apply, SchwartzMap.fourierInv_coe,
    fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]
  simp [Circle.smul_def, smul_neg, inner_neg_left]

end Quantization

/-! ### The conjugate of a classical symbol -/

namespace ClassicalSymbol

variable {n : ℕ} {m : ℝ}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V] [StarModule ℂ V]
  [ContinuousStar V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [StarAddMonoid W] [StarModule ℂ W] [ContinuousStar W]

open ContinuousLinearMap (intrinsicStarL)

/-- The *conjugate* $`(x, \xi) \mapsto \operatorname{conj}(a(x, -\xi))` of a classical symbol
{lean}`a`, where the conjugate of a value $`T` is its intrinsic star
$`\operatorname{star} \circ T \circ \operatorname{star}`: a classical symbol of the same order,
whose homogeneous terms are those of {lean}`a` conjugated and reflected in the same way. Its
quantization is the complex conjugate
$`u \mapsto \operatorname{star}(\operatorname{Op}(a)(\operatorname{star}(u)))` of the quantization
of {lean}`a` ({forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_intrinsicStar`). -/
def intrinsicStar (a : ClassicalSymbol n V W m) : ClassicalSymbol n V W m :=
  (compProdMap (.id ℝ (CoordinateSpace n)) (.neg ℝ) a).map intrinsicStarL

variable (a b : ClassicalSymbol n V W m)

@[simp]
theorem coefficient_intrinsicStar (p : CoordinateSpace n × CoordinateSpace n) :
    a.intrinsicStar.toSymbol.coefficient p =
      (star (toConv (a.toSymbol.coefficient (p.1, -p.2)))).ofConv := by
  simp [intrinsicStar]

@[simp]
theorem term_intrinsicStar (j : ℕ) :
    a.intrinsicStar.term j =
      ((a.term j).compProdMap (.id ℝ (CoordinateSpace n)) (.neg ℝ)).map intrinsicStarL := by
  simp [intrinsicStar]

/-- The principal symbol of the conjugate of {lean}`a` is the principal symbol of {lean}`a`,
conjugated and reflected. -/
@[simp]
theorem principal_intrinsicStar :
    a.intrinsicStar.principal =
      (a.principal.compProdMap (.id ℝ (CoordinateSpace n)) (.neg ℝ)).map intrinsicStarL := by
  simp [intrinsicStar]

/-- The value of the principal symbol of the conjugate of {lean}`a` at $`(x, \xi)` is the conjugate
of the value of the principal symbol of {lean}`a` at $`(x, -\xi)`. -/
theorem coefficient_principal_intrinsicStar (p : CoordinateSpace n × CoordinateSpace n) :
    a.intrinsicStar.principal.coefficient p =
      (star (toConv (a.principal.coefficient (p.1, -p.2)))).ofConv := by
  simp

@[simp]
theorem intrinsicStar_intrinsicStar : a.intrinsicStar.intrinsicStar = a :=
  ext <| Symbol.ext <| funext fun p ↦ by ext; simp

@[simp]
theorem intrinsicStar_zero : (0 : ClassicalSymbol n V W m).intrinsicStar = 0 :=
  ext <| Symbol.ext <| funext fun p ↦ by ext; simp

@[simp]
theorem intrinsicStar_add : (a + b).intrinsicStar = a.intrinsicStar + b.intrinsicStar :=
  ext <| Symbol.ext <| funext fun p ↦ by ext; simp

@[simp]
theorem intrinsicStar_neg : (-a).intrinsicStar = -a.intrinsicStar :=
  ext <| Symbol.ext <| funext fun p ↦ by ext; simp

@[simp]
theorem intrinsicStar_sub : (a - b).intrinsicStar = a.intrinsicStar - b.intrinsicStar :=
  ext <| Symbol.ext <| funext fun p ↦ by ext; simp

/-- Conjugation of symbols is conjugate linear. -/
@[simp]
theorem intrinsicStar_smul (c : ℂ) : (c • a).intrinsicStar = star c • a.intrinsicStar :=
  ext <| Symbol.ext <| funext fun p ↦ by ext; simp

/-- *The quantization of the conjugate symbol.* The quantization of the conjugate of {lean}`a` is
the complex conjugate of the quantization of {lean}`a`:
$`\operatorname{Op}(\operatorname{intrinsicStar}(a))(u) = \operatorname{star}(\operatorname{Op}(a)(\operatorname{star}(u)))`.
-/
theorem quantizeSchwartzValue_intrinsicStar (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue a.intrinsicStar.toSymbol.coefficient u x =
      star (quantizeSchwartzValue a.toSymbol.coefficient
        (SchwartzMap.conjPostcompCLM (starL ℂ : V ≃L⋆[ℂ] V).toContinuousLinearMap u) x) := by
  have := FiniteDimensional.completeSpace ℂ V
  rw [quantizeSchwartzValue_conjPostcompCLM_starL, star_star]
  exact quantizeSchwartzValue_congr_left (fun ξ ↦ by simp) u

/-- *Conjugation preserves ellipticity.* The conjugate of a classical symbol is elliptic exactly
when the symbol is. -/
@[simp]
theorem isElliptic_intrinsicStar_iff [CompleteSpace W] :
    a.intrinsicStar.IsElliptic ↔ a.IsElliptic := by
  have := FiniteDimensional.completeSpace ℂ V
  rw [isElliptic_def, isElliptic_def, HomogeneousSymbol.isElliptic_iff_bijective,
    HomogeneousSymbol.isElliptic_iff_bijective, principal_intrinsicStar]
  -- The conjugate principal symbol at `ξ` is the conjugate of the principal symbol at `-ξ`.
  refine ⟨fun h x ξ hξ ↦ ?_, fun h x ξ hξ ↦ ?_⟩ <;>
    simpa using h x (-ξ) (neg_ne_zero.2 hξ)

end ClassicalSymbol

end TauCeti
