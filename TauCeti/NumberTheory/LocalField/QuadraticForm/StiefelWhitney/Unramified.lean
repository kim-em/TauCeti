/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.QuadraticForm.StiefelWhitney.QuadraticExtension
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Cup.Unramified

import TauCeti.FieldTheory.QuadraticForm.StiefelWhitney.Evens.Kummer.Value
import TauCeti.FieldTheory.Separable.PrimeDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace form of the unramified quadratic extension of a dyadic field

Let $`K` be a nonarchimedean local field in which $`2` is invertible, and let $`\Delta \in K^x` be
the unramified quadratic class: $`b \in K^x` is a norm from $`K(\sqrt{\Delta})` exactly when
$`v_K(b)` is even ({name}`TauCeti.exists_unramified_class`). Then $`L = K(\sqrt{\Delta})` is the
unramified quadratic extension of $`K`, and the Hilbert symbol against $`\Delta` is
$`(\Delta, b)_K = (-1)^{v_K(b)}` ({name}`TauCeti.hilbertSymbol_unramified`). At $`b = 2` this is
{name}`TauCeti.hilbertSymbol_two_unramified`:

```
(2, Δ)_K = (-1)^{v_K(2)}.
```

Over a local field the second Stiefel–Whitney class of the trace form
$`\operatorname{Tr}_*\langle 1\rangle` of a quadratic extension $`K(\sqrt{d})` is $`(2) \cup (d)`,
and the Evens norm of the Kummer class of $`\sqrt{d}` is the same class
({name}`TauCeti.sw2Class_formClass_traceTransfer_sq_of_sq`,
{name}`TauCeti.galoisEvens2_kummerClass_sqrt`). Fix $`c, e \in K^x` with $`(c, e)_K = -1`, so that
$`\kappa = (c) \cup (e)` is nonzero. Every Kummer cup is a multiple of $`\kappa`
({name}`TauCeti.cup_kummerClass_eq_hilbertSymbol_smul`), and for $`L = K(\sqrt{\Delta})` both
classes are

```
w₂(Tr_*⟨1⟩) = N^{Ev}((√Δ)) = v_K(2) • κ.
```

So they vanish when the residue characteristic is odd, where $`v_K(2) = 0`. For a finite extension
$`K` of $`\mathbb{Q}_2`, where $`v_K(2)` is the absolute ramification index $`e` of $`K`, they are
nonzero exactly when $`e` is odd. Over $`\mathbb{Q}_2` itself, where $`e = 1` and $`\Delta` is the
class of $`5`, this recovers the nonzero class
$`w_2(\operatorname{Tr}_*\langle 1\rangle) = (2) \cup (5)` of $`\mathbb{Q}_2(\sqrt{5})`.

## Main results

* {forward}`TauCeti.sw2Class_formClass_traceTransfer_sq_unramified`:
  $`w_2(\operatorname{Tr}_*\langle 1\rangle) = v_K(2) \cdot \kappa` for $`L = K(\sqrt{\Delta})` and
  $`\kappa = (c) \cup (e)` with $`(c, e)_K = -1`.
* {forward}`TauCeti.galoisEvens_kummerClass_sqrt_unramified`:
  $`N^{Ev}((\sqrt{\Delta})) = v_K(2) \cdot \kappa`.
* {forward}`TauCeti.sw2Class_formClass_traceTransfer_sq_unramified_ne_zero_iff`: over a finite
  extension of $`\mathbb{Q}_2`, $`w_2(\operatorname{Tr}_*\langle 1\rangle) \ne 0` exactly when the
  absolute ramification index is odd.
* {forward}`TauCeti.galoisEvens_kummerClass_sqrt_unramified_ne_zero_iff`: the same criterion for
  $`N^{Ev}((\sqrt{\Delta}))`.

## References

* B. Kahn, *Classes de Stiefel-Whitney de formes quadratiques et de représentations galoisiennes
  réelles*, Invent. Math. *78* (1984), 223–256, Lemme II.2.1.
* J.-P. Serre, _L'invariant de Witt de la forme Tr(x²)_, Comment. Math. Helv. *59* (1984),
  651–676.
* O. T. O'Meara, _Introduction to Quadratic Forms_, §63A.
-/

public section

universe u

namespace TauCeti

open _root_.ContinuousCohomology

variable {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Invertible (2 : K)]

omit [Invertible (2 : K)] in
/-- A square root of the unramified class does not lie in {lean}`K`, since {lean}`Δ` is not a
square. -/
private theorem not_mem_range_of_sq_eq_unramified [Field L] [Algebra K L] {x : L} {Δ : Kˣ}
    (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd)
    (hx2 : x ^ 2 = algebraMap K L (Δ : K)) : x ∉ Set.range (algebraMap K L) := by
  rintro ⟨c, rfl⟩
  have hc : c ^ 2 = (Δ : K) := (algebraMap K L).injective (by rw [map_pow, hx2])
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact Δ.ne_zero (by rw [← hc]; ring)
  exact not_isSquare_of_unramified_class hΔ
    ⟨Units.mk0 c hc0, Units.ext (by rw [Units.val_mul, Units.val_mk0, ← hc]; ring)⟩

variable [Field L] [Algebra K L] [FiniteDimensional K L]

/-- *The trace form of the unramified quadratic extension*: if {lean}`L` is generated over a local
field {lean}`K` by a square root of the unramified class {lean}`Δ`, then
$`w_2(\operatorname{Tr}_*\langle 1\rangle) = v_K(2) \cdot ((c) \cup (e))` for all $`c, e` with
$`(c, e)_K = -1`, where $`v_K(2)` is the dyadic level {name}`TauCeti.dyadicLevel`. -/
theorem sw2Class_formClass_traceTransfer_sq_unramified (hfin : Module.finrank K L = 2) {x : L}
    {Δ : Kˣ} (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd)
    (hx2 : x ^ 2 = algebraMap K L (Δ : K))
    (h1 : ((QuadraticMap.sq (R := L) (A := L)).traceTransfer K).Nondegenerate)
    {c e : Kˣ} (hce : hilbertSymbol c e = -1) :
    sw2Class (formClass _ h1) =
      (dyadicLevel K (isUnit_of_invertible (2 : K)).ne_zero : ZMod 2) •
        (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass c) (kummerClass e) := by
  rw [sw2Class_formClass_traceTransfer_sq_of_sq hfin
      (not_mem_range_of_sq_eq_unramified hΔ hx2) hx2 h1,
    cup_kummerClass_eq_hilbertSymbol_smul hce _ Δ, hilbertSymbol_two_unramified hΔ,
    additiveIntUnitsAddEquiv_ofMul_neg_one_pow]

/-- *The Evens norm of the square root of the unramified class*: if {lean}`L` is generated over a
local field {lean}`K` by a square root {lean}`x` of the unramified class {lean}`Δ`, then the Evens
norm of the Kummer class of {lean}`x`, taken along any {lean}`K`-embedding {lean}`σ` of {lean}`L`
into a separable closure of {lean}`K`, is $`N^{Ev}((x)) = v_K(2) \cdot ((c) \cup (e))` for all
$`c, e` with $`(c, e)_K = -1`. -/
theorem galoisEvens_kummerClass_sqrt_unramified [Invertible (2 : L)]
    (σ : L →ₐ[K] SeparableClosure K) (hfin : Module.finrank K L = 2) {x : L} {Δ : Kˣ}
    (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd)
    (hx2 : x ^ 2 = algebraMap K L (Δ : K)) (b : Lˣ) (hb : (b : L) = x)
    {c e : Kˣ} (hce : hilbertSymbol c e = -1) :
    galoisEvens K L σ hfin (kummerClass b) =
      (dyadicLevel K (isUnit_of_invertible (2 : K)).ne_zero : ZMod 2) •
        (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass c) (kummerClass e) := by
  have : Algebra.IsSeparable K L := Algebra.isSeparable_of_finrank_eq_two two_ne_zero hfin
  rw [galoisEvens2_kummerClass_sqrt σ hfin Δ (not_mem_range_of_sq_eq_unramified hΔ hx2) hx2 b hb,
    cup_kummerClass_eq_hilbertSymbol_smul hce _ Δ, hilbertSymbol_two_unramified hΔ,
    additiveIntUnitsAddEquiv_ofMul_neg_one_pow]

/-- *The trace form of the unramified quadratic extension of a finite extension of $`\mathbb{Q}_2`*:
if {lean}`K` is a finite extension of $`\mathbb{Q}_2` and $`L = K(\sqrt{\Delta})` its unramified
quadratic extension, then $`w_2(\operatorname{Tr}_*\langle 1\rangle) \ne 0` exactly when the
absolute ramification index of {lean}`K` is odd. -/
theorem sw2Class_formClass_traceTransfer_sq_unramified_ne_zero_iff
    [FinitePadicExtension K 2] (hfin : Module.finrank K L = 2) {x : L} {Δ : Kˣ}
    (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd)
    (hx2 : x ^ 2 = algebraMap K L (Δ : K))
    (h1 : ((QuadraticMap.sq (R := L) (A := L)).traceTransfer K).Nondegenerate) :
    sw2Class (formClass _ h1) ≠ 0 ↔ Odd (absoluteRamificationIndex K 2) := by
  rw [sw2Class_formClass_traceTransfer_sq_of_sq hfin
      (not_mem_range_of_sq_eq_unramified hΔ hx2) hx2 h1,
    cup_kummerClass_two_unramified_ne_zero_iff hΔ]

/-- *The Evens norm of the square root of the unramified class over a finite extension of
$`\mathbb{Q}_2`*: if {lean}`K` is a finite extension of $`\mathbb{Q}_2` and $`L = K(x)` with
$`x^2 = \Delta` the unramified class, then $`N^{Ev}((x)) \ne 0` exactly when the absolute
ramification index of {lean}`K` is odd. -/
theorem galoisEvens_kummerClass_sqrt_unramified_ne_zero_iff
    [FinitePadicExtension K 2] [Invertible (2 : L)] (σ : L →ₐ[K] SeparableClosure K)
    (hfin : Module.finrank K L = 2) {x : L} {Δ : Kˣ}
    (hΔ : ∀ b : Kˣ, (∃ x y : K, (b : K) = x ^ 2 - Δ * y ^ 2) ↔
      Even (normalizedValuation K b).toAdd)
    (hx2 : x ^ 2 = algebraMap K L (Δ : K)) (b : Lˣ) (hb : (b : L) = x) :
    galoisEvens K L σ hfin (kummerClass b) ≠ 0 ↔ Odd (absoluteRamificationIndex K 2) := by
  have : Algebra.IsSeparable K L := Algebra.isSeparable_of_finrank_eq_two two_ne_zero hfin
  rw [galoisEvens2_kummerClass_sqrt σ hfin Δ (not_mem_range_of_sq_eq_unramified hΔ hx2) hx2 b hb,
    cup_kummerClass_two_unramified_ne_zero_iff hΔ]

end TauCeti
