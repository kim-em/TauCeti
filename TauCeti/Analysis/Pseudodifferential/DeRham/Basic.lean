/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.DeRham.Symbol
public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior derivative on $`\mathbb{R}^n` as a classical symbol

On the coordinate space $`\mathbb{R}^n`, write complex-valued $`k`-forms as functions with values in
the complexified exterior power $`(\bigwedge^k \mathbb{R}^n)_{\mathbb{C}}`. The exterior derivative
is then the first-order differential operator $`d u = \sum_j e_j \land \partial_j u` with constant
coefficients. This file realizes it as a classical symbol of order $`1`
({forward}`TauCeti.ClassicalSymbol.extDeriv`):

* its quantization is $`u \mapsto \sum_j e_j \land \partial_j u` on Schwartz input, with no
  smoothing remainder ({forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_extDeriv`);
* its principal symbol is the de Rham symbol $`\sigma(d)(x, \xi) = i (\xi \land \cdot)`,
  {name}`TauCeti.HomogeneousSymbol.extDeriv`
  ({forward}`TauCeti.ClassicalSymbol.principal_extDeriv`), so the exactness and ellipticity results
  of {module}`TauCeti.Analysis.Pseudodifferential.DeRham.Symbol` are statements about this operator;
* the symbols form a complex: $`d \circ d = 0` for the pointwise composition of full symbols
  ({forward}`TauCeti.ClassicalSymbol.extDeriv_comp_extDeriv`).

It is an instance of the classical symbol {name}`TauCeti.ClassicalSymbol.ofLinear` $`L` of a
first-order operator $`u \mapsto -i \sum_j L(e_j) \partial_j u` with constant coefficients, whose
full and principal symbol is $`L \xi`, applied to the map
{forward_lean}`L = TauCeti.HomogeneousSymbol.extDerivLinear` that also defines the de Rham symbol.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §7, pp. 520–522.
-/

public section

noncomputable section

open scoped LineDeriv SchwartzMap

namespace TauCeti

namespace ClassicalSymbol

variable {n : ℕ}

variable (n) in
/-- *The exterior derivative* on {lean}`k`-forms on $`\mathbb{R}^n`, acting on functions with values
in complex {lean}`k`-forms: the classical symbol of order $`1` of
$`d u = \sum_j e_j \land \partial_j u`
({forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_extDeriv`), with principal symbol
{name}`HomogeneousSymbol.extDeriv` ({forward}`TauCeti.ClassicalSymbol.principal_extDeriv`). -/
def extDeriv (k : ℕ) :
    ClassicalSymbol n (WithLp 2 (Complexification (⋀[ℝ]^k (CoordinateSpace n))))
      (WithLp 2 (Complexification (⋀[ℝ]^(k + 1) (CoordinateSpace n)))) 1 :=
  ofLinear (HomogeneousSymbol.extDerivLinear _ k)

/-- The principal symbol of the exterior derivative is the de Rham symbol $`i (\xi \land \cdot)`. -/
@[simp]
theorem principal_extDeriv (k : ℕ) :
    (extDeriv n k).principal = HomogeneousSymbol.extDeriv _ _ k := by
  rw [extDeriv, principal_ofLinear]
  ext1
  funext p
  rw [HomogeneousSymbol.coefficient_ofLinear, HomogeneousSymbol.coefficient_extDeriv,
    HomogeneousSymbol.extDerivLinear_apply]

/-- The full symbol of the exterior derivative is $`i (\xi \land \cdot)` at every point. -/
@[simp]
theorem coefficient_toSymbol_extDeriv (k : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    (extDeriv n k).toSymbol.coefficient p =
      Complex.I • (ExteriorAlgebra.wedgeLeft p.2 k).toContinuousLinearMap.complexifyL2 := by
  rw [extDeriv, coefficient_toSymbol_ofLinear, HomogeneousSymbol.extDerivLinear_apply]

/-- *The exterior derivatives form a complex* at the level of full symbols: $`d \circ d = 0`, since
$`\xi \land \xi = 0`. -/
@[simp]
theorem extDeriv_comp_extDeriv (k : ℕ) : (extDeriv n (k + 1)).comp (extDeriv n k) = 0 := by
  ext1
  ext1
  funext p
  have h (k : ℕ) : (extDeriv n k).toSymbol.coefficient p =
      (HomogeneousSymbol.extDeriv (CoordinateSpace n) (CoordinateSpace n) k).coefficient p := by
    rw [coefficient_toSymbol_extDeriv, HomogeneousSymbol.coefficient_extDeriv]
  rw [toSymbol_comp, Symbol.coefficient_comp, h, h, toSymbol_zero, Symbol.coefficient_zero]
  exact HomogeneousSymbol.coefficient_comp_coefficient_eq_zero
    (HomogeneousSymbol.extDeriv_comp_extDeriv k) p

/-- *The exterior derivative is a pseudodifferential operator*: on Schwartz input the quantization
of {lean}`ClassicalSymbol.extDeriv n k` is $`u \mapsto \sum_j e_j \land \partial_j u`, with no
smoothing remainder. -/
theorem quantizeSchwartzValue_extDeriv (k : ℕ)
    (u : 𝓢(CoordinateSpace n, WithLp 2 (Complexification (⋀[ℝ]^k (CoordinateSpace n)))))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (extDeriv n k).toSymbol.coefficient u x =
      ∑ j, (ExteriorAlgebra.wedgeLeft (EuclideanSpace.single j 1 : CoordinateSpace n)
        k).toContinuousLinearMap.complexifyL2
          (∂_{(EuclideanSpace.single j 1 : CoordinateSpace n)} u x) := by
  rw [extDeriv, quantizeSchwartzValue_ofLinear, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [HomogeneousSymbol.extDerivLinear_apply, smul_apply, smul_smul]
  simp

end ClassicalSymbol

end TauCeti
