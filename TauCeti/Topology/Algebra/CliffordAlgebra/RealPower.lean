/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.RealPower
public import TauCeti.Topology.Algebra.CliffordAlgebra.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the real powers of $`g^\dagger g`

Let $`Q` be a real quadratic form with a real orthonormal basis $`b`, and $`e_s` the ordered-product
basis of the complexified Clifford algebra $`C\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}})` for
$`1 \otimes b`. For a unit $`g` the matrix of $`g^\dagger g` in the basis $`e_s` is strictly
positive, where $`g^\dagger = \operatorname{complexConj}(\operatorname{reverse}(g))`, with
{name}`CliffordAlgebra.complexConj` and {name}`CliffordAlgebra.reverse`, so its real powers
$`(g^\dagger g)^t` are defined through {name}`Algebra.leftMulMatrixRpow`. This file proves that they
are jointly continuous in the unit $`g` and the exponent $`t`, for the module topology.

## Main results

* {forward}`CliffordAlgebra.continuousOn_leftMulMatrixRpow_complexConj_reverse_mul_self`: the real
  powers $`(g^\dagger g)^t` are jointly continuous in the unit $`g` and the exponent $`t`.
-/

public section

open scoped MatrixOrder ComplexOrder

namespace CliffordAlgebra

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [LinearOrder I] [Fintype I]
  {Q : QuadraticForm ℝ V} {b : Module.Basis I ℝ V}

/-- *The real powers of $`g^\dagger g` are jointly continuous* in the unit $`g` and the exponent
$`t`, where $`g^\dagger = \operatorname{complexConj}(\operatorname{reverse}(g))` and the powers are
taken through the matrix of $`g^\dagger * g` in the ordered-product basis of a real orthonormal
basis. -/
theorem continuousOn_leftMulMatrixRpow_complexConj_reverse_mul_self
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) (hQ : ∀ i, Q (b i) = 1) :
    ContinuousOn (fun p : CliffordAlgebra (Q.baseChange ℂ) × ℝ ↦
        Algebra.leftMulMatrixRpow (basis (Q.baseChange ℂ) (b.baseChange ℂ))
          (complexConj Q (reverse p.1) * p.1) p.2)
      ({g | IsUnit g} ×ˢ Set.univ) := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have hf : Continuous fun p : CliffordAlgebra (Q.baseChange ℂ) × ℝ ↦
      (complexConj Q (reverse p.1) * p.1, p.2) := by fun_prop
  exact Algebra.continuousOn_leftMulMatrixRpow.comp hf.continuousOn
    fun p hp ↦ isStrictlyPositive_leftMulMatrix_complexConj_reverse_mul_self hb hQ hp.1

end CliffordAlgebra
