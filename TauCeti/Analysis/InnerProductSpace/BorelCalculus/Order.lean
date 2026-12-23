/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Loewner order bounds in the Borel functional calculus

A bounded measurable real-valued function
$`g : \operatorname{spectrum}(\mathbb{C}, a) \to \mathbb{R}` on the spectrum of a normal bounded
operator $`a : H \to_{L}[\mathbb{C}] H` defines a self-adjoint bounded Borel symbol
{forward}`TauCeti.BoundedBorelFunction.ofRealFunction` applied to $`g`, hg and hbound. Specializing
the projection-valued measure order lemmas
({module}`TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Order`) to
{name}`ContinuousLinearMap.spectralPVM` of $`a`, pointwise bounds $`m \le g \le M` on the spectrum
become Loewner order inequalities $`m \cdot 1 \le g(a) \le M \cdot 1`.

## Main declarations

* {forward}`ContinuousLinearMap.borelCalculus_ofRealFunction_nonneg`,
  {forward}`ContinuousLinearMap.smul_one_le_borelCalculus_ofRealFunction`,
  {forward}`ContinuousLinearMap.borelCalculus_ofRealFunction_le_smul_one`: Loewner order bounds for
  real Borel symbols.

## References

* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer (1990), §IX.2.
* W. Rudin, _Functional Analysis_, 2nd ed., McGraw–Hill (1991), Theorem 12.24.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped CStarAlgebra InnerProductSpace

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (a : H →L[ℂ] H) [IsStarNormal a]

/-- A nonnegative real-valued Borel symbol produces a nonnegative operator in the Loewner order. -/
theorem borelCalculus_ofRealFunction_nonneg {g : spectrum ℂ a → ℝ} (hg : Measurable g) (hbound)
    (h0 : ∀ x, 0 ≤ g x) :
    0 ≤ a.borelCalculus (BoundedBorelFunction.ofRealFunction g hg hbound) := by
  rw [← a.integral_spectralPVM]
  exact a.spectralPVM.integral_ofRealFunction_nonneg hg hbound h0

/-- A lower bound $`m \le g x` on the spectrum gives the Loewner lower bound $`m \cdot 1 \le g(a)`.
-/
theorem smul_one_le_borelCalculus_ofRealFunction {g : spectrum ℂ a → ℝ} (hg : Measurable g)
    (hbound) {m : ℝ} (hm : ∀ x, m ≤ g x) :
    m • (1 : H →L[ℂ] H) ≤ a.borelCalculus (BoundedBorelFunction.ofRealFunction g hg hbound) := by
  rw [← a.integral_spectralPVM]
  exact a.spectralPVM.smul_one_le_integral_ofRealFunction hg hbound hm

/-- An upper bound $`g x \le M` on the spectrum gives the Loewner upper bound $`g(a) \le M \cdot 1`.
-/
theorem borelCalculus_ofRealFunction_le_smul_one {g : spectrum ℂ a → ℝ} (hg : Measurable g)
    (hbound) {M : ℝ} (hM : ∀ x, g x ≤ M) :
    a.borelCalculus (BoundedBorelFunction.ofRealFunction g hg hbound) ≤ M • (1 : H →L[ℂ] H) := by
  rw [← a.integral_spectralPVM]
  exact a.spectralPVM.integral_ofRealFunction_le_smul_one hg hbound hM

end ContinuousLinearMap
