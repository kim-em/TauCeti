/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.Sum.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Addition

set_option doc.verso true

/-!
# Fixed-degree compatibility for Abel-Jacobi divisor classes

This file records fixed-degree effective-divisor and symmetric-power compatibility for the
formal Abel-Jacobi divisor class map.  For an effective divisor $`D`, the underlying weighted
divisor-level map sends

$`D \mapsto [D - \operatorname{weightedDegree}(w, D) \cdot [x_0]] \in \operatorname{Pic}^0`.

At the constant weight $`1` this specializes to
$`D \mapsto [D - \deg(D) \cdot [x_0]] \in \operatorname{Pic}^0`, and for ordinary degree-$`d`
divisors therefore models the divisor-class shadow of the Abel map on symmetric powers
$`\operatorname{Sym}^d X \to \operatorname{Pic}^0 X`, $`D \mapsto \mathcal{O}_X(D - d\cdot x_0)`.

The file does not introduce a parallel fixed-degree Abel-map API. It states the required
fixed-degree and {name}`Sym.append` facts directly in terms of the divisor-level homomorphism
{name}`TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.weightedAbelJacobiDivisorClass`.

This file uses the abstract $`\operatorname{Pic}^0` quotient rather than a Picard scheme. No
external mathematics is vendored.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X G : Type*} [AddCommGroup G]

namespace OrderSystem

variable (S : OrderSystem X G)

variable {d e : ℕ}

noncomputable section

/-! ## Weighted fixed-degree Abel-Jacobi classes -/

/-- Changing only the degree index of a fixed-degree divisor does not change its weighted
Abel-Jacobi class. -/
lemma weightedAbelJacobiDivisorClass_cast (w : X → ℤ) (h : S.IsWeightedDegreeZero w)
    {x₀ : X} (hx₀ : w x₀ = 1) {d e : ℕ} (hde : d = e) (D : EffectiveDivisorOfDegree X d) :
    S.weightedAbelJacobiDivisorClass w h hx₀
        (WeilDivisor.EffectiveDivisorOfDegree.cast hde D : WeilDivisor X) =
      S.weightedAbelJacobiDivisorClass w h hx₀ (D : WeilDivisor X) := by
  subst e
  simp

/-- The weighted Abel-Jacobi class of the zero effective divisor is zero. -/
lemma weightedAbelJacobiDivisorClass_effectiveDivisorOfDegree_zero (w : X → ℤ)
    (h : S.IsWeightedDegreeZero w) {x₀ : X} (hx₀ : w x₀ = 1) :
    S.weightedAbelJacobiDivisorClass w h hx₀ (EffectiveDivisorOfDegree.zero X) = 0 := by
  simp

/-- Adding fixed-degree effective divisors sends their weighted Abel-Jacobi class to the sum
of the two classes. -/
lemma weightedAbelJacobiDivisorClass_effectiveDivisorOfDegree_add (w : X → ℤ)
    (h : S.IsWeightedDegreeZero w) {x₀ : X} (hx₀ : w x₀ = 1)
    (D : EffectiveDivisorOfDegree X d) (E : EffectiveDivisorOfDegree X e) :
    S.weightedAbelJacobiDivisorClass w h hx₀ (EffectiveDivisorOfDegree.add D E) =
      S.weightedAbelJacobiDivisorClass w h hx₀ (D : WeilDivisor X) +
        S.weightedAbelJacobiDivisorClass w h hx₀ (E : WeilDivisor X) := by
  exact S.weightedAbelJacobiDivisorClass_add w h hx₀ D E

/-- Appending symmetric-power divisors sends their weighted Abel-Jacobi class to the sum of
the two classes. -/
lemma weightedAbelJacobiDivisorClass_ofSym_append (w : X → ℤ) (h : S.IsWeightedDegreeZero w)
    {x₀ : X} (hx₀ : w x₀ = 1) (s : Sym X d) (t : Sym X e) :
    S.weightedAbelJacobiDivisorClass w h hx₀ (EffectiveDivisorOfDegree.ofSym (s.append t)) =
      S.weightedAbelJacobiDivisorClass w h hx₀ (EffectiveDivisorOfDegree.ofSym s) +
        S.weightedAbelJacobiDivisorClass w h hx₀ (EffectiveDivisorOfDegree.ofSym t) := by
  rw [← EffectiveDivisorOfDegree.add_ofSym]
  exact S.weightedAbelJacobiDivisorClass_effectiveDivisorOfDegree_add w h hx₀
    (EffectiveDivisorOfDegree.ofSym s) (EffectiveDivisorOfDegree.ofSym t)

end

end OrderSystem

end WeilDivisor

end AlgebraicGeometry

end TauCeti
