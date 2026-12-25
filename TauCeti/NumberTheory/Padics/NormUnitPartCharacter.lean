/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.RingTheory.Norm.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The character $`N_{K/\mathbb{Q}_p} |N_{K/\mathbb{Q}_p}|`

Let $`K` be a finite extension of $`\mathbb{Q}_p` and $`E` a $`\mathbb{Q}_p`-algebra of
coefficients. Composing the norm $`N_{K/\mathbb{Q}_p} : K^x \to \mathbb{Q}_p^x`
({name}`TauCeti.Algebra.normUnits`) with Colmez's character $`x \mapsto x |x|` of $`\mathbb{Q}_p^x`
({name}`TauCeti.padicUnitPart`) gives the character

```
ε : Kˣ → Eˣ,    ε(x) = N_{K/ℚ_p}(x) |N_{K/ℚ_p}(x)|      (`TauCeti.normUnitPartCharacter p K E`).
```

Under local class field theory normalized by geometric Frobenius it corresponds to the cyclotomic
character of $`G_K`; its rank-one $`(\varphi, \Gamma)`-module is the Tate line. It is the second
exceptional character in the cohomology of rank-one $`(\varphi, \Gamma)`-modules, and the genericity
and regularity conditions on trianguline parameters exclude ratios equal to $`\varepsilon` times an
algebraic character.

Over $`K = \mathbb{Q}_p` the norm is the identity, so $`\varepsilon` is $`x|x|` itself: it sends
$`p` to $`1` and is the identity on $`\mathbb{Z}_p^x`.

Dividing $`\varepsilon` by the norm leaves its second factor, the absolute value
$`|x|_K = |N_{K/\mathbb{Q}_p}(x)|_p = p^{-v_p(N_{K/\mathbb{Q}_p}(x))}`. For a finite extension $`K`
of $`\mathbb{Q}_p` this is the normalized absolute value of $`K`, the unramified character sending a
uniformizer to $`p^{-f}`, $`f` the residue degree, and
$`\varepsilon = N_{K/\mathbb{Q}_p} \cdot |\cdot|_K`.

## Main definitions

* {forward}`TauCeti.normUnitPartCharacter` applied to $`p`, $`K` and $`E`: the character
  $`x \mapsto N(x) |N(x)|` of $`K^x` with values in $`E^x`.
* {forward}`TauCeti.normAbsCharacter` applied to $`p`, $`K` and $`E`: the character
  $`x \mapsto |N(x)|` of $`K^x` with values in $`E^x`.

## Main results

* {forward}`TauCeti.coe_normUnitPartCharacter_apply`: $`\varepsilon(x) = N(x) p^{-v(N(x))}`.
* {forward}`TauCeti.coe_normAbsCharacter_apply`: $`|x|_K = p^{-v(N(x))}`.
* {forward}`TauCeti.normUnitPartCharacter_eq_mul_normAbsCharacter`:
  $`\varepsilon = N \cdot |\cdot|_K`.
* {forward}`TauCeti.normUnitPartCharacter_self`: over $`\mathbb{Q}_p`, $`\varepsilon` is $`x|x|`
  followed by $`\mathbb{Z}_p^x \to E^x`.
* {forward}`TauCeti.normUnitPartCharacter_self_padicPrimeUnit`,
  {forward}`TauCeti.coe_normUnitPartCharacter_self_padicIntUnitsInclusion`,
  {forward}`TauCeti.normUnitPartCharacter_self_padicIntUnitsInclusion`: over $`\mathbb{Q}_p`,
  $`\varepsilon(p) = 1` and $`\varepsilon(u) = u` for $`u \in \mathbb{Z}_p^x`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  $`(\varphi, \Gamma)`-modules*, J. Amer. Math. Soc. 27 (2014), Example 6.2.6.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), §3.4.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K E : Type*) [Ring K] [Algebra ℚ_[p] K] [CommRing E]
  [Algebra ℚ_[p] E]

/-- The character $`\varepsilon(x) = N_{K/\mathbb{Q}_p}(x) |N_{K/\mathbb{Q}_p}(x)|` of $`K^x` with
values in $`E^x`: Colmez's character $`x \mapsto x |x|` of $`\mathbb{Q}_p^x` composed with the norm
of {lean}`K` over $`\mathbb{Q}_p`. -/
def normUnitPartCharacter : Kˣ →* Eˣ :=
  (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp
    ((((padicIntUnitsInclusion p).comp (padicUnitPart p) : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ) :
      ℚ_[p]ˣ →* ℚ_[p]ˣ).comp (Algebra.normUnits ℚ_[p]))

variable {p K E}

/-- $`\varepsilon(x) = N(x) p^{-v(N(x))}`, where $`N = N_{K/\mathbb{Q}_p}`. -/
theorem coe_normUnitPartCharacter_apply (x : Kˣ) :
    (normUnitPartCharacter p K E x : E) =
      algebraMap ℚ_[p] E (Algebra.norm ℚ_[p] (x : K) *
        (p : ℚ_[p]) ^ (-(Algebra.norm ℚ_[p] (x : K)).valuation)) := by
  simp [normUnitPartCharacter]

variable (p K E) in
/-- The absolute value $`|x|_K = |N_{K/\mathbb{Q}_p}(x)|_p` of $`K^x`, with values in $`E^x`: the
quotient of $`\varepsilon = N_{K/\mathbb{Q}_p} |N_{K/\mathbb{Q}_p}|` by the norm. For a finite
extension {lean}`K` of $`\mathbb{Q}_p` it is the normalized absolute value of {lean}`K`. -/
def normAbsCharacter : Kˣ →* Eˣ :=
  normUnitPartCharacter p K E / (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp
    (Algebra.normUnits ℚ_[p])

variable (p K E) in
/-- *$`\varepsilon = N \cdot |\cdot|_K`*: the character $`\varepsilon` is the norm
$`N_{K/\mathbb{Q}_p}`, read in {lean}`E`, times the absolute value $`|\cdot|_K`. -/
theorem normUnitPartCharacter_eq_mul_normAbsCharacter :
    normUnitPartCharacter p K E =
      (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp (Algebra.normUnits ℚ_[p]) *
        normAbsCharacter p K E :=
  -- `rw [mul_div_cancel]` does not fire on `Kˣ →* Eˣ`: its division is the pointwise one.
  (mul_div_cancel ((Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp (Algebra.normUnits ℚ_[p]))
    (normUnitPartCharacter p K E)).symm

/-- $`|x|_K = p^{-v(N(x))}`, where $`N = N_{K/\mathbb{Q}_p}`. -/
theorem coe_normAbsCharacter_apply (x : Kˣ) :
    (normAbsCharacter p K E x : E) =
      algebraMap ℚ_[p] E ((p : ℚ_[p]) ^ (-(Algebra.norm ℚ_[p] (x : K)).valuation)) := by
  -- Cancel the unit `N(x)` from `ε(x) = N(x) |x|_K`.
  have h := congrArg Units.val
    (DFunLike.congr_fun (normUnitPartCharacter_eq_mul_normAbsCharacter p K E) x)
  rw [MonoidHom.mul_apply, Units.val_mul, coe_normUnitPartCharacter_apply, map_mul] at h
  refine ((Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E) (Algebra.normUnits ℚ_[p] x)).isUnit
    |>.mul_left_cancel ?_).symm
  simpa using h

variable (p E) in
/-- *$`\varepsilon` over $`\mathbb{Q}_p`.* For $`K = \mathbb{Q}_p` the norm is the identity, so
$`\varepsilon` is Colmez's character $`x \mapsto x |x|` followed by the inclusion
$`\mathbb{Z}_p^x \to \mathbb{Q}_p^x` and the coefficient map to $`E^x`. -/
theorem normUnitPartCharacter_self :
    normUnitPartCharacter p ℚ_[p] E =
      (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp
        (((padicIntUnitsInclusion p).comp (padicUnitPart p) : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ) :
          ℚ_[p]ˣ →* ℚ_[p]ˣ) := by
  refine MonoidHom.ext fun x ↦ ?_
  have hx : Algebra.normUnits ℚ_[p] x = x := Units.ext (by simp [Algebra.norm_self])
  simp [normUnitPartCharacter, hx]

variable (p E) in
/-- Over $`\mathbb{Q}_p`, $`\varepsilon(p) = 1`. -/
@[simp]
theorem normUnitPartCharacter_self_padicPrimeUnit :
    normUnitPartCharacter p ℚ_[p] E (padicPrimeUnit p) = 1 := by
  simp [normUnitPartCharacter_self]

/-- Over $`\mathbb{Q}_p`, $`\varepsilon(u) = u` for every $`u \in \mathbb{Z}_p^x`. -/
@[simp]
theorem coe_normUnitPartCharacter_self_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    (normUnitPartCharacter p ℚ_[p] E (padicIntUnitsInclusion p u) : E) =
      algebraMap ℚ_[p] E ((u : ℤ_[p]) : ℚ_[p]) := by
  simp [normUnitPartCharacter_self]

/-- Over $`K = E = \mathbb{Q}_p`, $`\varepsilon(u) = u` in $`\mathbb{Q}_p^x` for every
$`u \in \mathbb{Z}_p^x`. -/
@[simp]
theorem normUnitPartCharacter_self_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    normUnitPartCharacter p ℚ_[p] ℚ_[p] (padicIntUnitsInclusion p u) =
      padicIntUnitsInclusion p u :=
  Units.ext (by simp)

end TauCeti
