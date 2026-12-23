/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.DoubleRoot
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Symbol
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.TripleRoot
import TauCeti.Algebra.Polynomial.Cubic.RepeatedRoot
import TauCeti.Algebra.Polynomial.Cubic.TripleRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate's algorithm: the stopping conditions, and termination

Tate's algorithm reads the reduction symbol of a minimal Weierstrass equation over a discrete
valuation ring $`R` with uniformiser $`\varpi` and perfect residue field $`k`. It alternates changes
of variables over $`R` with divisibility tests, and stops as soon as one test succeeds. This file
records the test at which the algorithm stops as a predicate on an integral equation,
{forward_lean}`WeierstrassCurve.IsTateTerminal W ϖ s`, and proves that the algorithm terminates:
every minimal equation is carried by a change of variables over $`R` to an equation on which one of
the stopping tests succeeds.

The stopping conditions are stated on the coefficients of $`W` without dividing by $`\varpi`. With
the residue cubic $`P(T) = T^3 + (a_2/\varpi) T^2 + (a_4/\varpi^2) T + a_6/\varpi^3` of the Step 6
normal form, they are:

* $`I_0`: $`\varpi \nmid \Delta` (Step 1);
* $`I_n` for $`n \ge 1`: the reduction is singular at the origin ($`\varpi \mid a_3, a_4, a_6`),
  $`\varpi \nmid b_2`, and $`v(\Delta) = n` (Step 2);
* {name (full := TauCeti.ReductionSymbol.II)}`II`,
  {name (full := TauCeti.ReductionSymbol.III)}`III`,
  {name (full := TauCeti.ReductionSymbol.IV)}`IV`: the reduction is singular at the origin,
  $`\varpi \mid b_2`, and respectively $`\varpi^2 \nmid a_6`; $`\varpi^2 \mid a_6` and
  $`\varpi^3 \nmid b_8`; $`\varpi^2 \mid a_6`, $`\varpi^3 \mid b_8` and $`\varpi^3 \nmid b_6` (Steps
  3 to 5);
* $`I_0^*`: the Step 6 normal form $`\varpi \mid a_1, a_2`, $`\varpi^2 \mid a_3, a_4`,
  $`\varpi^3 \mid a_6`, and $`P` has nonzero discriminant, that is
  $`\varpi^7 \nmid \operatorname{disc}(T^3 + a_2(T^2) + a_4(T) + a_6)`
  ({forward}`WeierstrassCurve.pow_seven_dvd_discr_iff`);
* $`I_n^*` for $`n \ge 1`: the stopping stage $`n` of the subprocedure of Step 7
  ({name}`WeierstrassCurve.IsTateOddStage`, {name}`WeierstrassCurve.IsTateEvenStage`);
* $`\mathrm{IV}^*`, $`\mathrm{III}^*`, $`\mathrm{II}^*`: the normal forms and tests of Steps 8, 9
  and 10.

The equation must be minimal for the algorithm to stop: on a non-minimal equation the triple-root
branch may reach Step 11, which rescales the equation and starts again. Minimality is used only
there.

The algorithmic Ogg exponent $`v(\Delta) - m + 1` of a symbol with $`m` components
({name}`TauCeti.ReductionSymbol.algorithmicOggExponent`) is $`0` at $`I_0` and $`1` at $`I_n`, since
there $`v(\Delta) = n`; at every additive symbol the stopping conditions force $`v(\Delta) > m`, so
the exponent is at least $`2`.

## Main definitions

* {forward}`WeierstrassCurve.IsTateTerminal`: Tate's algorithm, run on $`W`, stops with output $`s`
  without a further change of variables.

## Main results

* {forward}`WeierstrassCurve.exists_isTateTerminal`: *Tate's algorithm terminates.* Over a discrete
  valuation ring with perfect residue field, a minimal equation with nonzero discriminant is carried
  by a change of variables over $`R` to an equation on which the algorithm stops.
* {forward}`WeierstrassCurve.IsTateTerminal.isTateOddStage_zero_of_IStar`: every positive $`I_n^*`
  stopping condition implies the stage-one normal form.
* {forward}`WeierstrassCurve.IsTateTerminal.isTateOddStage_of_IStar_two_mul_add_one` and
  {forward}`WeierstrassCurve.IsTateTerminal.isTateEvenStage_of_IStar_two_mul_add_two`: the odd and
  even stopping conditions supply their respective stage and discriminant tests.
* {forward}`WeierstrassCurve.isTateTerminal_map_iff`: the stopping conditions transfer along a ring
  map that reflects divisibility by powers of the uniformiser.
* {forward}`WeierstrassCurve.IsTateTerminal.addVal_Δ_eq`: at a symbol $`I_n`, the discriminant has
  valuation $`n`.
* {forward}`WeierstrassCurve.IsTateTerminal.pow_componentCount_add_one_dvd_Δ`: at an additive symbol
  with $`m` components, $`\varpi^{m+1} \mid \Delta`.
* {forward}`WeierstrassCurve.IsTateTerminal.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆` and
  {forward}`WeierstrassCurve.IsTateTerminal.dvd_c₄`: at an additive symbol, $`\varpi` divides
  $`b_2`, $`a_3`, $`a_4`, $`a_6` and hence $`c_4`.
* {forward}`WeierstrassCurve.IsTateTerminal.ne_zero`: at a symbol other than $`I_0`, the uniformiser
  $`\varpi` is nonzero.
* {forward}`WeierstrassCurve.IsTateTerminal.prime_and_not_dvd_of_IVStar`: at $`\mathrm{IV}^*`, with
  $`a_3 = \varpi^2 A_3` and $`a_6 = \varpi^4 A_6`, the uniformiser is prime and
  $`\varpi \nmid A_3^2 + 4 A_6`.
* {forward}`WeierstrassCurve.IsTateTerminal.dvd_Δ_iff`: the algorithm stops at a symbol other than
  $`I_0` exactly when $`\varpi \mid \Delta`.
* {forward}`WeierstrassCurve.IsTateTerminal.two_le_algorithmicOggExponent`: at an additive symbol,
  the algorithmic Ogg exponent is at least $`2`.

The output of the algorithm is not shown here to be independent of the choices made along the way.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, IV.9.
* J. Tate, _Algorithm for determining the type of a singular fibre in an elliptic pencil_, in
  _Modular Functions of One Variable IV_, LNM 476 (1975), 33–52.
-/

public section

namespace WeierstrassCurve

open IsLocalRing IsDiscreteValuationRing TauCeti

section CommRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)

/-- *The stopping conditions of Tate's algorithm.* {lean}`W.IsTateTerminal ϖ` applied to $`s` says
that Tate's algorithm, run on the integral equation {lean}`W` with uniformiser {lean}`ϖ`, stops with
output $`s` without a further change of variables. The conditions are those listed in the module
docstring; for $`I_n^*` the stage $`n = 2k + 1` or $`n = 2k + 2` is the normal form
{name}`IsTateOddStage` for {lean}`ϖ` and $`k` or {name}`IsTateEvenStage` for {lean}`ϖ` and $`k` of
the subprocedure of Step 7. -/
def IsTateTerminal : ReductionSymbol → Prop
  | .I 0 => ¬ ϖ ∣ W.Δ
  | .I (n + 1) => ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ ∧ ¬ ϖ ∣ W.b₂ ∧ ϖ ^ (n + 1) ∣ W.Δ ∧
      ¬ ϖ ^ (n + 2) ∣ W.Δ
  | .II => ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ ∧ ¬ ϖ ^ 2 ∣ W.a₆
  | .III => ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ^ 2 ∣ W.a₆ ∧ ¬ ϖ ^ 3 ∣ W.b₈
  | .IV => ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ^ 2 ∣ W.a₆ ∧ ϖ ^ 3 ∣ W.b₈ ∧ ¬ ϖ ^ 3 ∣ W.b₆
  | .IStar 0 => ϖ ∣ W.a₁ ∧ ϖ ∣ W.a₂ ∧ ϖ ^ 2 ∣ W.a₃ ∧ ϖ ^ 2 ∣ W.a₄ ∧ ϖ ^ 3 ∣ W.a₆ ∧
      ¬ ϖ ^ 7 ∣ (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr
  | .IStar (n + 1) =>
      (∃ k, n = 2 * k ∧ IsTateOddStage ϖ k W ∧ ¬ ϖ ^ (2 * k + 5) ∣ W.b₆) ∨
        ∃ k, n = 2 * k + 1 ∧ IsTateEvenStage ϖ k W ∧ ¬ ϖ ^ (2 * k + 7) ∣ discrim W.a₂ W.a₄ W.a₆
  | .IVStar => ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 2 ∣ W.a₃ ∧ ϖ ^ 3 ∣ W.a₄ ∧ ϖ ^ 4 ∣ W.a₆ ∧
      ¬ ϖ ^ 5 ∣ W.b₆
  | .IIIStar => ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 3 ∣ W.a₃ ∧ ϖ ^ 3 ∣ W.a₄ ∧ ϖ ^ 5 ∣ W.a₆ ∧
      ¬ ϖ ^ 4 ∣ W.a₄
  | .IIStar => ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 3 ∣ W.a₃ ∧ ϖ ^ 4 ∣ W.a₄ ∧ ϖ ^ 5 ∣ W.a₆ ∧
      ¬ ϖ ^ 6 ∣ W.a₆

variable {W ϖ}

@[simp]
theorem isTateTerminal_I_zero : W.IsTateTerminal ϖ (.I 0) ↔ ¬ ϖ ∣ W.Δ :=
  Iff.rfl

@[simp]
theorem isTateTerminal_I_add_one {n : ℕ} : W.IsTateTerminal ϖ (.I (n + 1)) ↔
    ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ ∧ ¬ ϖ ∣ W.b₂ ∧ ϖ ^ (n + 1) ∣ W.Δ ∧ ¬ ϖ ^ (n + 2) ∣ W.Δ :=
  Iff.rfl

@[simp]
theorem isTateTerminal_II : W.IsTateTerminal ϖ .II ↔
    ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ ∧ ¬ ϖ ^ 2 ∣ W.a₆ :=
  Iff.rfl

@[simp]
theorem isTateTerminal_III : W.IsTateTerminal ϖ .III ↔
    ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ^ 2 ∣ W.a₆ ∧ ¬ ϖ ^ 3 ∣ W.b₈ :=
  Iff.rfl

@[simp]
theorem isTateTerminal_IV : W.IsTateTerminal ϖ .IV ↔
    ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ^ 2 ∣ W.a₆ ∧ ϖ ^ 3 ∣ W.b₈ ∧ ¬ ϖ ^ 3 ∣ W.b₆ :=
  Iff.rfl

@[simp]
theorem isTateTerminal_IStar_zero : W.IsTateTerminal ϖ (.IStar 0) ↔
    ϖ ∣ W.a₁ ∧ ϖ ∣ W.a₂ ∧ ϖ ^ 2 ∣ W.a₃ ∧ ϖ ^ 2 ∣ W.a₄ ∧ ϖ ^ 3 ∣ W.a₆ ∧
      ¬ ϖ ^ 7 ∣ (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr :=
  Iff.rfl

@[simp]
theorem isTateTerminal_IStar_add_one {n : ℕ} : W.IsTateTerminal ϖ (.IStar (n + 1)) ↔
    (∃ k, n = 2 * k ∧ IsTateOddStage ϖ k W ∧ ¬ ϖ ^ (2 * k + 5) ∣ W.b₆) ∨
      ∃ k, n = 2 * k + 1 ∧ IsTateEvenStage ϖ k W ∧ ¬ ϖ ^ (2 * k + 7) ∣ discrim W.a₂ W.a₄ W.a₆ :=
  Iff.rfl

/-- Both branches of the stopping test for $`I_n^*` satisfy the normal form of stage $`1` of the
subprocedure: $`\varpi \mid a_1`, $`\varpi \parallel a_2`, $`\varpi^2 \mid a_3`,
$`\varpi^3 \mid a_4` and $`\varpi^4 \mid a_6`. -/
theorem IsTateTerminal.isTateOddStage_zero_of_IStar {n : ℕ}
    (h : W.IsTateTerminal ϖ (.IStar (n + 1))) :
    IsTateOddStage ϖ 0 W := by
  rcases isTateTerminal_IStar_add_one.1 h with ⟨k, -, hs, -⟩ | ⟨k, -, hs, -⟩
  · obtain ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩ := isTateOddStage_iff.1 hs
    exact isTateOddStage_iff.2 ⟨h₁, h₂, h₂', (pow_dvd_pow ϖ (by omega)).trans h₃,
      (pow_dvd_pow ϖ (by omega)).trans h₄, (pow_dvd_pow ϖ (by omega)).trans h₆⟩
  · obtain ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩ := isTateEvenStage_iff.1 hs
    exact isTateOddStage_iff.2 ⟨h₁, h₂, h₂', (pow_dvd_pow ϖ (by omega)).trans h₃,
      (pow_dvd_pow ϖ (by omega)).trans h₄, (pow_dvd_pow ϖ (by omega)).trans h₆⟩

/-- The stopping test at $`I^*_{2k+1}` is the odd stage {lean}`k` with $`\varpi^{2k+5} \nmid b_6`.
-/
theorem IsTateTerminal.isTateOddStage_of_IStar_two_mul_add_one {k : ℕ}
    (h : W.IsTateTerminal ϖ (.IStar (2 * k + 1))) :
    IsTateOddStage ϖ k W ∧
      ¬ ϖ ^ (2 * k + 5) ∣ W.b₆ := by
  rcases isTateTerminal_IStar_add_one.1 h with ⟨k', hk, hs, hb⟩ | ⟨k', hk, -, -⟩
  · obtain rfl : k' = k := by omega
    exact ⟨hs, hb⟩
  · omega

/-- The stopping test at $`I^*_{2k+2}` is the even stage {lean}`k` with
$`\varpi^{2k+7} \nmid a_4^2 - 4 a_2 a_6`. -/
theorem IsTateTerminal.isTateEvenStage_of_IStar_two_mul_add_two {k : ℕ}
    (h : W.IsTateTerminal ϖ (.IStar (2 * k + 2))) :
    IsTateEvenStage ϖ k W ∧
      ¬ ϖ ^ (2 * k + 7) ∣ discrim W.a₂
        W.a₄ W.a₆ := by
  rcases isTateTerminal_IStar_add_one.1 h with ⟨k', hk, -, -⟩ | ⟨k', hk, hs, hb⟩
  · omega
  · obtain rfl : k' = k := by omega
    exact ⟨hs, hb⟩

@[simp]
theorem isTateTerminal_IVStar : W.IsTateTerminal ϖ .IVStar ↔
    ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 2 ∣ W.a₃ ∧ ϖ ^ 3 ∣ W.a₄ ∧ ϖ ^ 4 ∣ W.a₆ ∧ ¬ ϖ ^ 5 ∣ W.b₆ :=
  Iff.rfl

@[simp]
theorem isTateTerminal_IIIStar : W.IsTateTerminal ϖ .IIIStar ↔
    ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 3 ∣ W.a₃ ∧ ϖ ^ 3 ∣ W.a₄ ∧ ϖ ^ 5 ∣ W.a₆ ∧ ¬ ϖ ^ 4 ∣ W.a₄ :=
  Iff.rfl

@[simp]
theorem isTateTerminal_IIStar : W.IsTateTerminal ϖ .IIStar ↔
    ϖ ∣ W.a₁ ∧ ϖ ^ 2 ∣ W.a₂ ∧ ϖ ^ 3 ∣ W.a₃ ∧ ϖ ^ 4 ∣ W.a₄ ∧ ϖ ^ 5 ∣ W.a₆ ∧ ¬ ϖ ^ 6 ∣ W.a₆ :=
  Iff.rfl

/-- *The stopping conditions are read along a ring map that reflects divisibility by powers of the
uniformiser.* If $`f \varpi^n \mid f x \leftrightarrow \varpi^n \mid x` for all $`n` and $`x`, then
Tate's algorithm stops on {lean}`W.map f` with uniformiser {lean}`f ϖ` exactly where it stops on
{lean}`W` with uniformiser {lean}`ϖ`. For instance the cast from $`\mathbb{Z}` to a discrete
valuation ring with uniformiser a prime $`p` reflects divisibility by powers of $`p`
({name (scope := "TauCeti.Data.Nat.Prime.IntCast")}`Nat.Prime.pow_dvd_intCast_iff`), so the symbol
of an integral equation over $`\mathbb{Z}` can be computed over $`\mathbb{Z}`. -/
theorem isTateTerminal_map_iff {S : Type*} [CommRing S] (f : R →+* S)
    (hf : ∀ (n : ℕ) (x : R), f ϖ ^ n ∣ f x ↔ ϖ ^ n ∣ x) {s : ReductionSymbol} :
    (W.map f).IsTateTerminal (f ϖ) s ↔ W.IsTateTerminal ϖ s := by
  have hf₁ (x : R) : f ϖ ∣ f x ↔ ϖ ∣ x := by simpa using hf 1 x
  have hd : (Cubic.mk 1 (f W.a₂) (f W.a₄) (f W.a₆)).discr =
      f (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr := by
    simp [Cubic.discr, map_ofNat]
  have hq : discrim (f W.a₂) (f W.a₄) (f W.a₆) = f (discrim W.a₂ W.a₄ W.a₆) := by
    simp [discrim, map_ofNat]
  rcases s with (_ | n) | _ | _ | _ | (_ | n) | _ | _ | _ <;>
    simp [IsTateTerminal, hd, hq, hf, hf₁]

/-- At a stopping symbol other than $`I_n` with $`m` components, $`\varpi^{m+1}` divides the
discriminant. This is the bound that makes the algorithmic Ogg exponent at least $`2` there. -/
theorem IsTateTerminal.pow_componentCount_add_one_dvd_Δ (hϖ : Prime ϖ)
    {s : ReductionSymbol} (h : W.IsTateTerminal ϖ s) (hs : ∀ n, s ≠ .I n) :
    ϖ ^ (s.componentCount + 1) ∣ W.Δ := by
  match s, h with
  | .I n, _ => exact absurd rfl (hs n)
  | .II, ⟨hb₂, h₃, h₄, h₆, _⟩ =>
    simpa using W.sq_dvd_Δ_of_dvd_b₂_of_dvd_a₃_of_dvd_a₄_of_dvd_a₆ ϖ hb₂ h₃ h₄ h₆
  | .III, ⟨hb₂, h₃, h₄, h₆, _⟩ =>
    simpa using W.pow_three_dvd_Δ_of_dvd_b₂_of_dvd_a₃_of_dvd_a₄_of_sq_dvd_a₆ ϖ hb₂ h₃ h₄ h₆
  | .IV, ⟨hb₂, ⟨A₃, h₃⟩, _, ⟨A₆, h₆⟩, hb₈, _⟩ =>
    have hb₆ : ϖ ^ 2 ∣ W.b₆ := ⟨A₃ ^ 2 + 4 * A₆, by rw [b₆, h₃, h₆]; ring⟩
    simpa using W.pow_four_dvd_Δ_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈ ϖ hϖ hb₂ hb₆ hb₈
  | .IStar 0, ⟨h₁, h₂, h₃, h₄, h₆, _⟩ => simpa using W.pow_six_dvd_Δ_of_pow_dvd ϖ h₁ h₂ h₃ h₄ h₆
  | .IStar (n + 1), .inl ⟨k, hk, hW, _⟩ =>
    subst hk
    simpa only [ReductionSymbol.componentCount_IStar, show 2 * k + 1 + 5 + 1 = 2 * k + 7 by ring]
      using hW.pow_dvd_Δ
  | .IStar (n + 1), .inr ⟨k, hk, hW, _⟩ =>
    subst hk
    simpa only [ReductionSymbol.componentCount_IStar,
      show 2 * k + 1 + 1 + 5 + 1 = 2 * k + 8 by ring] using hW.pow_dvd_Δ
  | .IVStar, ⟨h₁, h₂, h₃, h₄, h₆, _⟩ => simpa using W.pow_eight_dvd_Δ_of_stepEight ϖ h₁ h₂ h₃ h₄ h₆
  | .IIIStar, ⟨h₁, h₂, h₃, h₄, h₆, _⟩ => simpa using W.pow_nine_dvd_Δ_of_stepNine ϖ h₁ h₂ h₃ h₄ h₆
  | .IIStar, ⟨h₁, h₂, h₃, h₄, h₆, _⟩ => simpa using W.pow_ten_dvd_Δ_of_stepTen ϖ h₁ h₂ h₃ h₄ h₆

/-- At a stopping symbol other than $`I_n`, the equation is in the additive normal form of Step 2 of
Tate's algorithm: {lean}`ϖ` divides {name}`b₂`, {name}`a₃`, {name}`a₄` and {name}`a₆`. -/
theorem IsTateTerminal.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ {s : ReductionSymbol}
    (h : W.IsTateTerminal ϖ s) (hs : ∀ n, s ≠ .I n) :
    ϖ ∣ W.b₂ ∧ ϖ ∣ W.a₃ ∧ ϖ ∣ W.a₄ ∧ ϖ ∣ W.a₆ := by
  have hb₂ (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ∣ W.a₂) : ϖ ∣ W.b₂ := by
    rw [b₂]
    exact dvd_add (dvd_pow h₁ two_ne_zero) (dvd_mul_of_dvd_right h₂ 4)
  have hp {k : ℕ} {x : R} (hk : k ≠ 0) (hx : ϖ ^ k ∣ x) : ϖ ∣ x := (dvd_pow_self ϖ hk).trans hx
  match s, h with
  | .I n, _ => exact absurd rfl (hs n)
  | .II, h =>
    obtain ⟨hb₂, h₃, h₄, h₆, -⟩ := isTateTerminal_II.1 h
    exact ⟨hb₂, h₃, h₄, h₆⟩
  | .III, h =>
    obtain ⟨hb₂, h₃, h₄, h₆, -⟩ := isTateTerminal_III.1 h
    exact ⟨hb₂, h₃, h₄, hp (by omega) h₆⟩
  | .IV, h =>
    obtain ⟨hb₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IV.1 h
    exact ⟨hb₂, h₃, h₄, hp (by omega) h₆⟩
  | .IStar 0, h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IStar_zero.1 h
    exact ⟨hb₂ h₁ h₂, hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
  | .IStar (_ + 1), h =>
    rcases isTateTerminal_IStar_add_one.1 h with ⟨_, -, hW, -⟩ | ⟨_, -, hW, -⟩
    · obtain ⟨h₁, h₂, -, h₃, h₄, h₆⟩ := isTateOddStage_iff.1 hW
      exact ⟨hb₂ h₁ h₂, hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
    · obtain ⟨h₁, h₂, -, h₃, h₄, h₆⟩ := isTateEvenStage_iff.1 hW
      exact ⟨hb₂ h₁ h₂, hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
  | .IVStar, h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IVStar.1 h
    exact ⟨hb₂ h₁ (hp (by omega) h₂), hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
  | .IIIStar, h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IIIStar.1 h
    exact ⟨hb₂ h₁ (hp (by omega) h₂), hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩
  | .IIStar, h =>
    obtain ⟨h₁, h₂, h₃, h₄, h₆, -⟩ := isTateTerminal_IIStar.1 h
    exact ⟨hb₂ h₁ (hp (by omega) h₂), hp (by omega) h₃, hp (by omega) h₄, hp (by omega) h₆⟩

/-- *At a stopping symbol other than $`I_n`, {lean}`ϖ` divides {name}`c₄`.* In the additive normal
form {lean}`ϖ` divides {name}`b₂` and {name}`b₄`, and $`c_4 = b_2^2 - 24 b_4`. -/
theorem IsTateTerminal.dvd_c₄ {s : ReductionSymbol} (h : W.IsTateTerminal ϖ s)
    (hs : ∀ n, s ≠ .I n) : ϖ ∣ W.c₄ := by
  obtain ⟨hb₂, h₃, h₄, h₆⟩ := h.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ hs
  have hb₄ := (W.dvd_b₄_and_dvd_b₆_and_sq_dvd_b₈_of_dvd_b₂_of_dvd_a₃_of_dvd_a₄_of_dvd_a₆
    ϖ hb₂ h₃ h₄ h₆).1
  rw [c₄]
  exact dvd_sub (dvd_pow hb₂ two_ne_zero) (dvd_mul_of_dvd_right hb₄ _)

/-- *At a stopping symbol other than $`I_0`, the uniformiser is nonzero.* If $`\varpi = 0`, the
divisibility conditions force the relevant coefficients to vanish, and then the stopping test
{forward_lean}`¬ 0 ^ k ∣ _` fails. -/
theorem IsTateTerminal.ne_zero {s : ReductionSymbol} (h : W.IsTateTerminal ϖ s) (hs : s ≠ .I 0) :
    ϖ ≠ 0 := by
  rintro rfl
  have hz {k : ℕ} (hk : k ≠ 0) {x : R} : (0 : R) ^ k ∣ x ↔ x = 0 := by
    rw [zero_pow hk, zero_dvd_iff]
  match s, h with
  | .I 0, _ => exact hs rfl
  | .I (n + 1), h =>
    obtain ⟨-, -, -, -, hΔ, hΔ'⟩ := isTateTerminal_I_add_one.1 h
    exact hΔ' ((hz (by omega)).2 ((hz (by omega)).1 hΔ))
  | .II, h =>
    obtain ⟨-, -, -, h₆, h₆'⟩ := isTateTerminal_II.1 h
    exact h₆' ((hz two_ne_zero).2 (zero_dvd_iff.1 h₆))
  | .III, h =>
    obtain ⟨-, h₃, h₄, h₆, hb₈⟩ := isTateTerminal_III.1 h
    rw [zero_dvd_iff] at h₃ h₄
    exact hb₈ ((hz three_ne_zero).2 (by rw [b₈, h₃, h₄, (hz two_ne_zero).1 h₆]; ring))
  | .IV, h =>
    obtain ⟨-, h₃, -, h₆, -, hb₆⟩ := isTateTerminal_IV.1 h
    rw [zero_dvd_iff] at h₃
    exact hb₆ ((hz three_ne_zero).2 (by rw [b₆, h₃, (hz two_ne_zero).1 h₆]; ring))
  | .IStar 0, h =>
    obtain ⟨-, -, -, h₄, h₆, hd⟩ := isTateTerminal_IStar_zero.1 h
    exact hd ((hz (by norm_num)).2
      (by rw [Cubic.discr, (hz two_ne_zero).1 h₄, (hz three_ne_zero).1 h₆]; ring))
  | .IStar (_ + 1), h =>
    rcases isTateTerminal_IStar_add_one.1 h with ⟨_, -, hW, -⟩ | ⟨_, -, hW, -⟩
    · obtain ⟨-, h₂, h₂', -⟩ := isTateOddStage_iff.1 hW
      exact h₂' ((hz two_ne_zero).2 (zero_dvd_iff.1 h₂))
    · obtain ⟨-, h₂, h₂', -⟩ := isTateEvenStage_iff.1 hW
      exact h₂' ((hz two_ne_zero).2 (zero_dvd_iff.1 h₂))
  | .IVStar, h =>
    obtain ⟨-, -, h₃, -, h₆, hb₆⟩ := isTateTerminal_IVStar.1 h
    exact hb₆ ((hz (by norm_num)).2
      (by rw [b₆, (hz two_ne_zero).1 h₃, (hz (by norm_num)).1 h₆]; ring))
  | .IIIStar, h =>
    obtain ⟨-, -, -, h₄, -, h₄'⟩ := isTateTerminal_IIIStar.1 h
    exact h₄' ((hz (by norm_num)).2 ((hz three_ne_zero).1 h₄))
  | .IIStar, h =>
    obtain ⟨-, -, -, -, h₆, h₆'⟩ := isTateTerminal_IIStar.1 h
    exact h₆' ((hz (by norm_num)).2 ((hz (by norm_num)).1 h₆))

/-- *At the symbol $`\mathrm{IV}^*`, the residue quadratic has distinct roots.* If $`(\varpi)` is a
prime ideal, $`a_3 = \varpi^2 A_3` and $`a_6 = \varpi^4 A_6`, then the test
$`\varpi^5 \nmid b_6 = \varpi^4 (A_3^2 + 4 A_6)` says that {lean}`ϖ` is prime and does not divide
the discriminant $`A_3^2 + 4 A_6` of $`T^2 + A_3 T - A_6`. -/
theorem IsTateTerminal.prime_and_not_dvd_of_IVStar (hϖ : (Ideal.span {ϖ}).IsPrime)
    (h : W.IsTateTerminal ϖ .IVStar) {A₃ A₆ : R} (h₃ : W.a₃ = ϖ ^ 2 * A₃)
    (h₆ : W.a₆ = ϖ ^ 4 * A₆) : Prime ϖ ∧ ¬ ϖ ∣ A₃ ^ 2 + 4 * A₆ := by
  obtain ⟨-, -, -, -, -, hb₆⟩ := isTateTerminal_IVStar.1 h
  have hb : W.b₆ = ϖ ^ 4 * (A₃ ^ 2 + 4 * A₆) := by
    rw [b₆, h₃, h₆]
    ring
  refine ⟨(Ideal.span_singleton_prime (h.ne_zero nofun)).1 hϖ, fun hd ↦ hb₆ ?_⟩
  rw [hb, pow_succ]
  exact mul_dvd_mul_left _ hd

/-- *Tate's algorithm stops at a symbol other than $`I_0` exactly when {lean}`ϖ` divides the
discriminant.* -/
theorem IsTateTerminal.dvd_Δ_iff {s : ReductionSymbol}
    (h : W.IsTateTerminal ϖ s) : ϖ ∣ W.Δ ↔ s ≠ .I 0 := by
  refine ⟨fun hΔ hs ↦ (isTateTerminal_I_zero.1 (hs ▸ h)) hΔ, fun hs ↦ ?_⟩
  by_cases hI : ∃ n, s = .I n
  · obtain ⟨n, rfl⟩ := hI
    cases n with
    | zero => exact absurd rfl hs
    | succ n => exact (dvd_pow_self ϖ n.succ_ne_zero).trans (isTateTerminal_I_add_one.1 h).2.2.2.2.1
  · simp only [not_exists] at hI
    obtain ⟨hb₂, h₃, h₄, h₆⟩ := h.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ hI
    exact (dvd_pow_self ϖ two_ne_zero).trans
      (W.sq_dvd_Δ_of_dvd_b₂_of_dvd_a₃_of_dvd_a₄_of_dvd_a₆ ϖ hb₂ h₃ h₄ h₆)

end CommRing

section DiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}
  {W : WeierstrassCurve R}

/-- The $`I_0^*` test is the residue-cubic test. If $`a_2 = \varpi A_2`, $`a_4 = \varpi^2 A_4` and
$`a_6 = \varpi^3 A_6`, then $`\varpi^7` divides the discriminant of $`T^3 + a_2 T^2 + a_4 T + a_6`
exactly when the residue cubic $`T^3 + A_2 T^2 + A_4 T + A_6` over the residue field has zero
discriminant. -/
theorem pow_seven_dvd_discr_iff (hϖ : Irreducible ϖ) {A₂ A₄ A₆ : R} (hA₂ : W.a₂ = ϖ * A₂)
    (hA₄ : W.a₄ = ϖ ^ 2 * A₄) (hA₆ : W.a₆ = ϖ ^ 3 * A₆) :
    ϖ ^ 7 ∣ (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr ↔
      (Cubic.mk 1 (residue R A₂) (residue R A₄) (residue R A₆)).discr = 0 := by
  -- The discriminant is homogeneous of weight `6` in `(a₂, a₄, a₆)`.
  have h : (Cubic.mk 1 (ϖ * A₂) (ϖ ^ 2 * A₄) (ϖ ^ 3 * A₆)).discr =
      ϖ ^ 6 * (Cubic.mk 1 A₂ A₄ A₆).discr := by
    simp only [Cubic.discr]
    ring
  rw [hA₂, hA₄, hA₆, h, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero 6 hϖ.ne_zero), ← Ideal.mem_span_singleton,
    ← hϖ.maximalIdeal_eq, ← residue_eq_zero_iff]
  simp [Cubic.discr, map_ofNat]

/-- At the symbol $`I_n`, the discriminant has valuation {lean}`n`. -/
theorem IsTateTerminal.addVal_Δ_eq (hϖ : Irreducible ϖ) {n : ℕ} (h : W.IsTateTerminal ϖ (.I n)) :
    addVal R W.Δ = n := by
  have key : ϖ ^ n ∣ W.Δ ∧ ¬ ϖ ^ (n + 1) ∣ W.Δ := by
    cases n with
    | zero => simpa using h
    | succ n => exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  rw [← addVal_le_iff_dvd, ← addVal_le_iff_dvd, hϖ.addVal_pow, hϖ.addVal_pow, not_le] at key
  push_cast at key
  exact le_antisymm ((ENat.lt_add_one_iff (ENat.natCast_ne_top n)).1 key.2) key.1

/-- *The algorithmic Ogg exponent at an additive symbol is at least $`2`.* If Tate's algorithm stops
on {lean}`W` with a symbol other than $`I_n`, and {lean}`n` is the valuation of the discriminant,
then $`n - m + 1 \ge 2`, where $`m` is the component count of the symbol. -/
theorem IsTateTerminal.two_le_algorithmicOggExponent (hϖ : Irreducible ϖ) {s : ReductionSymbol}
    (h : W.IsTateTerminal ϖ s) (hs : ∀ n, s ≠ .I n) {n : ℕ} (hn : addVal R W.Δ = n) :
    2 ≤ s.algorithmicOggExponent n := by
  have key := addVal_le_iff_dvd.2 (h.pow_componentCount_add_one_dvd_Δ hϖ.prime hs)
  rw [hϖ.addVal_pow, hn] at key
  have : s.componentCount + 1 ≤ n := by exact_mod_cast key
  rw [ReductionSymbol.algorithmicOggExponent_def]
  omega

/-! ### Termination -/

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable [PerfectField (ResidueField R)]

/-- The double-root branch (Step 7): if the residue cubic of the Step 6 normal form is
$`(T - \rho)^2 (T - \sigma)` with $`\rho \ne \sigma`, the algorithm stops at a symbol $`I_n^*`. -/
private theorem exists_isTateTerminal_of_double_root (hϖ : Irreducible ϖ)
    (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0) (h₁ : ϖ ∣ W.a₁) (h₃ : ϖ ^ 2 ∣ W.a₃) {A₂ A₄ A₆ : R}
    (hA₂ : W.a₂ = ϖ * A₂) (hA₄ : W.a₄ = ϖ ^ 2 * A₄) (hA₆ : W.a₆ = ϖ ^ 3 * A₆)
    {ρ σ : ResidueField R} (hρσ : ρ ≠ σ) (hb : residue R A₂ = -(ρ + ρ + σ))
    (hc : residue R A₄ = ρ * ρ + ρ * σ + ρ * σ) (hd : residue R A₆ = -(ρ * ρ * σ)) :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  obtain ⟨r, g₁, g₂, g₂', g₃, g₄, g₆⟩ :=
    W.exists_variableChange_not_sq_dvd_a₂_and_pow_dvd_a₄_a₆ hϖ h₁ h₃ hA₂ hA₄ hA₆ ρ
      (by rw [hb, hc, hd]; ring) (by rw [hb, hc]; ring)
      (by rw [hb]; exact fun h ↦ hρσ (by linear_combination h))
  obtain ⟨r', t', k, f₁, f₂, f₂', hodd | heven⟩ :=
    exists_variableChange_not_pow_dvd_b₆_or_discrim hϖ _ (by simpa [variableChange_Δ] using hΔ)
      g₁ g₂ g₂' g₃ g₄ g₆
  · refine ⟨VariableChange.mk 1 r' 0 t' * VariableChange.mk 1 r 0 0, .IStar (2 * k + 1), ?_⟩
    rw [mul_smul, isTateTerminal_IStar_add_one]
    exact .inl ⟨k, rfl,
      isTateOddStage_iff.2 ⟨f₁, f₂, f₂', hodd.1, hodd.2.1, hodd.2.2.1⟩, hodd.2.2.2.1⟩
  · refine ⟨VariableChange.mk 1 r' 0 t' * VariableChange.mk 1 r 0 0, .IStar (2 * k + 2), ?_⟩
    rw [mul_smul, isTateTerminal_IStar_add_one]
    exact .inr ⟨k, rfl,
      isTateEvenStage_iff.2 ⟨f₁, f₂, f₂', heven.1, heven.2.1, heven.2.2.1⟩, heven.2.2.2.1⟩

/-- The triple-root branch (Steps 8 to 10): if the residue cubic of the Step 6 normal form is a
cube, the algorithm stops at $`\mathrm{IV}^*`, $`\mathrm{III}^*` or $`\mathrm{II}^*`. Minimality
rules out Step 11. -/
private theorem exists_isTateTerminal_of_triple_root (hϖ : Irreducible ϖ)
    (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0) [IsMinimal R (W.baseChange K)] (h₁ : ϖ ∣ W.a₁)
    (h₃ : ϖ ^ 2 ∣ W.a₃) {A₂ A₄ A₆ : R} (hA₂ : W.a₂ = ϖ * A₂) (hA₄ : W.a₄ = ϖ ^ 2 * A₄)
    (hA₆ : W.a₆ = ϖ ^ 3 * A₆) (hb : residue R A₂ ^ 2 = 3 * residue R A₄)
    (hc : residue R A₄ ^ 2 = 3 * residue R A₂ * residue R A₆)
    (hd : residue R A₂ * residue R A₄ = 9 * residue R A₆) :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  have key (x : R) : residue R x = 0 ↔ ϖ ∣ x := by
    rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  obtain ⟨x, hx⟩ := (key (A₂ ^ 2 - 3 * A₄)).1 (by simp [hb, map_ofNat])
  obtain ⟨y, hy⟩ := (key (A₄ ^ 2 - 3 * A₂ * A₆)).1 (by simp [hc, map_ofNat])
  obtain ⟨z, hz⟩ := (key (A₂ * A₄ - 9 * A₆)).1 (by simp [hd, map_ofNat])
  obtain ⟨r, t, g₁, g₂, g₃, g₄, g₆, hstop⟩ :=
    W.exists_variableChange_not_pow_dvd_b₆_or_a₄_or_a₆ (K := K) hϖ hΔ h₁ h₃ ⟨A₄, hA₄⟩ ⟨A₆, hA₆⟩
      ⟨x, by rw [hA₂, hA₄]; linear_combination ϖ ^ 2 * hx⟩
      ⟨y, by rw [hA₂, hA₄, hA₆]; linear_combination ϖ ^ 4 * hy⟩
      ⟨z, by rw [hA₂, hA₄, hA₆]; linear_combination ϖ ^ 3 * hz⟩
  rcases hstop with hb₆ | ⟨k₃, k₆, hstop⟩
  · exact ⟨_, .IVStar, g₁, g₂, g₃, g₄, g₆, hb₆⟩
  by_cases k₄ : ϖ ^ 4 ∣ (VariableChange.mk 1 r 0 t • W).a₄
  · exact ⟨_, .IIStar, g₁, g₂, k₃, k₄, k₆, hstop.resolve_left (not_not_intro k₄)⟩
  · exact ⟨_, .IIIStar, g₁, g₂, k₃, g₄, k₆, k₄⟩

/-- From the Step 6 normal form $`\varpi \mid a_1, a_2`, $`\varpi^2 \mid a_3, a_4`,
$`\varpi^3 \mid a_6`, the algorithm stops at $`I_0^*` when the residue cubic has nonzero
discriminant, and otherwise in the double- or triple-root branch. -/
private theorem exists_isTateTerminal_of_stepSix (hϖ : Irreducible ϖ) (W : WeierstrassCurve R)
    (hΔ : W.Δ ≠ 0) [IsMinimal R (W.baseChange K)] (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ∣ W.a₂)
    (h₃ : ϖ ^ 2 ∣ W.a₃) (h₄ : ϖ ^ 2 ∣ W.a₄) (h₆ : ϖ ^ 3 ∣ W.a₆) :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  obtain ⟨A₂, hA₂⟩ := h₂
  obtain ⟨A₄, hA₄⟩ := h₄
  obtain ⟨A₆, hA₆⟩ := h₆
  rcases TauCeti.Polynomial.cubic_root_trichotomy (b := residue R A₂) (c := residue R A₄)
    (d := residue R A₆) with hD | ⟨ρ, σ, hρσ, hP⟩ | hP
  · refine ⟨1, .IStar 0, ?_⟩
    rw [one_smul]
    exact ⟨h₁, ⟨A₂, hA₂⟩, h₃, ⟨A₄, hA₄⟩, ⟨A₆, hA₆⟩,
      (pow_seven_dvd_discr_iff hϖ hA₂ hA₄ hA₆).not.2 hD⟩
  · obtain ⟨hb, hc, hd⟩ := TauCeti.Polynomial.cubic_eq_X_sub_C_sq_mul_X_sub_C_iff.1 hP
    exact exists_isTateTerminal_of_double_root hϖ W hΔ h₁ h₃ hA₂ hA₄ hA₆ hρσ hb hc hd
  · obtain ⟨hb, hc, hd⟩ := TauCeti.Polynomial.exists_cubic_eq_X_sub_C_pow_three_iff.1 hP
    exact exists_isTateTerminal_of_triple_root (K := K) hϖ W hΔ h₁ h₃ hA₂ hA₄ hA₆ hb hc hd

/-- From the additive Step 2 normal form $`\varpi \mid b_2` and $`\varpi \mid a_3, a_4, a_6`, the
algorithm stops at {name (full := TauCeti.ReductionSymbol.II)}`II`,
{name (full := TauCeti.ReductionSymbol.III)}`III` or {name (full := TauCeti.ReductionSymbol.IV)}`IV`
(Steps 3 to 5), or reaches the Step 6 normal form. -/
private theorem exists_isTateTerminal_of_dvd_b₂ (hϖ : Irreducible ϖ) (W : WeierstrassCurve R)
    (hΔ : W.Δ ≠ 0) [IsMinimal R (W.baseChange K)] (hb₂ : ϖ ∣ W.b₂) (h₃ : ϖ ∣ W.a₃)
    (h₄ : ϖ ∣ W.a₄) (h₆ : ϖ ∣ W.a₆) :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  by_cases h₆' : ϖ ^ 2 ∣ W.a₆
  swap
  · exact ⟨1, .II, by rw [one_smul]; exact ⟨hb₂, h₃, h₄, h₆, h₆'⟩⟩
  by_cases hb₈ : ϖ ^ 3 ∣ W.b₈
  swap
  · exact ⟨1, .III, by rw [one_smul]; exact ⟨hb₂, h₃, h₄, h₆', hb₈⟩⟩
  by_cases hb₆ : ϖ ^ 3 ∣ W.b₆
  swap
  · exact ⟨1, .IV, by rw [one_smul]; exact ⟨hb₂, h₃, h₄, h₆', hb₈, hb₆⟩⟩
  obtain ⟨s', t', g₁, g₂, g₃, g₄, g₆⟩ :=
    W.exists_variableChange_dvd_a₁_a₂_a₃_a₄_a₆ hϖ hb₂ h₆' hb₆ hb₈
  have : IsMinimal R ((VariableChange.mk 1 0 s' t' • W).baseChange K) := by
    rw [baseChange, ← map_variableChange]
    exact isMinimal_baseChange_smul R (W.baseChange K) _
  obtain ⟨C, s, h⟩ := exists_isTateTerminal_of_stepSix (K := K) hϖ _
    (by simpa [variableChange_Δ] using hΔ) g₁ g₂ g₃ g₄ g₆
  exact ⟨C * VariableChange.mk 1 0 s' t', s, by rwa [mul_smul]⟩

/-- *Tate's algorithm terminates.* Over a discrete valuation ring with uniformiser {lean}`ϖ` and
perfect residue field, a Weierstrass equation over {lean}`R` with nonzero discriminant that is
minimal over the fraction field {lean}`K` is carried by a change of variables over {lean}`R` to an
equation on which one of the stopping tests of Tate's algorithm succeeds. -/
theorem exists_isTateTerminal (hϖ : Irreducible ϖ) (W : WeierstrassCurve R) (hΔ : W.Δ ≠ 0)
    [IsMinimal R (W.baseChange K)] :
    ∃ (C : VariableChange R) (s : ReductionSymbol), (C • W).IsTateTerminal ϖ s := by
  have key (x : R) : x ∈ IsLocalRing.maximalIdeal R ↔ ϖ ∣ x := by
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  -- Step 1: good reduction.
  by_cases h₀ : ϖ ∣ W.Δ
  swap
  · exact ⟨1, .I 0, by rwa [one_smul, isTateTerminal_I_zero]⟩
  -- Step 2: move the singular point of the reduction to the origin.
  obtain ⟨r, t, hrt⟩ := W.exists_map_residue_variableChange_isSingular_zero ((key _).2 h₀)
  set V := VariableChange.mk 1 r 0 t • W with hV
  obtain ⟨h₆, h₄, h₃⟩ := map_residue_isSingular_zero_iff V |>.1 hrt
  rw [key] at h₃ h₄ h₆
  have hVΔ : V.Δ = W.Δ := by simp [hV, variableChange_Δ]
  by_cases hb₂ : ϖ ∣ V.b₂
  · -- Additive reduction: Steps 3 to 10.
    have : IsMinimal R (V.baseChange K) := by
      rw [hV, baseChange, ← map_variableChange]
      exact isMinimal_baseChange_smul R (W.baseChange K) _
    obtain ⟨C, s, h⟩ := exists_isTateTerminal_of_dvd_b₂ (K := K) hϖ V (hVΔ ▸ hΔ) hb₂ h₃ h₄ h₆
    exact ⟨C * VariableChange.mk 1 r 0 t, s, by rwa [mul_smul]⟩
  · -- Multiplicative reduction: the symbol is `Iₙ` with `n = v(Δ) ≥ 1`.
    obtain ⟨n, u, hu⟩ := eq_unit_mul_pow_irreducible hΔ hϖ
    cases n with
    | zero =>
      rw [pow_zero, mul_one] at hu
      exact absurd (isUnit_of_dvd_unit (hu ▸ h₀) u.isUnit) hϖ.not_isUnit
    | succ n =>
      refine ⟨VariableChange.mk 1 r 0 t, .I (n + 1), ?_⟩
      rw [isTateTerminal_I_add_one, hVΔ, hu]
      refine ⟨h₃, h₄, h₆, hb₂, Dvd.intro_left _ rfl, fun h ↦ hϖ.not_isUnit ?_⟩
      rw [pow_succ, mul_comm, mul_dvd_mul_iff_right (pow_ne_zero _ hϖ.ne_zero)] at h
      exact isUnit_of_dvd_unit h u.isUnit

end DiscreteValuationRing

end WeierstrassCurve

end
