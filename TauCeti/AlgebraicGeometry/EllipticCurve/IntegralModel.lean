/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Field
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of variables between integral models

A change of variables $`D`, a {name}`WeierstrassCurve.VariableChange` over $`K`, carrying one
integral Weierstrass model to another need not be integral itself: its scaling factor
{name}`WeierstrassCurve.VariableChange.u` of $`D` is a unit of $`K`, and
{name}`WeierstrassCurve.VariableChange.r` of $`D`, {name}`WeierstrassCurve.VariableChange.s` of
$`D`, {name}`WeierstrassCurve.VariableChange.t` of $`D` are elements of $`K`. This file shows that
when $`R` is integrally closed in $`K`, as soon as {name}`WeierstrassCurve.VariableChange.u` of $`D`
lies in $`R` so do {name}`WeierstrassCurve.VariableChange.r` of $`D`,
{name}`WeierstrassCurve.VariableChange.s` of $`D` and {name}`WeierstrassCurve.VariableChange.t` of
$`D`, and hence that when {name}`WeierstrassCurve.VariableChange.u` of $`D` comes from a unit of
$`R`, $`D` is the base change of a {name}`WeierstrassCurve.VariableChange` over $`R`. Further facts
about integral models sit beside it: over a domain with fraction field $`K` every equation has an
integral model, obtained by clearing a common denominator of the coefficients; a change of variables
whose $`u^{-1}`, $`r`, $`s` and $`t` lie in $`R` preserves integrality, and one defined over $`R`
acts on the integral model; integrality is inherited by a larger ring of a tower; and when
$`R \to K` is injective the integral model is unique, and it commutes with base change along a map
$`R \to S` compatible with $`K \to L`.

## Main results

* {forward}`WeierstrassCurve.VariableChange.isInteger_r_s_t_of_smul_eq`: for $`R` integrally closed
  in $`K`, if $`D \cdot W_1 = W_2` with $`W_1` and $`W_2` integral over $`R` and
  {name}`WeierstrassCurve.VariableChange.u` of $`D` lying in $`R`, then
  {name}`WeierstrassCurve.VariableChange.r` of $`D`, {name}`WeierstrassCurve.VariableChange.s` of
  $`D` and {name}`WeierstrassCurve.VariableChange.t` of $`D` lie in $`R` (Silverman VII.1.3(d)).
* {forward}`WeierstrassCurve.VariableChange.exists_baseChange_eq_of_smul_eq`: for $`R` integrally
  closed in $`K` ({name}`IsIntegrallyClosedIn`), if $`D \cdot W_1 = W_2` with $`W_1` and $`W_2`
  integral over $`R` and {name}`WeierstrassCurve.VariableChange.u` of $`D` the image of a unit of
  $`R`, then $`D` equal to the base change ({name}`WeierstrassCurve.VariableChange.baseChange`) of
  $`C_0` to $`K` for some $`C_0`, a {name}`WeierstrassCurve.VariableChange` over $`R`.
* {forward}`WeierstrassCurve.exists_smul_isIntegral`: every equation over $`K` has an integral model
  over a ring $`R` with fraction field $`K`.
* {forward}`WeierstrassCurve.isIntegral_smul_of_exists_lift`: a change of variables whose $`u^{-1}`,
  $`r`, $`s` and $`t` lie in $`R` preserves integrality.
* {forward}`WeierstrassCurve.isIntegral_baseChange_smul`,
  {forward}`WeierstrassCurve.isIntegral_baseChange_smul_iff` and
  {forward}`WeierstrassCurve.integralModel_baseChange_smul`: a change of variables defined over $`R`
  preserves integrality in both directions, and acts on the integral model.
* {forward}`WeierstrassCurve.IsIntegral.of_isScalarTower`: integrality passes to a larger ring of
  the tower.
* {forward}`WeierstrassCurve.integralModel_eq_of_baseChange_eq`: the integral model is the equation
  over $`R` with the given base change.
* {forward}`WeierstrassCurve.isIntegral_baseChange_of_isScalarTower` and
  {forward}`WeierstrassCurve.integralModel_baseChange_eq_map`: an equation over the bottom ring of a
  tower is integral over the intermediate ring, where its integral model is the mapped equation.
* {forward}`WeierstrassCurve.integralModel_baseChange_self`: the integral model of the base change
  of an equation over $`R` is that equation.
* {forward}`WeierstrassCurve.IsIntegral.baseChange` and
  {forward}`WeierstrassCurve.integralModel_baseChange`: integrality is preserved by base change
  along a map $`R \to S` compatible with $`K \to L`, and the integral model of the base change is
  the image of the integral model.

The integral-closedness hypothesis is what the proof actually consumes. A discrete valuation ring
with its fraction field is the intended application and satisfies it through
{name}`isIntegrallyClosed_iff_isIntegrallyClosedIn`, but no valuation is used anywhere below.

## How it is proved

Each of $`r`, $`s`, $`t` is exhibited as a root of an explicit *monic* polynomial over $`R`, built
from the change-of-variables formulas for the invariants, and $`R` is integrally closed:

* $`r` from the $`b_6`- and $`b_8`-relations, as a root of a quartic. The two are combined as
  $`(b_8\text{-relation}) - r \cdot (b_6\text{-relation})`: that cancels the $`r^3 \cdot b_2` terms
  and turns $`3r^4 - 4r^4` into $`-r^4`, leaving $`b_8 + 2r \cdot b_6 + r^2 \cdot b_4 - r^4`. The
  $`r^4` term does not cancel and must not — it is the quartic's leading term;
* $`s` from the $`a_2`-relation, as a root of a quadratic, once $`r` is known to lie in $`R`;
* $`t` from the $`a_6`-relation, likewise a quadratic, once $`r` is known.

## Provenance

The descent is ported from FLT, https://github.com/ImperialCollegeLondon/FLT @
[bc2fe8ff7396469a16c2a6d51d6117f5825d93a0][FLT-bc2fe8f] (Apache-2.0), file
[FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean][Reduction], declaration the source's
descent lemma for changes of variables between integral models, by Kevin Buzzard;
{forward (full := WeierstrassCurve.exists_smul_isIntegral)}`exists_smul_isIntegral`,
{forward (full := WeierstrassCurve.isIntegral_smul_of_exists_lift)}`isIntegral_smul_of_exists_lift`,
{forward (full := WeierstrassCurve.IsIntegral.of_isScalarTower)}`IsIntegral.of_isScalarTower` and
the base-change lemmas are not from that source. The source commit is FLT PR #1088, "Quadratic twist
to split multiplicative reduction". The mathematics is unchanged: the same three polynomials, the
same {tactic}`linear_combination` certificates. Three hypotheses are weakened relative to the
source, which states the descent for a discrete valuation ring and a unit scaling factor: the
integrality certificates need only an {name}`Algebra` structure of $`R` on $`K` and a scaling factor
in $`R`, and the assembly needs only {name}`IsIntegrallyClosedIn` for $`R` in $`K`.

[FLT-bc2fe8f]: https://github.com/ImperialCollegeLondon/FLT/tree/bc2fe8ff7396469a16c2a6d51d6117f5825d93a0
[Reduction]: https://github.com/ImperialCollegeLondon/FLT/blob/bc2fe8ff7396469a16c2a6d51d6117f5825d93a0/FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean
-/

public section

namespace WeierstrassCurve

namespace VariableChange

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-! ### The three integrality certificates

These need nothing of $`R` beyond its algebra structure on $`K`: each exhibits a monic polynomial
over $`R` killing the coordinate. Integral closedness enters only in the assembly below, which is
where the roots are pulled back into $`R`. -/

/-- *{name}`r` is integral*: it is a root of the monic quartic obtained from the {name}`b₆`- and
{name}`b₈`-relations as $`(b_8\text{-relation}) - r \cdot (b_6\text{-relation})`. -/
private theorem isIntegral_r_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) : _root_.IsIntegral R D.r := by
  have hb₆ : (↑D.u : K) ^ 6 * W₂.b₆
      = W₁.b₆ + 2 * D.r * W₁.b₄ + D.r ^ 2 * W₁.b₂ + 4 * D.r ^ 3 := by
    rw [← hD, variableChange_b₆]
    simp only [Units.val_inv_eq_inv_val]
    field
  have hb₈ : (↑D.u : K) ^ 8 * W₂.b₈
      = W₁.b₈ + 3 * D.r * W₁.b₆ + 3 * D.r ^ 2 * W₁.b₄ + D.r ^ 3 * W₁.b₂ + 3 * D.r ^ 4 := by
    rw [← hD, variableChange_b₈]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine ⟨.X ^ 4 + (.C (-(W₁.integralModel R).b₄) * .X ^ 2
      + .C (-(2 * (W₁.integralModel R).b₆) - u₀ ^ 6 * (W₂.integralModel R).b₆) * .X
      + .C (u₀ ^ 8 * (W₂.integralModel R).b₈ - (W₁.integralModel R).b₈)),
    Polynomial.monic_X_pow_add (by compute_degree!), ?_⟩
  rw [← Polynomial.aeval_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C]
  rw [integralModel_b₄_eq R W₁, integralModel_b₆_eq R W₁, integralModel_b₈_eq R W₁,
    integralModel_b₆_eq R W₂, integralModel_b₈_eq R W₂, hau]
  linear_combination hb₈ - D.r * hb₆

/-- *{name}`s` is integral*, given an integral representative {lean}`rR` of {name}`r`: it is a root
of the monic quadratic coming from the {name}`a₂`-relation. -/
private theorem isIntegral_s_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) (rR : R) (hrR : algebraMap R K rR = D.r) :
    _root_.IsIntegral R D.s := by
  have ha₂ : (↑D.u : K) ^ 2 * W₂.a₂ = W₁.a₂ - D.s * W₁.a₁ + 3 * D.r - D.s ^ 2 := by
    rw [← hD, variableChange_a₂]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine IsIntegral.of_sq_add_mul_add_eq_zero (b := algebraMap R K (W₁.integralModel R).a₁)
    (c := algebraMap R K (u₀ ^ 2 * (W₂.integralModel R).a₂
      - (W₁.integralModel R).a₂ - 3 * rR)) isIntegral_algebraMap isIntegral_algebraMap (.all _ _) ?_
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  rw [integralModel_a₁_eq R W₁, integralModel_a₂_eq R W₁, integralModel_a₂_eq R W₂, hau, hrR]
  linear_combination ha₂

/-- *{name}`t` is integral*, given an integral representative {lean}`rR` of {name}`r`: it is a root
of the monic quadratic coming from the {name}`a₆`-relation. -/
private theorem isIntegral_t_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) (rR : R) (hrR : algebraMap R K rR = D.r) :
    _root_.IsIntegral R D.t := by
  have ha₆ : (↑D.u : K) ^ 6 * W₂.a₆ = W₁.a₆ + D.r * W₁.a₄ + D.r ^ 2 * W₁.a₂ + D.r ^ 3
      - D.t * W₁.a₃ - D.t ^ 2 - D.r * D.t * W₁.a₁ := by
    rw [← hD, variableChange_a₆]
    simp only [Units.val_inv_eq_inv_val]
    field
  -- The constant term is `u₀⁶ · a₆(W₂)` MINUS the bracketed `r`-polynomial in `W₁`'s invariants;
  -- written as a subtraction so the sign of the `a₆(W₂)` term cannot be misread across the wrap.
  refine IsIntegral.of_sq_add_mul_add_eq_zero
    (b := algebraMap R K ((W₁.integralModel R).a₃ + rR * (W₁.integralModel R).a₁))
    (c := algebraMap R K (u₀ ^ 6 * (W₂.integralModel R).a₆
      - ((W₁.integralModel R).a₆ + rR * (W₁.integralModel R).a₄
        + rR ^ 2 * (W₁.integralModel R).a₂ + rR ^ 3)))
    isIntegral_algebraMap isIntegral_algebraMap (.all _ _) ?_
  simp only [map_add, map_sub, map_mul, map_pow]
  rw [integralModel_a₁_eq R W₁, integralModel_a₂_eq R W₁, integralModel_a₃_eq R W₁,
    integralModel_a₄_eq R W₁, integralModel_a₆_eq R W₁, integralModel_a₆_eq R W₂, hau, hrR]
  linear_combination ha₆

/-! ### Assembly

Pulling the three roots back into $`R` is exactly {name}`IsIntegrallyClosedIn` for $`R` in $`K`, and
that is the only hypothesis this section adds. A discrete valuation ring together with its fraction
field is the intended way to obtain it — see {name}`isIntegrallyClosed_iff_isIntegrallyClosedIn` —
but nothing here requires a valuation, and $`K` need not be a fraction field. -/

section Descent

variable [IsIntegrallyClosedIn R K]

/-- *A change of variables between two integral models has integral translation parameters as soon
as its scaling factor lies in {lean}`R`* (Silverman, _AEC_, Proposition VII.1.3(d)). {lean}`R` is
assumed integrally closed in {lean}`K`, {lean}`W₁` and {lean}`W₂` integral over {lean}`R`, and
{lean}`D.u` the image of $`u_0 : R`, which need not be a unit: this is the case of a change of
variables carrying an integral model to a minimal one, whose scaling factor has the valuation of the
obstruction to minimality. -/
theorem isInteger_r_s_t_of_smul_eq {W₁ W₂ : WeierstrassCurve K}
    [IsIntegral R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) :
    IsLocalization.IsInteger R D.r ∧ IsLocalization.IsInteger R D.s ∧
      IsLocalization.IsInteger R D.t := by
  obtain ⟨rR, hrR⟩ :=
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_r_of_smul_eq R D hD u₀ hau)
  exact ⟨⟨rR, hrR⟩,
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_s_of_smul_eq R D hD u₀ hau rR hrR),
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_t_of_smul_eq R D hD u₀ hau rR hrR)⟩

/-- *A change of variables between two integral models whose scaling factor is a unit of {lean}`R`
is the base change of a change of variables over {lean}`R`.* {lean}`R` is assumed integrally closed
in {lean}`K`; {lean}`W₁` and {lean}`W₂` integral over {lean}`R`; and {lean}`D.u` the image of
$`u_0 : R^x`. The witness has that same {lean}`u₀` as its scaling factor. -/
theorem exists_baseChange_eq_of_smul_eq {W₁ W₂ : WeierstrassCurve K}
    [IsIntegral R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : Rˣ)
    (hau : algebraMap R K ↑u₀ = ↑D.u) : ∃ C₀ : VariableChange R, C₀.baseChange K = D := by
  obtain ⟨⟨rR, hrR⟩, ⟨sR, hsR⟩, ⟨tR, htR⟩⟩ := isInteger_r_s_t_of_smul_eq R D hD (↑u₀) hau
  exact ⟨⟨u₀, rR, sR, tR⟩, VariableChange.ext (Units.ext hau) hrR hsR htR⟩

end Descent

end VariableChange

/-- *Every Weierstrass equation over the fraction field of a ring {lean}`R` has an integral model
over {lean}`R`.* This supplies an integral equation for arguments that compare field-valued curve
invariants with ideals of the base ring. -/
theorem exists_smul_isIntegral (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, IsIntegral R (C • W) := by
  let _ := (IsFractionRing.injective R K).isDomain
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  have hb₀ : algebraMap R K (b : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  -- One denominator suffices for every power: `bⁿ⁺¹ aᵢ = bⁿ · (b aᵢ)`.
  have key : ∀ (i : Fin 5) (n : ℕ), IsLocalization.IsInteger R
      (algebraMap R K (b : R) ^ (n + 1) * ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆] i) := by
    intro i n
    have hi := hb i
    rw [Algebra.smul_def] at hi
    rw [pow_succ, mul_assoc]
    exact IsLocalization.isInteger_mul ⟨(b : R) ^ n, by rw [map_pow]⟩ hi
  refine ⟨⟨(Units.mk0 _ hb₀)⁻¹, 0, 0, 0⟩, isIntegral_of_exists_lift R ?_ ?_ ?_ ?_ ?_⟩
  · simpa [IsLocalization.IsInteger, variableChange_a₁] using key 0 0
  · simpa [IsLocalization.IsInteger, variableChange_a₂] using key 1 1
  · simpa [IsLocalization.IsInteger, variableChange_a₃] using key 2 2
  · simpa [IsLocalization.IsInteger, variableChange_a₄] using key 3 3
  · simpa [IsLocalization.IsInteger, variableChange_a₆] using key 4 5

/-- *A change of variables whose $`u^{-1}`, $`r`, $`s` and $`t` lie in {lean}`R` preserves
integrality.* The scaling factor {lean}`C.u` itself need not lie in {lean}`R`, so {lean}`C` need not
be the base change of a {lean}`VariableChange R`: scaling by the inverse of a nonunit $`\pi` of
{lean}`R` multiplies $`a_i` by $`\pi^i` and the discriminant by $`\pi^{12}`, keeping an integral
equation integral but not minimal. -/
theorem isIntegral_smul_of_exists_lift {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] {W : WeierstrassCurve K} [IsIntegral R W] {C : VariableChange K}
    (hu : ∃ u : R, algebraMap R K u = ↑C.u⁻¹) (hr : ∃ r : R, algebraMap R K r = C.r)
    (hs : ∃ s : R, algebraMap R K s = C.s) (ht : ∃ t : R, algebraMap R K t = C.t) :
    IsIntegral R (C • W) := by
  obtain ⟨V, rfl⟩ := ‹IsIntegral R W›.integral
  obtain ⟨u, hu⟩ := hu
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  refine isIntegral_of_exists_lift R ⟨u * (V.a₁ + 2 * s), ?_⟩
    ⟨u ^ 2 * (V.a₂ - s * V.a₁ + 3 * r - s ^ 2), ?_⟩ ⟨u ^ 3 * (V.a₃ + r * V.a₁ + 2 * t), ?_⟩
    ⟨u ^ 4 * (V.a₄ - s * V.a₃ + 2 * r * V.a₂ - (t + r * s) * V.a₁ + 3 * r ^ 2 - 2 * s * t), ?_⟩
    ⟨u ^ 6 * (V.a₆ + r * V.a₄ + r ^ 2 * V.a₂ + r ^ 3 - t * V.a₃ - t ^ 2 - r * t * V.a₁), ?_⟩ <;>
  simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, baseChange, map_ofNat, hu, hr, hs, ht]

/-- Base change to {lean}`K` carries {lean}`C` applied to an integral model of {lean}`W` to
$`C \cdot W`. -/
private theorem baseChange_smul_integralModel (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange R) :
    (C • W.integralModel R)⁄K = C.baseChange K • W := by
  conv_rhs => rw [← baseChange_integralModel_eq R W]
  rw [baseChange, baseChange, VariableChange.baseChange, map_variableChange]

/-- *A change of variables defined over {lean}`R` preserves integrality*: an integral model of
$`C \cdot W` is {lean}`C` applied to an integral model of {lean}`W`. -/
instance isIntegral_baseChange_smul (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange R) :
    IsIntegral R (C.baseChange K • W) :=
  ⟨⟨C • W.integralModel R, (baseChange_smul_integralModel R W C).symm⟩⟩

/-- *Integrality is invariant under a change of variables defined over {lean}`R`*: such a change is
invertible over {lean}`R`, so $`C \cdot W` is integral exactly when {lean}`W` is. -/
@[simp]
theorem isIntegral_baseChange_smul_iff (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) (C : VariableChange R) :
    IsIntegral R (C.baseChange K • W) ↔ IsIntegral R W :=
  ⟨fun _ ↦ by
    -- `mapHom φ C` is `C.map φ` by definition, so Mathlib's `map_inv` for the bundled `mapHom`
    -- states the inverse of the base change in the `baseChange` spelling used here
    have hinv : C⁻¹.baseChange K = (C.baseChange K)⁻¹ :=
      map_inv (VariableChange.mapHom (algebraMap R K)) C
    have := isIntegral_baseChange_smul R (C.baseChange K • W) C⁻¹
    rwa [hinv, inv_smul_smul] at this,
   fun _ ↦ inferInstance⟩

/-- *The integral model of $`C \cdot W`, for a change of variables {lean}`C` defined over {lean}`R`,
is {lean}`C` applied to the integral model of {lean}`W`.* When $`R \to K` is injective an integral
model is unique, since base change to {lean}`K` is then injective on Weierstrass curves. -/
theorem integralModel_baseChange_smul (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (C : VariableChange R) : (C.baseChange K • W).integralModel R = C • W.integralModel R :=
  map_injective (FaithfulSMul.algebraMap_injective R K) <|
    (baseChange_integralModel_eq R _).trans (baseChange_smul_integralModel R W C).symm

/-- *An integral model stays integral over a larger ring of the tower.* If {lean}`W` has
coefficients in {lean}`R` and {lean}`R` maps to {lean}`S` compatibly with their maps to {lean}`K`,
then {lean}`W` has coefficients in {lean}`S`. In particular, global integrality over a Dedekind
domain gives integrality at each localisation. -/
theorem IsIntegral.of_isScalarTower {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R K] [Algebra R S] [Algebra S K] [IsScalarTower R S K] (W : WeierstrassCurve K)
    [IsIntegral R W] : IsIntegral S W :=
  ⟨(integralModel R W).map (algebraMap R S),
    (((integralModel R W).map_baseChange (Algebra.ofId S K)).trans
      (baseChange_integralModel_eq R W)).symm⟩

/-- *The integral model is determined by its base change.* When $`R \to K` is injective, an equation
over {lean}`R` whose base change to {lean}`K` is {lean}`W` is the integral model of {lean}`W`. -/
theorem integralModel_eq_of_baseChange_eq {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] {W : WeierstrassCurve K} [IsIntegral R W]
    {W₀ : WeierstrassCurve R} (h : W₀.baseChange K = W) : integralModel R W = W₀ :=
  map_injective (FaithfulSMul.algebraMap_injective R K)
    ((baseChange_integralModel_eq R W).trans h.symm)

/-- An equation over {lean}`R` has integral coefficients in every intermediate ring {lean}`S` of a
tower $`R \to S \to K`. -/
instance isIntegral_baseChange_of_isScalarTower {R S K : Type*} [CommRing R] [CommRing S]
    [Field K] [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    (W : WeierstrassCurve R) : IsIntegral S (W.baseChange K) :=
  ⟨W.map (algebraMap R S), (W.map_baseChange (Algebra.ofId S K)).symm⟩

/-- The integral model over {lean}`S` of an equation base changed from {lean}`R` is its image under
$`R \to S`. The map $`S \to K` is assumed injective, so the integral model is unique. -/
@[simp 900]
theorem integralModel_baseChange_eq_map {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K] [FaithfulSMul S K]
    (W : WeierstrassCurve R) :
    integralModel S (W.baseChange K) = W.map (algebraMap R S) :=
  integralModel_eq_of_baseChange_eq (W.map_baseChange (Algebra.ofId S K))

/-- *The integral model of the base change of an equation over {lean}`R` is that equation.* -/
@[simp]
theorem integralModel_baseChange_self {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
    [FaithfulSMul R K] (W : WeierstrassCurve R) :
    (W.baseChange K).integralModel R = W :=
  integralModel_eq_of_baseChange_eq rfl

section BaseChange

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Algebra R K] [Algebra R S]

/-- *Base change of an integral model.* If $`R \to S` is compatible with $`K \to L`, then mapping
the integral model of {lean}`W` to {lean}`S` and base changing to {lean}`L` gives the base change of
{lean}`W` to {lean}`L`. -/
theorem baseChange_map_integralModel [CommRing L] [Algebra S L] [Algebra K L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] :
    ((integralModel R W).map (algebraMap R S)).baseChange L = W.baseChange L := by
  conv_rhs => rw [← baseChange_integralModel_eq R W]
  rw [baseChange, baseChange, baseChange, map_map, map_map, hRS]

/-- *Integrality is preserved by base change.* If {lean}`W` has coefficients in {lean}`R` and
$`R \to S` is compatible with $`K \to L`, then the base change of {lean}`W` to {lean}`L` has
coefficients in {lean}`S`. -/
theorem IsIntegral.baseChange [Field L] [Algebra S L] [Algebra K L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.baseChange L) :=
  ⟨(integralModel R W).map (algebraMap R S), (baseChange_map_integralModel hRS W).symm⟩

/-- *The integral model of a base change is the image of the integral model.* -/
theorem integralModel_baseChange [Field L] [Algebra S L] [Algebra K L] [FaithfulSMul S L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] [IsIntegral S (W.baseChange L)] :
    integralModel S (W.baseChange L) = (integralModel R W).map (algebraMap R S) :=
  integralModel_eq_of_baseChange_eq (baseChange_map_integralModel hRS W)

end BaseChange

end WeierstrassCurve

end
