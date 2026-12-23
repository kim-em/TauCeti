/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import scripts.DocRoles

set_option doc.verso true

/-!
# A separable isogeny is unramified

A separable isogeny $`\varphi : W_1 \to W_2` of elliptic curves makes $`F(W_1)` a finite separable
extension of the pulled-back function field $`F(W_2)`, and both fields have genus one. The Hurwitz
genus formula

$`2g_1 - 2 = n \cdot (2g_2 - 2) + \deg \operatorname{Diff}(F(W_1)/F(W_2))`

therefore reads $`0 = 0 + \deg \operatorname{Diff}`. The different divisor is effective, so a
vanishing degree forces it to vanish, and a vanishing different exponent forces the ramification
index to be $`1`: *every* place of $`F(W_1)` is unramified over $`F(W_2)`, with no exceptional
locus.

Ramification is what separates the fundamental identity
$`\sum_{P' \mid P} e(P' \mid P) \cdot f(P' \mid P) = \deg \varphi` from a count of the fibre of
$`P`. With $`e \equiv 1` the identity becomes $`\sum_{P' \mid P} f(P' \mid P) = \deg \varphi` at
every place. Over a separably closed field of constants, the vanishing different also makes each
relative residue extension separable, hence trivial, so $`P` has exactly $`\deg \varphi` places
above it.

## Main results

* {forward}`TauCeti.Isogeny.different_eq_zero`: the different divisor of a separable isogeny
  vanishes.
* {forward}`TauCeti.Isogeny.ramificationIdx_eq_one`: *a separable isogeny is unramified* —
  $`e(P' \mid P) = 1` at every place $`P'` of $`F(W_1)`.
* {forward}`TauCeti.Isogeny.sum_relativeDegree_eq_degree`: the fundamental identity with the
  ramification indices removed, $`\sum_{P' \mid P} f(P' \mid P) = \deg \varphi`.
* {forward}`TauCeti.Isogeny.isSplitCompletely` and
  {forward}`TauCeti.Isogeny.ncard_setOf_restrict_eq_degree`: over a separably closed field of
  constants every place splits completely, so it has exactly $`\deg \varphi` places above it.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.5.9 and III.4.10.
* {cite "stichtenoth2009"}[H. Stichtenoth, _Algebraic Function Fields and Codes_], Theorem 3.1.11,
  Remark 3.4.4 and Theorem 3.4.13.
-/

public section

namespace TauCeti

namespace Isogeny

open AlgebraicGeometry WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂) [Algebra W₂.FunctionField W₁.FunctionField]
  (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)
  [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]

/-- *The different divisor of a separable isogeny vanishes.* -/
theorem different_eq_zero :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    haveI := φ.isSeparable_functionField h
    Divisor.different F W₁.FunctionField W₂.isFunctionField = 0 := by
  have := φ.isElliptic
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  have hzero : Divisor.degree (Divisor.different F W₁.FunctionField W₂.isFunctionField) = 0 := by
    have hg := hurwitz_genus_formula_geometricDegree (k := F) (k' := F)
      W₂.isFunctionField W₁.isFunctionField (isIntegrallyClosedIn_functionField W₂)
      (isIntegrallyClosedIn_functionField W₁)
    rw [genus_functionField, genus_functionField] at hg
    norm_num at hg
    omega
  exact (Divisor.eq_of_le_of_degree_eq W₁.isFunctionField
    (Divisor.different_nonneg F W₁.FunctionField W₂.isFunctionField)
    (by rw [map_zero, hzero])).symm

include φ h in
/-- *A separable isogeny is unramified*: every place of $`F(W_1)` has ramification index $`1` over
the place of $`F(W_2)` below it (Silverman III.4.10(c)). -/
theorem ramificationIdx_eq_one (P' : Place F W₁.FunctionField) :
    Place.ramificationIdx W₂.FunctionField P' = 1 := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  have hd := (Divisor.different_eq_zero_iff F W₁.FunctionField W₂.isFunctionField).mp
    (different_eq_zero φ h) P'
  have hle := Place.ramificationIdx_le_differentExponent_add_one F W₂.FunctionField P'
  have hpos := Place.ramificationIdx_pos W₂.FunctionField P'
  omega

/-- *The fundamental identity for a separable isogeny*: the relative degrees of the places above a
place {lean}`P` of $`F(W_2)` sum to $`\deg \varphi`, the ramification indices of
$`\sum e \cdot f = \deg \varphi` having all been removed by {name}`ramificationIdx_eq_one`.

The fibre of {lean}`P` is its finite set of places, {name}`TauCeti.Place.finite_setOf_restrict_eq`.
-/
theorem sum_relativeDegree_eq_degree (P : Place F W₂.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := F) (F' := W₁.FunctionField) F
      W₂.FunctionField P).toFinset, Place.relativeDegree F W₂.FunctionField P' = φ.degree := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  rw [φ.degree_eq_finrank h,
    ← Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable F W₂.FunctionField P
      fun P' ↦ (Place.finite_setOf_restrict_eq (k' := F) (F' := W₁.FunctionField) F
        W₂.FunctionField P).mem_toFinset]
  exact Finset.sum_congr rfl fun P' _ ↦ by rw [ramificationIdx_eq_one φ h P', one_mul]

include φ h in
/-- *Over a separably closed field of constants every place splits completely in a separable
isogeny* (Silverman III.4.10(a) in its place-theoretic form). -/
theorem isSplitCompletely [IsSepClosed F] (P : Place F W₂.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    P.IsSplitCompletely (k' := F) (F' := W₁.FunctionField) := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  have := φ.isSeparable_functionField h
  rw [Place.isSplitCompletely_iff_forall_ramificationIdx_eq_one_and_relativeDegree_eq_one]
  intro P' _
  have hd := (Divisor.different_eq_zero_iff F W₁.FunctionField W₂.isFunctionField).mp
    (different_eq_zero φ h) P'
  have := (P'.restrict F W₂.FunctionField).finiteDimensional_residueField W₂.isFunctionField
  let _ : IsSepClosed (P'.restrict F W₂.FunctionField).ResidueField :=
    Algebra.IsAlgebraic.isSepClosed (F := F)
      (E := (P'.restrict F W₂.FunctionField).ResidueField)
  exact ⟨ramificationIdx_eq_one φ h P',
    P'.relativeDegree_eq_one_of_isSepClosed_of_differentExponent_eq_zero F
      W₂.FunctionField hd⟩

/-- *A separable isogeny over a separably closed field of constants has exactly $`\deg \varphi`
places above every place*, the count form of {name}`Isogeny.isSplitCompletely` read against the
degree of the isogeny rather than against the degree of the field extension. -/
theorem ncard_setOf_restrict_eq_degree [IsSepClosed F] (P : Place F W₂.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    {P' : Place F W₁.FunctionField | P'.restrict F W₂.FunctionField = P}.ncard = φ.degree := by
  have := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  have := φ.finiteDimensional_functionField h
  rw [φ.degree_eq_finrank h, ← Place.isSplitCompletely_def]
  exact isSplitCompletely φ h P

end Isogeny

end TauCeti
