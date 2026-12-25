/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Matched determinant polynomials

Let $`R` be a commutative ring and consider polynomials in a family of variable matrices
$`X_{\tau} = (X (\tau, r, c))`, indexed by $`\tau : \Phi`, with rows $`N` and columns $`L`. For row
and column maps $`j : m \oplus l \to N` and $`f : p \oplus l \to L`, and $`p \times m` matrices
$`\eta \tau k` over $`R` with $`k : \iota \tau`, the *matched polynomial* is
$`\prod_{\tau} \det(y^-_{\tau})^{\operatorname{card}(\iota(\tau)) + \operatorname{card} N - 2 \cdot \operatorname{card} l} \cdot \prod_{\tau} \prod_{k} \det(\eta(\tau, k) \cdot y_{\tau})`,
where $`y^-_{\tau}` is the $`l \times l` minor of $`X_{\tau}` in the rows
$`j \circ \operatorname{inr}` and columns $`f \circ \operatorname{inr}`, and $`y_{\tau}` is the
$`m \times p` block of $`X_{\tau}` in the rows $`j \circ \operatorname{inl}` and columns
$`f \circ \operatorname{inl}`. The subtraction in the exponent is truncated; it is exact when
$`2 \cdot \operatorname{card} l \le \operatorname{card} N`.

This is the determinant data matched with
{name (scope := "TauCeti.LinearAlgebra.Matrix.MvPolynomial.StackedDet")}`TauCeti.stackedDetProd` on
the other side of an exchange identity between products of determinants.

## Main definitions and results

* {forward}`TauCeti.variableMinor`: the minor {name}`Matrix.mvPolynomialMinor` renamed into the
  block $`X_{\tau}`.
* {forward}`TauCeti.variableMinor_ne_zero`: over a nontrivial ring, a minor with injective row and
  column maps is nonzero.
* {forward}`TauCeti.matchedPoly`: the matched determinant polynomial.
* {forward}`TauCeti.map_variableMinor`, {forward}`TauCeti.aeval_variableMinor`,
  {forward}`TauCeti.map_matchedPoly`, {forward}`TauCeti.aeval_matchedPoly`: coefficient maps and
  evaluation.
* {forward}`TauCeti.matchedPoly_smul`: scaling every $`\eta \tau k` by $`w` multiplies
  {forward (full := TauCeti.matchedPoly)}`matchedPoly` by
  $`\prod_{\tau} (w^{\operatorname{card} p})^{\operatorname{card}(\iota(\tau))}`.

## Attribution

Adapted from [New.Rows.variableMinor][MatrixPolynomials-40] (here
{forward}`TauCeti.variableMinor`), [New.Rows.variableMinor\_ne\_zero][MatrixPolynomials-47] (here
{forward}`TauCeti.variableMinor_ne_zero`) in
[grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean][MatrixPolynomials],
[New.pairedDetProd][GramMatrix-713] in [grh/src/Lib/GLn/SchurModule/GramMatrix.lean][GramMatrix],
and [New.Rows.matchedPoly][ExplicitMatching-136] (here {forward}`TauCeti.matchedPoly`),
[New.Rows.matchedPoly\_smul][ExplicitMatching-145] (here {forward}`TauCeti.matchedPoly_smul`) in
[grh/src/New/Determinant/Exchange/ExplicitMatching.lean][ExplicitMatching] of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at
revision [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026
Anthropic, PBC).

[MatrixPolynomials]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean
[GramMatrix]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/GramMatrix.lean
[ExplicitMatching]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/ExplicitMatching.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[MatrixPolynomials-40]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean#L40
[MatrixPolynomials-47]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean#L47
[GramMatrix-713]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/GramMatrix.lean#L713
[ExplicitMatching-136]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/ExplicitMatching.lean#L136
[ExplicitMatching-145]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/ExplicitMatching.lean#L145
-/

public section

open MvPolynomial Matrix Finset Fintype Sum

namespace TauCeti

variable {R Φ N L l m p : Type*} [CommRing R]

/-- The minor $`\det(X(\tau, i(a), i'(b)))` of the variable matrix in block {lean}`τ` in the rows
{lean}`i` and columns {lean}`i'`: the generic minor {lean}`Matrix.mvPolynomialMinor R i i'` renamed
into block {lean}`τ`. -/
noncomputable def variableMinor [Fintype l] [DecidableEq l] (τ : Φ) (i : l → N) (i' : l → L) :
    MvPolynomial (Φ × N × L) R :=
  rename (Prod.mk τ) (mvPolynomialMinor R i i')

/-- Unfolding lemma for {name}`TauCeti.variableMinor`. -/
theorem variableMinor_def [Fintype l] [DecidableEq l] (τ : Φ) (i : l → N) (i' : l → L) :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) =
      rename (Prod.mk τ) (mvPolynomialMinor R i i') := (rfl)

/-- Over a nontrivial ring, a minor of the variable matrix with injective row map {lean}`i` and
injective column map {lean}`i'` is a nonzero polynomial. -/
theorem variableMinor_ne_zero [Nontrivial R] [Fintype l] [DecidableEq l] (τ : Φ) {i : l → N}
    {i' : l → L} (hi : i.Injective) (hi' : i'.Injective) :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) ≠ 0 := by
  rw [variableMinor_def, map_ne_zero_iff _ (rename_injective _ (Prod.mk_right_injective τ))]
  exact mvPolynomialMinor_ne_zero hi hi'

/-- Mapping coefficients of {name}`variableMinor` applied to {lean}`τ`, {lean}`i` and {lean}`i'`
along {lean}`φ` gives the same minor over {lean}`S`. -/
@[simp]
theorem map_variableMinor [Fintype l] [DecidableEq l] {S : Type*} [CommRing S] (φ : R →+* S)
    (τ : Φ) (i : l → N) (i' : l → L) :
    MvPolynomial.map φ (variableMinor τ i i') = variableMinor τ i i' := by
  rw [variableMinor_def, variableMinor_def, map_rename, map_mvPolynomialMinor]

/-- Evaluating {name}`variableMinor` applied to {lean}`τ`, {lean}`i` and {lean}`i'` at a family of
matrices {lean}`Y` over an {lean}`R`-algebra {lean}`S` gives the minor of {lean}`Y τ` in the rows
{lean}`i` and the columns {lean}`i'`. -/
theorem aeval_variableMinor [Fintype l] [DecidableEq l] {S : Type*} [CommRing S] [Algebra R S]
    (τ : Φ) (i : l → N) (i' : l → L) (Y : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2)
      (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) =
      ((Y τ).submatrix i i').det := by
  rw [variableMinor_def, aeval_rename]
  exact aeval_mvPolynomialMinor R (Y τ) i i'

section Matched

variable [Fintype N] [Fintype l] [DecidableEq l] [Fintype m] [Fintype p] [DecidableEq p]
  [Fintype Φ] {ι : Φ → Type*} [∀ τ, Fintype (ι τ)] (j : m ⊕ l → N) (f : p ⊕ l → L)
  (η : (τ : Φ) → ι τ → Matrix p m R)

/-- The matched polynomial
$`\prod_{\tau} \det(y^-_{\tau})^{\operatorname{card}(\iota(\tau)) + \operatorname{card} N - 2 \cdot \operatorname{card} l} \cdot \prod_{\tau} \prod_{k} \det(\eta(\tau, k) \cdot y_{\tau})`,
where $`y^-_{\tau}` is the minor of the variable matrix in block $`\tau` in the rows {lean}`j ∘ inr`
and columns {lean}`f ∘ inr`, and $`y_{\tau}` is its $`m \times p` block in the rows {lean}`j ∘ inl`
and columns {lean}`f ∘ inl`. The subtraction in the exponent is truncated; it is exact when
{lean}`2 * card l ≤ card N`. -/
noncomputable def matchedPoly : MvPolynomial (Φ × N × L) R :=
  (∏ τ : Φ, variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card N - 2 * card l)) *
    ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det

/-- Unfolding lemma for {name}`TauCeti.matchedPoly`. -/
theorem matchedPoly_def :
    matchedPoly j f η =
      (∏ τ : Φ, variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card N - 2 * card l)) *
        ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det :=
  (rfl)

/-- Mapping coefficients of {lean}`matchedPoly j f η` along a ring homomorphism {lean}`φ` maps each
matrix $`\eta \tau k` entrywise by {lean}`φ`. -/
@[simp]
theorem map_matchedPoly {S : Type*} [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (matchedPoly j f η) = matchedPoly j f fun τ k ↦ (η τ k).map φ := by
  have hX (τ : Φ) : (of fun a b ↦ (X (τ, j (inl a), f (inl b)) : MvPolynomial _ R)).map
      (MvPolynomial.map φ) = of fun a b ↦ X (τ, j (inl a), f (inl b)) := by ext; simp
  simp only [matchedPoly_def, map_mul, map_prod, map_pow, map_variableMinor, RingHom.map_det,
    RingHom.mapMatrix_apply, Matrix.map_mul, hX, Matrix.map_map, Function.comp_def, map_C]

/-- Evaluating {lean}`matchedPoly j f η` at a family of matrices {lean}`Y` over an {lean}`R`-algebra
{lean}`S` replaces each variable matrix $`X_{\tau}` by $`Y \tau`. -/
theorem aeval_matchedPoly {S : Type*} [CommRing S] [Algebra R S] (Y : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2) (matchedPoly j f η) =
      (∏ τ : Φ, ((Y τ).submatrix (j ∘ inr) (f ∘ inr)).det ^ (card (ι τ) + card N - 2 * card l)) *
        ∏ τ : Φ, ∏ k : ι τ,
          ((η τ k).map (algebraMap R S) * (Y τ).submatrix (j ∘ inl) (f ∘ inl)).det := by
  have hX (τ : Φ) : (of fun a b ↦ (X (τ, j (inl a), f (inl b)) : MvPolynomial _ R)).map
      (aeval fun v ↦ Y v.1 v.2.1 v.2.2) = (Y τ).submatrix (j ∘ inl) (f ∘ inl) := by ext; simp
  simp only [matchedPoly_def, map_mul, map_prod, map_pow, aeval_variableMinor, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_mul, hX, Matrix.map_map, Function.comp_def, aeval_C]

/-- Scaling every matrix $`\eta \tau k` by {lean}`w` multiplies {lean}`matchedPoly j f η` by
{lean}`∏ τ, (w ^ card p) ^ card (ι τ)`, as each factor depending on {lean}`η` is a $`p \times p`
determinant. -/
theorem matchedPoly_smul (w : R) :
    matchedPoly j f (fun τ k ↦ w • η τ k) =
      (∏ τ : Φ, (w ^ card p) ^ card (ι τ)) • matchedPoly j f η := by
  simp only [matchedPoly_def, smul_eq_C_mul, map_prod, map_pow, smul_eq_mul, C_mul, implies_true,
    Matrix.map_smul, smul_mul, det_smul_of_tower, prod_mul_distrib, prod_const, card_univ]
  ring

end Matched

end TauCeti
