/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.BassTate
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# The simple Milnor transfer

Let $`F` be a field. By the Bass–Tate sequence ({name}`TauCeti.MilnorK.bassTateEquiv`), the residues
at the finite places of $`F(t)` give an onto map
$`\partial : K_{n+1}^M(F(t)) \to \bigoplus_{\pi} K_n^M(F[t]/(\pi))`, the sum over the monic
irreducible polynomials $`\pi`, whose kernel is the image of $`K_{n+1}^M(F)`. The residue at
infinity $`\partial_{\infty} : K_{n+1}^M(F(t)) \to K_n^M(F)`
({name}`TauCeti.MilnorK.ratFuncInftyResidue`) kills that image, so $`-\partial_{\infty}` factors
uniquely through $`\partial`: there is a unique additive map

$`N : \bigoplus_{\pi} K_n^M(F[t]/(\pi)) \to K_n^M(F)` with $`N \circ \partial = -\partial_{\infty}`

({forward}`TauCeti.MilnorK.ratFuncTransfer`, unique by
{forward}`TauCeti.MilnorK.ratFuncTransfer_unique`). Its component $`N_{\pi}` at $`\pi`
({forward}`TauCeti.MilnorK.ratFuncPlaceTransfer`) is the transfer from $`F[t]/(\pi)` to $`F`, and
$`N \circ \partial = -\partial_{\infty}` is Weil's formula
$`-\partial_{\infty}(y) = \sum_{\pi} N_{\pi}(\partial_{\pi}(y))`, a finite sum
({forward}`TauCeti.MilnorK.neg_ratFuncInftyResidue_eq_finsum`).

For a finite simple extension $`F(a) / F`, the *simple transfer*
$`N_{a/F} : K_n^M(F(a)) \to K_n^M(F)` ({forward}`TauCeti.MilnorK.simpleTransfer`) is $`N_{\pi}` for
the minimal polynomial $`\pi` of $`a`, read through $`F[t]/(\pi) \cong F(a)`. Concretely,
$`N_{a/F}(x) = -\partial_{\infty}(y)` for any $`y` whose residue is $`x` at $`\pi` and zero at the
other finite places ({forward}`TauCeti.MilnorK.coe_simpleTransfer_eq_neg_ratFuncInftyResidue`).

On the image of $`K_n^M(F)` the transfer is multiplication by the degree:
$`N_{\pi}(\operatorname{res}_{\pi}(x)) = \deg(\pi) x`, where $`\operatorname{res}_{\pi}(x)` is the
image of $`x` in $`K_n^M(F[t]/(\pi))`
({forward}`TauCeti.MilnorK.ratFuncPlaceTransfer_degreeMap_algebraMap`), so
$`N_{a/F}(\operatorname{res}(x)) = [F(a) : F] x`
({forward}`TauCeti.MilnorK.simpleTransfer_degreeMap_algebraMap`). Indeed $`y = x \{\pi\}` has
residue $`\operatorname{res}_{\pi}(x)` at $`\pi`, zero at the other finite places, and residue
$`x \cdot (-\deg \pi)` at infinity. Two special cases follow: in degree zero $`N_{a/F}` is
multiplication by $`[F(a) : F]` on $`K_0^M = \mathbb{Z}`
({forward}`TauCeti.MilnorK.simpleTransfer_degreeZeroEquiv`), and for $`a \in F`
$`N_{a/F}(\operatorname{res}(x)) = x`
({forward}`TauCeti.MilnorK.simpleTransfer_degreeMap_algebraMap_of_mem_bot`).

More generally the transfer is linear over $`K_*^M(F)`: the *projection formula*
$`N_{a/F}(\operatorname{res}(x) \cdot y) = x \cdot N_{a/F}(y)` holds for $`x \in K_i^M(F)` and
$`y \in K_j^M(F(a))` ({forward}`TauCeti.MilnorK.coe_simpleTransfer_map_algebraMap_mul`), and
likewise for each $`N_{\pi}`
({forward}`TauCeti.MilnorK.coe_ratFuncPlaceTransfer_map_algebraMap_mul`). If $`w` has residue $`y`
at $`\pi` and zero at the other finite places, then $`x w` has residue
$`\operatorname{res}_{\pi}(x) \cdot y` at $`\pi` and zero at the other finite places, since the
residues are linear over $`K_*^M(F)`, and its residue at infinity is $`x \partial_{\infty}(w)`.

## Main definitions

* {forward}`TauCeti.MilnorK.ratFuncTransfer` applied to $`F` and $`n`: the transfer
  $`N : \bigoplus_{\pi} K_n^M(F[t]/(\pi)) \to K_n^M(F)` with
  $`N \circ \partial = -\partial_{\infty}`.
* {forward}`TauCeti.MilnorK.ratFuncPlaceTransfer` applied to $`F`, $`n` and $`\pi`: its
  component $`N_{\pi} : K_n^M(F[t]/(\pi)) \to K_n^M(F)`.
* {forward}`TauCeti.MilnorK.minpolyPlace` applied to $`h`: the minimal polynomial of $`a`, as a
  monic irreducible polynomial.
* {forward}`TauCeti.MilnorK.simpleTransfer` applied to $`h` and $`n`: the simple transfer
  $`N_{a/F} : K_n^M(F(a)) \to K_n^M(F)` for $`a` integral over $`F`.

## Main results

* {forward}`TauCeti.MilnorK.coe_ratFuncTransfer_ratFuncTotalResidue`:
  $`N(\partial(y)) = -\partial_{\infty}(y)`.
* {forward}`TauCeti.MilnorK.ratFuncTransfer_unique`: $`N` is the only additive map with
  $`N \circ \partial = -\partial_{\infty}`.
* {forward}`TauCeti.MilnorK.ratFuncTransfer_of`, {forward}`TauCeti.MilnorK.simpleTransfer_apply`:
  $`N` is $`N_{\pi}` on the summand of $`\pi`, and $`N_{a/F}` is $`N_{\pi}` for the minimal
  polynomial $`\pi` of $`a`.
* {forward}`TauCeti.MilnorK.coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue`,
  {forward}`TauCeti.MilnorK.coe_simpleTransfer_eq_neg_ratFuncInftyResidue`:
  $`N_{\pi}(x) = -\partial_{\infty}(y)` for any $`y` with residue $`x` at $`\pi` and zero at the
  other finite places.
* {forward}`TauCeti.MilnorK.neg_ratFuncInftyResidue_eq_finsum`: Weil's formula
  $`-\partial_{\infty}(y) = \sum_{\pi} N_{\pi}(\partial_{\pi}(y))`, a sum with only finitely many
  nonzero terms
  ({forward}`TauCeti.MilnorK.hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue`).
* {forward}`TauCeti.MilnorK.ratFuncPlaceTransfer_degreeMap_algebraMap`,
  {forward}`TauCeti.MilnorK.simpleTransfer_degreeMap_algebraMap`:
  $`N_{\pi}(\operatorname{res}_{\pi}(x)) = \deg(\pi) x` and
  $`N_{a/F}(\operatorname{res}(x)) = [F(a) : F] x`.
* {forward}`TauCeti.MilnorK.ratFuncPlaceTransfer_eq_degreeMap_algHom`: at a place of degree one,
  $`N_{\pi}` is the map induced by the $`F`-algebra map $`F[t]/(\pi) \to F`.
* {forward}`TauCeti.MilnorK.ratFuncPlaceTransfer_degreeZeroEquiv`,
  {forward}`TauCeti.MilnorK.simpleTransfer_degreeZeroEquiv`: in degree zero $`N_{\pi}` and
  $`N_{a/F}` are multiplication by $`\deg(\pi)` and by $`[F(a) : F]`.
* {forward}`TauCeti.MilnorK.simpleTransfer_degreeMap_algebraMap_of_mem_bot`: for $`a \in F`,
  $`N_{a/F}(\operatorname{res}(x)) = x`.
* {forward}`TauCeti.MilnorK.coe_ratFuncPlaceTransfer_map_algebraMap_mul`,
  {forward}`TauCeti.MilnorK.coe_simpleTransfer_map_algebraMap_mul`: the projection formulas
  $`N_{\pi}(\operatorname{res}_{\pi}(x) \cdot y) = x \cdot N_{\pi}(y)` and
  $`N_{a/F}(\operatorname{res}(x) \cdot y) = x \cdot N_{a/F}(y)`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), §III.7.5: Definition 7.5, Weil's formula 7.5.1, the projection formula
  7.5.2 and Corollary 7.5.3.
* J. Milnor, _Algebraic K-theory and quadratic forms_, Invent. Math. 9 (1970), 318–344, §2.
-/

public section

open Polynomial
open scoped DirectSum IntermediateField

namespace TauCeti.MilnorK

variable {F : Type*} [Field F]

/-! ### The transfer at the finite places of $`F(t)` -/

variable (F) in
/-- *The transfer at the finite places of $`F(t)`*: the additive map
$`N : \bigoplus_{\pi} K_n^M(F[t]/(\pi)) \to K_n^M(F)`, the sum over the monic irreducible
polynomials $`\pi`, characterized by $`N(\partial(y)) = -\partial_{\infty}(y)` on $`K_{n+1}^M(F(t))`
({forward}`TauCeti.MilnorK.coe_ratFuncTransfer_ratFuncTotalResidue`,
{forward}`TauCeti.MilnorK.ratFuncTransfer_unique`), where $`\partial` collects the residues at the
finite places and $`\partial_{\infty}` is the residue at infinity. Its component at $`\pi` is the
transfer from $`F[t]/(\pi)`. -/
noncomputable def ratFuncTransfer (n : ℕ) :
    (⨁ π : {π : F[X] // π.Monic ∧ Irreducible π}, degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) →ₗ[ℤ]
      degree F n :=
  -((degreeRatFuncInftyResidue F n).comp
    ((bassTateEquiv F n).symm.toLinearMap.comp (LinearMap.inr ℤ _ _)))

/-- *The defining property of the transfer*: $`N(\partial(y)) = -\partial_{\infty}(y)` for
$`y \in K_{n+1}^M(F(t))`. -/
@[simp]
theorem coe_ratFuncTransfer_ratFuncTotalResidue {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    (ratFuncTransfer F n (ratFuncTotalResidue F n y) : MilnorK F) = -ratFuncInftyResidue F y := by
  -- `y` is the class with the same residues and specialization zero, plus a constant class.
  have hy : y = (bassTateEquiv F n).symm (0, ratFuncTotalResidue F n y) +
      degreeMap RatFunc.C (n + 1) (bassTateEquiv F n y).1 := by
    apply (bassTateEquiv F n).injective
    rw [map_add, LinearEquiv.apply_symm_apply, bassTateEquiv_degreeMap_ratFunc_C]
    ext : 1 <;> simp
  conv_rhs => rw [hy]
  simp [ratFuncTransfer, coe_degreeMap]

/-- *Uniqueness of the transfer*: an additive map $`N'` with
$`N'(\partial(y)) = -\partial_{\infty}(y)` for every $`y \in K_{n+1}^M(F(t))` is the transfer. -/
theorem ratFuncTransfer_unique {n : ℕ}
    (N : (⨁ π : {π : F[X] // π.Monic ∧ Irreducible π},
      degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) →ₗ[ℤ] degree F n)
    (hN : ∀ y : degree (RatFunc F) (n + 1),
      (N (ratFuncTotalResidue F n y) : MilnorK F) = -ratFuncInftyResidue F y) :
    N = ratFuncTransfer F n := by
  ext w : 1
  obtain ⟨y, rfl⟩ := ratFuncTotalResidue_surjective n w
  exact Subtype.ext ((hN y).trans (coe_ratFuncTransfer_ratFuncTotalResidue y).symm)

variable (F) in
open scoped Classical in
/-- *The transfer at a finite place* $`N_{\pi} : K_n^M(F[t]/(\pi)) \to K_n^M(F)` of $`F(t)`, for a
monic irreducible polynomial {lean}`π`: the component at {lean}`π` of
{name}`TauCeti.MilnorK.ratFuncTransfer`. It is characterized by
$`N_{\pi}(x) = -\partial_{\infty}(y)` for any $`y` whose residue is $`x` at {lean}`π` and zero at
the other finite places
({forward}`TauCeti.MilnorK.coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue`). -/
noncomputable def ratFuncPlaceTransfer (n : ℕ) (π : {π : F[X] // π.Monic ∧ Irreducible π}) :
    degree (F[X] ⧸ Ideal.span {(π : F[X])}) n →ₗ[ℤ] degree F n :=
  (ratFuncTransfer F n).comp (DirectSum.lof ℤ _
    (fun π : {π : F[X] // π.Monic ∧ Irreducible π} ↦ degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) π)

/-- $`N` on the summand of {lean}`π` is $`N_{\pi}`. -/
@[simp]
theorem ratFuncTransfer_lof [DecidableEq {π : F[X] // π.Monic ∧ Irreducible π}] {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    ratFuncTransfer F n (DirectSum.lof ℤ _
        (fun π : {π : F[X] // π.Monic ∧ Irreducible π} ↦ degree (F[X] ⧸ Ideal.span {(π : F[X])}) n)
        π x) =
      ratFuncPlaceTransfer F n π x := by
  rw [ratFuncPlaceTransfer, LinearMap.comp_apply]
  congr
  exact Subsingleton.elim _ _

/-- $`N` on the summand of {lean}`π` is $`N_{\pi}`, in the form with {name}`DirectSum.of`. -/
@[simp]
theorem ratFuncTransfer_of [DecidableEq {π : F[X] // π.Monic ∧ Irreducible π}] {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    ratFuncTransfer F n (DirectSum.of
        (fun π : {π : F[X] // π.Monic ∧ Irreducible π} ↦ degree (F[X] ⧸ Ideal.span {(π : F[X])}) n)
        π x) =
      ratFuncPlaceTransfer F n π x := by
  rw [← DirectSum.lof_eq_of ℤ, ratFuncTransfer_lof]

/-- *The characterization of $`N_{\pi}`*: if $`y \in K_{n+1}^M(F(t))` has residue {lean}`x` at
{lean}`π` and residue zero at every other monic irreducible polynomial, then
$`N_{\pi}(x) = -\partial_{\infty}(y)`. -/
theorem coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue {n : ℕ}
    {π : {π : F[X] // π.Monic ∧ Irreducible π}} {x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n}
    {y : degree (RatFunc F) (n + 1)} (hπ : ratFuncResidue F π.property.2 y = x)
    (hp : ∀ p : {π : F[X] // π.Monic ∧ Irreducible π}, p ≠ π →
      ratFuncResidue F p.property.2 y = 0) :
    (ratFuncPlaceTransfer F n π x : MilnorK F) = -ratFuncInftyResidue F y := by
  classical
  rw [← ratFuncTransfer_of, ← coe_ratFuncTransfer_ratFuncTotalResidue]
  congr 2
  ext p : 1
  apply Subtype.ext
  rw [coe_ratFuncTotalResidue_apply]
  by_cases h : p = π
  · subst h
    simp [hπ]
  · rw [hp p h, DirectSum.of_eq_of_ne _ _ _ h, ZeroMemClass.coe_zero]

/-- Only finitely many terms $`N_{\pi}(\partial_{\pi}(y))` of Weil's formula are nonzero: they are
the coefficients of the image of $`\partial y` under the transfers, applied coefficientwise. -/
theorem hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue {n : ℕ}
    (y : degree (RatFunc F) (n + 1)) :
    Function.HasFiniteSupport fun π ↦ ratFuncPlaceTransfer F n π (ratFuncTotalResidue F n y π) := by
  simpa [Function.HasFiniteSupport, Function.support] using DFinsupp.finite_support
    (DFinsupp.mapRange.linearMap (ratFuncPlaceTransfer F n) (ratFuncTotalResidue F n y))

/-- *Weil's formula*: $`-\partial_{\infty}(y) = \sum_{\pi} N_{\pi}(\partial_{\pi}(y))` for
$`y \in K_{n+1}^M(F(t))`, the sum over the monic irreducible polynomials $`\pi`, all but finitely
many of whose terms vanish. -/
theorem neg_ratFuncInftyResidue_eq_finsum {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    -ratFuncInftyResidue F y = ∑ᶠ π : {π : F[X] // π.Monic ∧ Irreducible π},
      (ratFuncPlaceTransfer F n π (ratFuncTotalResidue F n y π) : MilnorK F) := by
  classical
  rw [← coe_ratFuncTransfer_ratFuncTotalResidue,
    finsum_eq_sum_of_support_subset _ (s := (ratFuncTotalResidue F n y).support) ?_]
  · conv_lhs => rw [← DirectSum.sum_support_of (ratFuncTotalResidue F n y)]
    simp only [map_sum, Submodule.coe_sum, ratFuncTransfer_of]
  · -- A term is nonzero only where the transfers of `∂ y`, applied coefficientwise, are.
    refine fun π hπ ↦ DFinsupp.support_mapRange (f := fun π ↦ ratFuncPlaceTransfer F n π)
      (hf := fun π ↦ map_zero _) ?_
    rw [DFinsupp.mem_support_iff, DFinsupp.mapRange_apply]
    exact Function.support_comp_subset (ZeroMemClass.coe_zero _) _ hπ

/-- The class $`x \{\pi\}` of $`F(t)`, for $`x \in K_n^M(F)` and a monic irreducible polynomial
{lean}`π`, has residue $`\operatorname{res}_{\pi}(x)` at {lean}`π`, the image of {lean}`x` in
$`K_n^M(F[t]/(\pi))`. -/
private theorem ratFuncResidue_map_C_mul_ofUnit_self (π : {π : F[X] // π.Monic ∧ Irreducible π})
    (x : MilnorK F) :
    ratFuncResidue F π.property.2
        (map RatFunc.C x * ofUnit (RatFunc.polyUnit π π.property.2.ne_zero)) =
      map (algebraMap F _) x := by
  rw [ratFuncResidue_map_C_mul, ratFuncResidue_ofUnit, RatFunc.coe_polyUnit,
    Place.ord_adicOfIrreducible_algebraMap_irreducible π.property.2 π.property.2]
  simp

/-- The class $`x \{\pi\}` of $`F(t)`, for $`x \in K_n^M(F)` and a monic irreducible polynomial
{lean}`π`, has residue zero at every other monic irreducible polynomial {lean}`p`. -/
private theorem ratFuncResidue_map_C_mul_ofUnit_of_ne {π p : {π : F[X] // π.Monic ∧ Irreducible π}}
    (h : p ≠ π) (x : MilnorK F) :
    ratFuncResidue F p.property.2
        (map RatFunc.C x * ofUnit (RatFunc.polyUnit π π.property.2.ne_zero)) = 0 := by
  have : ¬Associated (p : F[X]) π :=
    fun ha ↦ h (Subtype.ext (eq_of_monic_of_associated p.property.1 π.property.1 ha))
  rw [ratFuncResidue_map_C_mul, ratFuncResidue_ofUnit, RatFunc.coe_polyUnit,
    Place.ord_adicOfIrreducible_algebraMap_irreducible p.property.2 π.property.2]
  simp [this]

/-- *The transfer on the image of $`K_n^M(F)`*:
$`N_{\pi}(\operatorname{res}_{\pi}(x)) = \deg(\pi) x` for $`x \in K_n^M(F)`, where
$`\operatorname{res}_{\pi}(x)` is the image of {lean}`x` in $`K_n^M(F[t]/(\pi))`. -/
@[simp]
theorem ratFuncPlaceTransfer_degreeMap_algebraMap (π : {π : F[X] // π.Monic ∧ Irreducible π})
    {n : ℕ} (x : degree F n) :
    ratFuncPlaceTransfer F n π (degreeMap (algebraMap F _) n x) = (π : F[X]).natDegree • x := by
  apply Subtype.ext
  rw [coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue
    (y := ⟨map RatFunc.C x * ofUnit (RatFunc.polyUnit π π.property.2.ne_zero),
      SetLike.mul_mem_graded (map_mem_degree _ x.property) (ofUnit_mem_degree_one _)⟩)
    (by rw [coe_degreeMap]; exact ratFuncResidue_map_C_mul_ofUnit_self π x)
    (fun p hp ↦ ratFuncResidue_map_C_mul_ofUnit_of_ne hp x)]
  simp [RatFunc.coe_polyUnit, RatFunc.intDegree_polynomial, Nat.cast_comm]

/-- *The transfer at a place of degree one* is the map induced by the {lean}`F`-algebra map
$`\varphi : F[t]/(\pi) \to F`, the inverse of the structure map, which is an isomorphism. Such a
{lean}`φ` exists only when {lean}`π` has degree one. -/
theorem ratFuncPlaceTransfer_eq_degreeMap_algHom
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →ₐ[F] F)
    {n : ℕ} (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    ratFuncPlaceTransfer F n π x = degreeMap (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* F) n x := by
  -- The field `F[t]/(π)` embeds in `F`, so `π` has degree one.
  have hπ : (π : F[X]).natDegree = 1 := by
    have : (Ideal.span {(π : F[X])}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible π.property.2
    let := Ideal.Quotient.field (Ideal.span {(π : F[X])})
    refine le_antisymm ?_ π.property.2.natDegree_pos
    rw [← finrank_quotient_span_eq_natDegree, ← Module.finrank_self F]
    exact LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap)
      (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* F).injective
  -- The class of `t` is the constant `-π(0)`, since `π = t + π(0)`.
  have hX : Ideal.Quotient.mk (Ideal.span {(π : F[X])}) X =
      algebraMap F (F[X] ⧸ Ideal.span {(π : F[X])}) (-(π : F[X]).coeff 0) := by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, Polynomial.algebraMap_eq, map_neg,
      sub_neg_eq_add, ← π.property.1.eq_X_add_C hπ]
    exact Ideal.mem_span_singleton_self _
  -- So `φ` is inverse to the structure map, and `x` is the image of `φ x`.
  have hφ : (Algebra.ofId F (F[X] ⧸ Ideal.span {(π : F[X])})).comp φ = AlgHom.id F _ :=
    Ideal.Quotient.algHom_ext F <| Polynomial.algHom_ext <| by simp [hX]
  have hx : degreeMap (algebraMap F (F[X] ⧸ Ideal.span {(π : F[X])})) n
      (degreeMap (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* F) n x) = x := by
    have : (algebraMap F (F[X] ⧸ Ideal.span {(π : F[X])})).comp
        (φ : (F[X] ⧸ Ideal.span {(π : F[X])}) →+* F) = RingHom.id _ :=
      congrArg AlgHom.toRingHom hφ
    rw [degreeMap_degreeMap, this, degreeMap_id, LinearMap.id_apply]
  conv_lhs => rw [← hx]
  rw [ratFuncPlaceTransfer_degreeMap_algebraMap, hπ, one_smul]

/-- *The transfer at a finite place in degree zero* is multiplication by $`\deg(\pi)` on
$`K_0^M = \mathbb{Z}`: $`N_{\pi}(m) = \deg(\pi) m`. -/
@[simp]
theorem ratFuncPlaceTransfer_degreeZeroEquiv (π : {π : F[X] // π.Monic ∧ Irreducible π})
    (m : ℤ) :
    ratFuncPlaceTransfer F 0 π (degreeZeroEquiv m) =
      degreeZeroEquiv (((π : F[X]).natDegree : ℤ) * m) := by
  rw [← degreeMap_degreeZeroEquiv (algebraMap F (F[X] ⧸ Ideal.span {(π : F[X])})) m,
    ratFuncPlaceTransfer_degreeMap_algebraMap, ← map_nsmul, nsmul_eq_mul]

/-- *The projection formula at a finite place*:
$`N_{\pi}(\operatorname{res}_{\pi}(x) \cdot y) = x \cdot N_{\pi}(y)` for $`x \in K_i^M(F)` and
$`y \in K_j^M(F[t]/(\pi))`, where $`\operatorname{res}_{\pi}(x)` is the image of {lean}`x` in
$`K_i^M(F[t]/(\pi))`; here {lean}`z` is $`\operatorname{res}_{\pi}(x) \cdot y`, as an element of
degree $`i + j`. -/
theorem coe_ratFuncPlaceTransfer_map_algebraMap_mul (π : {π : F[X] // π.Monic ∧ Irreducible π})
    {i j : ℕ} (x : degree F i) (y : degree (F[X] ⧸ Ideal.span {(π : F[X])}) j)
    (z : degree (F[X] ⧸ Ideal.span {(π : F[X])}) (i + j))
    (hz : (z : MilnorK (F[X] ⧸ Ideal.span {(π : F[X])})) =
      map (algebraMap F (F[X] ⧸ Ideal.span {(π : F[X])})) (x : MilnorK F) *
        (y : MilnorK (F[X] ⧸ Ideal.span {(π : F[X])}))) :
    (ratFuncPlaceTransfer F (i + j) π z : MilnorK F) = x * ratFuncPlaceTransfer F j π y := by
  -- A class `w` with residue `y` at `π` and zero at the other finite places.
  obtain ⟨w, hπ, hp⟩ := exists_ratFuncResidue_eq_and_eq_zero π y
  -- The class `x w` has residue `res_π x · y` at `π` and zero at the other finite places.
  have hxw : map RatFunc.C (x : MilnorK F) * w ∈ degree (RatFunc F) (i + j + 1) := by
    rw [add_assoc]
    exact SetLike.mul_mem_graded (map_mem_degree _ x.property) w.property
  rw [coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue (y := ⟨_, hxw⟩)
      (by rw [ratFuncResidue_map_C_mul, hπ, hz])
      (fun p hne ↦ by rw [ratFuncResidue_map_C_mul, hp p hne, mul_zero]),
    ratFuncInftyResidue_map_C_mul, coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue hπ hp,
    mul_neg]

/-! ### The simple transfer of a finite simple extension -/

section Simple

variable {E : Type*} [Field E] [Algebra F E] {a : E}

/-- The minimal polynomial of an element {lean}`a` integral over {lean}`F`, as a monic irreducible
polynomial, that is, as an index of the finite places of $`F(t)`. -/
@[expose]
noncomputable def minpolyPlace (h : IsIntegral F a) : {π : F[X] // π.Monic ∧ Irreducible π} :=
  ⟨minpoly F a, minpoly.monic h, minpoly.irreducible h⟩

/-- The polynomial underlying {lean}`TauCeti.MilnorK.minpolyPlace h` is the minimal polynomial of
{lean}`a`. -/
@[simp]
theorem coe_minpolyPlace (h : IsIntegral F a) : (minpolyPlace h : F[X]) = minpoly F a := by
  simp [minpolyPlace]

/-- *The simple transfer* $`N_{a/F} : K_n^M(F(a)) \to K_n^M(F)` of a finite simple extension, for
{lean}`a` integral over {lean}`F`: the transfer $`N_{\pi}` at the place of the minimal polynomial
$`\pi` of {lean}`a` ({name}`TauCeti.MilnorK.ratFuncPlaceTransfer`), read through
$`F[t]/(\pi) \cong F(a)`. It is $`-\partial_{\infty}(y)` for any $`y` whose residue is $`x` at
$`\pi` and zero at the other finite places
({forward}`TauCeti.MilnorK.coe_simpleTransfer_eq_neg_ratFuncInftyResidue`). -/
noncomputable def simpleTransfer (h : IsIntegral F a) (n : ℕ) : degree F⟮a⟯ n →ₗ[ℤ] degree F n :=
  (ratFuncPlaceTransfer F n (minpolyPlace h)).comp (degreeMap
    ((IntermediateField.adjoinRootEquivAdjoin F h).symm : F⟮a⟯ →+* AdjoinRoot (minpoly F a)) n)

/-- $`N_{a/F}` is the transfer $`N_{\pi}` at the minimal polynomial $`\pi` of {lean}`a`, read
through $`F(a) \cong F[t]/(\pi)` ({name}`IntermediateField.adjoinRootEquivAdjoin`). -/
theorem simpleTransfer_apply (h : IsIntegral F a) (n : ℕ) (x : degree F⟮a⟯ n) :
    simpleTransfer h n x = ratFuncPlaceTransfer F n (minpolyPlace h) (degreeMap
      ((IntermediateField.adjoinRootEquivAdjoin F h).symm : F⟮a⟯ →+* AdjoinRoot (minpoly F a)) n
        x) := by
  rw [simpleTransfer]
  exact LinearMap.comp_apply _ _ x

/-- *The characterization of $`N_{a/F}`*: if $`y \in K_{n+1}^M(F(t))` has residue the image of
{lean}`x` in $`K_n^M(F[t]/(\pi))` at the minimal polynomial $`\pi` of {lean}`a`, and residue zero at
every other monic irreducible polynomial, then $`N_{a/F}(x) = -\partial_{\infty}(y)`. -/
theorem coe_simpleTransfer_eq_neg_ratFuncInftyResidue {n : ℕ} (h : IsIntegral F a)
    {x : degree F⟮a⟯ n} {y : degree (RatFunc F) (n + 1)}
    (hπ : ratFuncResidue F (minpoly.irreducible h) y =
      map ((IntermediateField.adjoinRootEquivAdjoin F h).symm : F⟮a⟯ →+* AdjoinRoot _) x)
    (hp : ∀ p : {π : F[X] // π.Monic ∧ Irreducible π}, (p : F[X]) ≠ minpoly F a →
      ratFuncResidue F p.property.2 y = 0) :
    (simpleTransfer h n x : MilnorK F) = -ratFuncInftyResidue F y := by
  rw [simpleTransfer_apply]
  exact coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue (hπ.trans (coe_degreeMap _ n x).symm)
    fun p hp' ↦ hp p fun he ↦ hp' (Subtype.ext (he.trans (coe_minpolyPlace h).symm))

/-- Read through $`F(a) \cong F[t]/(\pi)`, the image in $`K_*^M(F(a))` of a class of $`K_*^M(F)` is
its image in $`K_*^M(F[t]/(\pi))`. -/
private theorem map_adjoinRootEquivAdjoin_symm_map_algebraMap (h : IsIntegral F a)
    (x : MilnorK F) :
    map ((IntermediateField.adjoinRootEquivAdjoin F h).symm : F⟮a⟯ →+* AdjoinRoot _)
        (map (algebraMap F F⟮a⟯) x) = map (algebraMap F (AdjoinRoot (minpoly F a))) x := by
  have hcomp : ((IntermediateField.adjoinRootEquivAdjoin F h).symm :
      F⟮a⟯ →+* AdjoinRoot _).comp (algebraMap F F⟮a⟯) = algebraMap F (AdjoinRoot (minpoly F a)) :=
    RingHom.ext fun c ↦ by simp
  rw [← RingHom.comp_apply, ← map_comp, hcomp]

/-- *The simple transfer on the image of $`K_n^M(F)`*:
$`N_{a/F}(\operatorname{res}(x)) = [F(a) : F] x` for $`x \in K_n^M(F)`, where
$`\operatorname{res}(x)` is the image of {lean}`x` in $`K_n^M(F(a))`. -/
@[simp]
theorem simpleTransfer_degreeMap_algebraMap {n : ℕ} (h : IsIntegral F a) (x : degree F n) :
    simpleTransfer h n (degreeMap (algebraMap F F⟮a⟯) n x) = Module.finrank F F⟮a⟯ • x := by
  -- Read through `F⟮a⟯ ≅ F[t]/(π)`, the image of `x` in `K_nᴹ(F⟮a⟯)` is `res_π x`.
  have hx : degreeMap ((IntermediateField.adjoinRootEquivAdjoin F h).symm : F⟮a⟯ →+* AdjoinRoot _) n
      (degreeMap (algebraMap F F⟮a⟯) n x) =
        degreeMap (algebraMap F (AdjoinRoot (minpoly F a))) n x := by
    apply Subtype.ext
    rw [coe_degreeMap, coe_degreeMap, coe_degreeMap, map_adjoinRootEquivAdjoin_symm_map_algebraMap]
  rw [simpleTransfer_apply, IntermediateField.adjoin.finrank h, hx]
  exact ratFuncPlaceTransfer_degreeMap_algebraMap (minpolyPlace h) x

/-- *The simple transfer in degree zero* is multiplication by $`[F(a) : F]` on
$`K_0^M = \mathbb{Z}`: $`N_{a/F}(m) = [F(a) : F] m`. -/
@[simp]
theorem simpleTransfer_degreeZeroEquiv (h : IsIntegral F a) (m : ℤ) :
    simpleTransfer h 0 (degreeZeroEquiv m) =
      degreeZeroEquiv ((Module.finrank F F⟮a⟯ : ℤ) * m) := by
  rw [← degreeMap_degreeZeroEquiv (algebraMap F F⟮a⟯) m, simpleTransfer_degreeMap_algebraMap]
  ext
  simp

/-- *For $`a \in F` the simple transfer is the identity* of $`K_n^M(F)`:
$`N_{a/F}(\operatorname{res}(x)) = x`, where $`\operatorname{res}(x)` is the image of {lean}`x` in
$`K_n^M(F(a))`. -/
theorem simpleTransfer_degreeMap_algebraMap_of_mem_bot {n : ℕ} (h : IsIntegral F a)
    (ha : a ∈ (⊥ : IntermediateField F E)) (x : degree F n) :
    simpleTransfer h n (degreeMap (algebraMap F F⟮a⟯) n x) = x := by
  rw [simpleTransfer_degreeMap_algebraMap, IntermediateField.finrank_eq_one_iff.2
    (IntermediateField.adjoin_simple_eq_bot_iff.2 ha), one_smul]

/-- *The projection formula* for the simple transfer:
$`N_{a/F}(\operatorname{res}(x) \cdot y) = x \cdot N_{a/F}(y)` for $`x \in K_i^M(F)` and
$`y \in K_j^M(F(a))`, where $`\operatorname{res}(x)` is the image of {lean}`x` in $`K_i^M(F(a))`;
here {lean}`z` is $`\operatorname{res}(x) \cdot y`, as an element of degree $`i + j`. -/
theorem coe_simpleTransfer_map_algebraMap_mul (h : IsIntegral F a) {i j : ℕ} (x : degree F i)
    (y : degree F⟮a⟯ j) (z : degree F⟮a⟯ (i + j))
    (hz : (z : MilnorK F⟮a⟯) = map (algebraMap F F⟮a⟯) (x : MilnorK F) * (y : MilnorK F⟮a⟯)) :
    (simpleTransfer h (i + j) z : MilnorK F) = x * simpleTransfer h j y := by
  rw [simpleTransfer_apply, simpleTransfer_apply]
  refine coe_ratFuncPlaceTransfer_map_algebraMap_mul _ x _ _ ?_
  rw [coe_degreeMap, coe_degreeMap, hz, map_mul, map_adjoinRootEquivAdjoin_symm_map_algebraMap]
  -- `AdjoinRoot (minpoly F a)` is `F[t]/(π)` by definition.
  rfl

end Simple

end TauCeti.MilnorK
