/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer
import Mathlib.Algebra.FiniteSupport.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weil reciprocity on the projective line

Let $`F` be a field. The places of $`F(t) / F` are the places $`P_{\pi}` of the monic irreducible
polynomials $`\pi`, with residue field $`F[t]/(\pi)`, and the place at infinity, with residue field
$`F` ({name}`TauCeti.Place.ratFuncEquivMonicIrreducible`). At each place $`v` the residue of Milnor
K-theory followed by a transfer to $`F` is an additive map
$`N_v \partial_v : K^{M}_{n+1}(F(t)) \to K^{M}_n(F)`
({forward}`TauCeti.MilnorK.ratFuncTransferResidue`). At $`P_{\pi}` it is the residue
$`\partial_{\pi}` followed by the transfer $`N_{\pi}` of $`F[t]/(\pi)`; at infinity it is the
residue $`\partial_{\infty}` itself, the transfer $`N_{\infty}` of the residue field $`F` being the
identity.

*Weil reciprocity* says that these terms add up to zero: $`\Sigma_v N_v \partial_v(y) = 0` for every
$`y \in K^{M}_{n+1}(F(t))`, a sum in which only finitely many terms are nonzero. This is Weil's
formula $`-\partial_{\infty}(y) = \Sigma_{\pi} N_{\pi}(\partial_{\pi} y)`
({name}`TauCeti.MilnorK.neg_ratFuncInftyResidue_eq_finsum`) with the place at infinity moved into
the sum, which is now over all places of $`F(t) / F`.

For $`x \in K^{M}_n(F)` and a unit $`f` of $`F(t)`, the term of the class $`x \{f\}` at $`v` is
$`\operatorname{ord}_v(f) \deg(v) x`: its residue at $`v` is $`\operatorname{ord}_v(f)` times the
image of $`x` in the Milnor K-group of the residue field, and the transfer of that image is
$`\deg(v) x`. In degree one, for the class $`\{f\}`, Weil reciprocity is therefore
$`\Sigma_v \operatorname{ord}_v(f) \deg(v) = 0`, the statement that the principal divisor of $`f`
has degree zero.

In degree two the corresponding product formula for the tame symbol and the field norms,
$`\prod_v N_{k(v)/F}(\operatorname{tameValue}_v(f, g)) = 1`, is
{name (scope := "TauCeti.FieldTheory.FunctionField.Divisor.TameReciprocity.RatFunc")}`TauCeti.Place.finprod_normUnits_tameValue_ratFunc`.

## Main definitions

* {forward}`TauCeti.MilnorK.ratFuncTransferResidue` applied to $`F`, $`n` and $`v`: the term
  $`N_v \partial_v : K^{M}_{n+1}(F(t)) \to K^{M}_n(F)` of Weil reciprocity at a place $`v` of
  $`F(t) / F`.

## Main results

* {forward}`TauCeti.MilnorK.ratFuncTransferResidue_infty`,
  {forward}`TauCeti.MilnorK.ratFuncTransferResidue_adicOfIrreducible`: the term at infinity is
  $`\partial_{\infty}`, and the term at $`P_{\pi}` is $`N_{\pi} \partial_{\pi}`.
* {forward}`TauCeti.MilnorK.ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some`: the term at
  the finite place indexed by $`\pi` is $`N_{\pi} \partial_{\pi}`.
* {forward}`TauCeti.MilnorK.ratFuncTransferResidue_map_C_mul_ofUnit`,
  {forward}`TauCeti.MilnorK.ratFuncTransferResidue_degreeOneEquiv`: the term of $`x \{f\}` at $`v`
  is $`\operatorname{ord}_v(f) \deg(v) x`, and the term of $`\{f\}` is
  $`\operatorname{ord}_v(f) \deg(v)` in $`K^{M}_0(F) = \mathbb{Z}`.
* {forward}`TauCeti.MilnorK.hasFiniteSupport_ratFuncTransferResidue`: for a fixed class, only
  finitely many terms are nonzero.
* {forward}`TauCeti.MilnorK.finsum_ratFuncTransferResidue`: *Weil reciprocity on the projective
  line*, $`\Sigma_v N_v \partial_v(y) = 0`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), §III.7.5, Weil Reciprocity Formula 7.5.1, and §III.6.5, Weil
  Reciprocity Formula 6.5.3.
-/

public section

open Polynomial TauCeti.Place IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.MilnorK

variable {F : Type*} [Field F]

variable (F) in
/-- *The term of Weil reciprocity at a place* {lean}`v` of $`F(t) / F`: the additive map
$`N_v \partial_v : K^{M}_{n+1}(F(t)) \to K^{M}_n(F)`. At the place of a monic irreducible polynomial
$`\pi`, whose residue field is $`F[t]/(\pi)`, it is the residue $`\partial_{\pi}` followed by the
transfer $`N_{\pi}` ({forward}`TauCeti.MilnorK.ratFuncTransferResidue_adicOfIrreducible`); at the
place at infinity, whose residue field is {lean}`F`, it is the residue $`\partial_{\infty}`
({forward}`TauCeti.MilnorK.ratFuncTransferResidue_infty`). -/
noncomputable def ratFuncTransferResidue (n : ℕ) (v : Place F (RatFunc F)) :
    degree (RatFunc F) (n + 1) →ₗ[ℤ] degree F n :=
  ((ratFuncEquivMonicIrreducible F).symm v).elim (degreeRatFuncInftyResidue F n) fun π ↦
    ratFuncPlaceTransfer F n π ∘ₗ DirectSum.component ℤ _ _ π ∘ₗ ratFuncTotalResidue F n

/-- The term of Weil reciprocity at infinity is the residue $`\partial_{\infty}`. -/
@[simp]
theorem ratFuncTransferResidue_infty (n : ℕ) :
    ratFuncTransferResidue F n (infty F) = degreeRatFuncInftyResidue F n := by
  simp [ratFuncTransferResidue]

/-- The term of Weil reciprocity at the finite place indexed by a monic irreducible polynomial
{lean}`π` is $`N_{\pi} \partial_{\pi}`. It is a {attr}`simp↓` lemma, tried before
{name}`TauCeti.Place.ratFuncEquivMonicIrreducible_some` rewrites the place, so that it keeps the
index {lean}`π`. -/
@[simp↓]
theorem ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (y : degree (RatFunc F) (n + 1)) :
    ratFuncTransferResidue F n (ratFuncEquivMonicIrreducible F (some π)) y =
      ratFuncPlaceTransfer F n π (ratFuncTotalResidue F n y π) := by
  simp [ratFuncTransferResidue, DirectSum.apply_eq_component ℤ]

/-- The term of Weil reciprocity at the place of an irreducible polynomial {lean}`π` is
$`N_{\pi} \partial_{\pi}`, indexed by the monic irreducible polynomial generating the same prime
ideal as {lean}`π`. -/
@[simp]
theorem ratFuncTransferResidue_adicOfIrreducible {n : ℕ} {π : F[X]} (hπ : Irreducible π)
    (y : degree (RatFunc F) (n + 1)) :
    ratFuncTransferResidue F n (adicOfIrreducible hπ) y =
      ratFuncPlaceTransfer F n (monicIrreducibleEquiv.symm (ofIrreducible hπ))
        (ratFuncTotalResidue F n y (monicIrreducibleEquiv.symm (ofIrreducible hπ))) := by
  rw [← ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some, ratFuncEquivMonicIrreducible_some,
    adicOfIrreducible_def, adicOfIrreducible_def, ← monicIrreducibleEquiv_apply,
    Equiv.apply_symm_apply]

/-- *The term of Weil reciprocity on $`x \{f\}`*: for $`x \in K^{M}_n(F)` and a unit {lean}`f` of
$`F(t)`, the term at a place {lean}`v` of the class $`x \{f\}` of $`K^{M}_{n+1}(F(t))` is
$`\operatorname{ord}_v(f) \deg(v) x`. Here {lean}`y` is $`x \{f\}`, as an element of degree
$`n + 1`.
-/
theorem ratFuncTransferResidue_map_C_mul_ofUnit {n : ℕ} (v : Place F (RatFunc F))
    (x : degree F n) (f : (RatFunc F)ˣ) (y : degree (RatFunc F) (n + 1))
    (hy : (y : MilnorK (RatFunc F)) = map RatFunc.C (x : MilnorK F) * ofUnit f) :
    ratFuncTransferResidue F n v y = (v.ord (f : RatFunc F) * v.degree) • x := by
  obtain ⟨_ | π, rfl⟩ := (ratFuncEquivMonicIrreducible F).surjective v
  · -- At infinity `∂_∞(x {f}) = x ∂_∞{f} = -deg(f) x`, with `ord_∞ f = -deg f` and `deg ∞ = 1`.
    apply Subtype.ext
    simp [hy, ratFuncInftyResidue_map_C_mul, Int.cast_comm]
  · -- At `π` the residue is `ord_π(f) res_π(x)`, and `N_π(res_π x) = deg(π) x`.
    have h : ratFuncTotalResidue F n y π =
        (adicOfIrreducible π.property.2).ord (f : RatFunc F) • degreeMap (algebraMap F _) n x :=
      Subtype.ext (by simp [hy, ratFuncResidue_map_C_mul, coe_degreeMap, Int.cast_comm])
    simp [h, ratFuncPlaceTransfer_degreeMap_algebraMap, mul_smul]

/-- *The terms in degree one*: for a unit {lean}`f` of $`F(t)`, the term at a place {lean}`v` of the
class $`\{f\}` of $`K^{M}_1(F(t))` is $`\operatorname{ord}_v(f) \deg(v)` in
$`K^{M}_0(F) = \mathbb{Z}`. It is a {attr}`simp↓` lemma, so that it applies before the
place-specific simp lemmas rewrite the term. -/
@[simp↓]
theorem ratFuncTransferResidue_degreeOneEquiv (v : Place F (RatFunc F)) (f : (RatFunc F)ˣ) :
    ratFuncTransferResidue F 0 v (degreeOneEquiv (Additive.ofMul f)) =
      degreeZeroEquiv (v.ord (f : RatFunc F) * v.degree) := by
  rw [ratFuncTransferResidue_map_C_mul_ofUnit v (degreeZeroEquiv 1) f _
    (by simp [coe_degreeZeroEquiv]), ← map_zsmul, smul_eq_mul, mul_one]

/-- The terms of Weil reciprocity at the finite places, indexed by the monic irreducible
polynomials, are those of Weil's formula, so only finitely many of them are nonzero. -/
private theorem hasFiniteSupport_ratFuncTransferResidue_some {n : ℕ}
    (y : degree (RatFunc F) (n + 1)) :
    Function.HasFiniteSupport fun π ↦
      ratFuncTransferResidue F n (ratFuncEquivMonicIrreducible F (some π)) y := by
  simpa only [ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some] using
    hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue y

/-- For fixed {lean}`y`, the term $`N_v \partial_v(y)` of Weil reciprocity vanishes at all but
finitely many places $`v`. -/
theorem hasFiniteSupport_ratFuncTransferResidue {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    Function.HasFiniteSupport fun v ↦ ratFuncTransferResidue F n v y := by
  -- Indexed by `Option` of the monic irreducible polynomials, the support is that of the finite
  -- places together with possibly the place at infinity.
  have h : Function.HasFiniteSupport fun o ↦
      ratFuncTransferResidue F n (ratFuncEquivMonicIrreducible F o) y :=
    Set.finite_option.2 (hasFiniteSupport_ratFuncTransferResidue_some y)
  simpa using h.fun_comp_of_injective (ratFuncEquivMonicIrreducible F).symm.injective

/-- *Weil reciprocity on the projective line*: for $`y \in K^{M}_{n+1}(F(t))`,
$`\Sigma_v N_v \partial_v(y) = 0` in $`K^{M}_n(F)`, the sum over all places $`v` of $`F(t) / F`, of
which only finitely many contribute
({name}`TauCeti.MilnorK.hasFiniteSupport_ratFuncTransferResidue`). Here $`N_{\pi}` is the transfer
of $`F[t]/(\pi)` and $`N_{\infty}` is the identity. -/
theorem finsum_ratFuncTransferResidue {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    ∑ᶠ v : Place F (RatFunc F), ratFuncTransferResidue F n v y = 0 := by
  have hfin := hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue y
  -- Split the sum into the place at infinity and the finite places, then use Weil's formula.
  rw [← finsum_comp_equiv (ratFuncEquivMonicIrreducible F),
    finsum_option (hasFiniteSupport_ratFuncTransferResidue_some y)]
  have hcoe := (degree F n).subtype.toAddMonoidHom.map_finsum hfin
  simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype] at hcoe
  apply Subtype.ext
  simp only [ratFuncEquivMonicIrreducible_none, ratFuncTransferResidue_infty,
    ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some, Submodule.coe_add,
    coe_degreeRatFuncInftyResidue_apply, hcoe, ZeroMemClass.coe_zero]
  rw [← neg_ratFuncInftyResidue_eq_finsum, add_neg_cancel]

end TauCeti.MilnorK
