/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Weierstrass.Division
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Weierstrass.Preparation
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient maps and Weierstrass theory in several variables

Let $`\varphi`, a ring homomorphism from $`R` to $`S`, be a bounded homomorphism of ultrametric
normed commutative rings, $`\|\varphi a\| \le C \|a\|`, and let
$`c \colon \operatorname{Option}(\sigma) \to \mathbb{R}` be positive polyradii. Then $`\varphi` acts
coefficientwise on restricted series at $`c` ({name}`TauCeti.MvPowerSeries.restrictedMap`), and this
action commutes with separating the variable $`X_{\operatorname{none}}`: on iterated series it is
the coefficientwise action of the induced map from $`R\{X/(c \circ \operatorname{some})\}` to
$`S\{X/(c \circ \operatorname{some})\}`, a ring homomorphism, of coefficient rings
({name}`MvPowerSeries.coe_restrictedOptionEquiv_restrictedMap`).

This file shows that the coefficient map commutes with Weierstrass division and preparation in the
separated variable. Suppose the iterated series of the image
{name}`TauCeti.MvPowerSeries.restrictedMap` (applied to φ, hφ and g) of a divisor $`g` is
multiplicatively distinguished of degree $`s` at the radius $`c(\operatorname{none})`. Then:

* if $`f = g \cdot q + r` with $`r` of degree less than $`s` in $`X_{\operatorname{none}}`, the
  image of $`(q, r)` is the Weierstrass division of the image of $`f` by the image of $`g`;
* if $`g = e \cdot \omega` with $`e` a unit and $`\omega` a monic polynomial of degree $`s` in
  $`X_{\operatorname{none}}`, the image of $`(e, \omega)` is the Weierstrass preparation of the
  image of $`g`. Over a complete target, the image of $`e` is therefore a multiplicative unit and
  the image of $`\omega` has Gauss norm $`c(\operatorname{none})^s`, although a bounded homomorphism
  need not preserve multiplicative units in general.

These comparisons use only uniqueness of division and preparation over $`S`. They need neither a
distinguishedness hypothesis over $`R`, nor injectivity of $`\varphi`, nor completeness of $`R`. A
bounded homomorphism need not preserve distinguishedness or the distinguished degree. When
$`\varphi` preserves norms, for instance for an isometric extension of complete ultrametric fields,
it does: {forward}`TauCeti.MvPowerSeries.isMulDistinguished_restrictedOptionEquiv_restrictedMap`.

## Main results

* {forward}`TauCeti.MvPowerSeries.eq_and_eq_restrictedMap_of_mul_add_eq_of_isMulDistinguished`:
  bounded coefficient maps commute with Weierstrass division in several variables.
* {forward}`TauCeti.MvPowerSeries.eq_and_eq_restrictedMap_of_mul_eq_of_isMulDistinguished` and
  {forward}`TauCeti.MvPowerSeries.isNormMulUnit_restrictedMap_and_norm_eq_of_mul_eq_of_isMulDistinguished`:
  bounded coefficient maps commute with Weierstrass preparation in several variables, including its
  normalisations.
* {forward}`TauCeti.MvPowerSeries.isMulDistinguished_restrictedOptionEquiv_restrictedMap`:
  norm-preserving coefficient maps preserve multiplicative distinguishedness in the separated
  variable.

## References

* F. Martin, _Overconvergent subanalytic subsets in the framework of Berkovich spaces_,
  J. Eur. Math. Soc. 18 (2016), Proposition 1.27, Corollary 1.28 and the remark following it, for
  the several-variable division and preparation theorems whose uniqueness gives these
  compatibilities.
* {module -checked}`TauCeti.RingTheory.PowerSeries.Weierstrass.Map`, the one-variable formalization
  that this file follows. Its division comparisons are
  {name (scope := "TauCeti.RingTheory.PowerSeries.Weierstrass.Map")}`TauCeti.PowerSeries.IsMulDistinguished.map_weierstrassDiv`
  and
  {name (scope := "TauCeti.RingTheory.PowerSeries.Weierstrass.Map")}`TauCeti.PowerSeries.IsMulDistinguished.map_weierstrassMod`,
  its preparation comparison is
  {name (scope := "TauCeti.RingTheory.PowerSeries.Weierstrass.Map")}`TauCeti.PowerSeries.IsMulDistinguished.eq_and_eq_map_of_mul_eq_map_mul`,
  and its preparation normalizations are
  {name (scope := "TauCeti.RingTheory.PowerSeries.Weierstrass.Map")}`TauCeti.PowerSeries.IsMulDistinguished.isNormMulUnit_restrictedMap_and_gaussNorm_map_eq_of_mul_eq`,
  all in the namespace TauCeti.PowerSeries.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

variable {σ R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormedCommRing S]
  [IsUltrametricDist S] {c : Option σ → ℝ} [∀ i, Fact (0 < c i)] {s : ℕ}
  (φ : R →+* S) {C : ℝ} (hφ : ∀ a, ‖φ a‖ ≤ C * ‖a‖)

local notation "Inner" => IsRestricted.subring (R := R) (fun i : σ ↦ c (some i))
local notation "Flat" => IsRestricted.subring (R := R) c
local notation "Inner'" => IsRestricted.subring (R := S) (fun i : σ ↦ c (some i))
local notation "Flat'" => IsRestricted.subring (R := S) c

section Division

/-- *Bounded coefficient maps commute with Weierstrass division in several variables.* Let the
iterated series of the image of {lean}`g` in the separated variable $`X_{\operatorname{none}}` be
multiplicatively distinguished of degree {lean}`s`. If $`f = g \cdot q + r` with {lean}`r` of degree
less than {lean}`s` in $`X_{\operatorname{none}}`, and the image of {lean}`f` is
{lean}`restrictedMap φ hφ g * q' + r'` with {lean}`r'` of degree less than {lean}`s` in
$`X_{\operatorname{none}}`, then {lean}`q'` and {lean}`r'` are the images of {lean}`q` and
{lean}`r`. -/
theorem eq_and_eq_restrictedMap_of_mul_add_eq_of_isMulDistinguished {g f q r : Flat}
    (hg' : PowerSeries.IsMulDistinguished (c none) s
      (restrictedOptionEquiv (restrictedMap φ hφ g) : PowerSeries Inner'))
    (hr : ∀ t : Option σ →₀ ℕ, s ≤ t none → coeff t (r : MvPowerSeries (Option σ) R) = 0)
    (hf : g * q + r = f) {q' r' : Flat'}
    (hr' : ∀ t : Option σ →₀ ℕ, s ≤ t none → coeff t (r' : MvPowerSeries (Option σ) S) = 0)
    (h : restrictedMap φ hφ g * q' + r' = restrictedMap φ hφ f) :
    q' = restrictedMap φ hφ q ∧ r' = restrictedMap φ hφ r :=
  eq_and_eq_of_mul_add_eq_mul_add_of_isMulDistinguished hg' hr'
    (fun t ht ↦ by rw [coeff_restrictedMap, hr t ht, map_zero])
    (by rw [h, ← hf, map_add, map_mul])

end Division

section Preparation

/-- *Bounded coefficient maps commute with Weierstrass preparation in several variables.* Let the
iterated series of the image of {lean}`g` in the separated variable $`X_{\operatorname{none}}` be
multiplicatively distinguished of degree {lean}`s`. If $`g = e \cdot \omega` with {lean}`e` a unit
and {lean}`ω` a polynomial in $`X_{\operatorname{none}}` monic of degree {lean}`s`, and the image of
{lean}`g` is $`e' \cdot \omega'` with {lean}`e'` a unit and {lean}`ω'` monic of degree {lean}`s`,
then {lean}`e'` and {lean}`ω'` are the images of {lean}`e` and {lean}`ω`. No normalisation of the
polynomial factors is assumed. -/
theorem eq_and_eq_restrictedMap_of_mul_eq_of_isMulDistinguished {g e : Flat}
    {ω : Polynomial Inner}
    (hg' : PowerSeries.IsMulDistinguished (c none) s
      (restrictedOptionEquiv (restrictedMap φ hφ g) : PowerSeries Inner'))
    (he : IsUnit e) (hω : ω.IsMonicOfDegree s)
    (h : e * restrictedOptionEquiv.symm (PowerSeries.polynomialToRestricted (c none) ω) = g)
    {e' : Flat'} {ω' : Polynomial Inner'} (he' : IsUnit e') (hω' : ω'.IsMonicOfDegree s)
    (h' : e' * restrictedOptionEquiv.symm (PowerSeries.polynomialToRestricted (c none) ω') =
      restrictedMap φ hφ g) :
    e' = restrictedMap φ hφ e ∧ ω' = ω.map (restrictedMap φ hφ) := by
  have : Nontrivial Inner' := hg'.nontrivial
  exact eq_and_eq_of_mul_eq_of_mul_eq_of_isMulDistinguished hg' he' (he.map _) hω' (hω.map _) h'
    (by rw [← restrictedMap_restrictedOptionEquiv_symm_polynomialToRestricted, ← map_mul, h])

/-- *The image of a prepared factorization is prepared.* Over a complete target, let the iterated
series of the image of {lean}`g` in the separated variable $`X_{\operatorname{none}}` be
multiplicatively distinguished of degree {lean}`s`. If $`g = e \cdot \omega` with {lean}`e` a unit
and {lean}`ω` a polynomial in $`X_{\operatorname{none}}` monic of degree {lean}`s`, then the image
of {lean}`e` is a multiplicative unit and the image of {lean}`ω` has Gauss norm {lean}`c none ^ s`:
these images are the normalised factors of Weierstrass preparation of the image of {lean}`g`. -/
theorem isNormMulUnit_restrictedMap_and_norm_eq_of_mul_eq_of_isMulDistinguished
    [CompleteSpace S] {g e : Flat} {ω : Polynomial Inner}
    (hg' : PowerSeries.IsMulDistinguished (c none) s
      (restrictedOptionEquiv (restrictedMap φ hφ g) : PowerSeries Inner'))
    (he : IsUnit e) (hω : ω.IsMonicOfDegree s)
    (h : e * restrictedOptionEquiv.symm (PowerSeries.polynomialToRestricted (c none) ω) = g) :
    IsNormMulUnit (restrictedMap φ hφ e) ∧
      ‖(restrictedOptionEquiv.symm (PowerSeries.polynomialToRestricted (c none)
          (ω.map (restrictedMap φ hφ))) : Flat')‖ = c none ^ s := by
  obtain ⟨e', ω', he', hω', hn, h'⟩ :=
    exists_isNormMulUnit_isMonicOfDegree_mul_eq_of_isMulDistinguished hg'
  obtain ⟨rfl, rfl⟩ := eq_and_eq_restrictedMap_of_mul_eq_of_isMulDistinguished φ hφ hg' he hω h
    he'.isUnit hω' h'
  exact ⟨he', hn⟩

end Preparation

/-- *Norm-preserving coefficient maps preserve distinguishedness in several variables.* If
$`\|\varphi a\| = \|a\|` for every $`a` and the iterated series of {lean}`g` in the separated
variable $`X_{\operatorname{none}}` is multiplicatively distinguished of degree {lean}`s`, so is the
iterated series of its image. This supplies the hypothesis of the comparisons above, for instance
for an isometric extension of complete ultrametric fields. -/
theorem isMulDistinguished_restrictedOptionEquiv_restrictedMap (hφ' : ∀ a, ‖φ a‖ = ‖a‖)
    {g : Flat}
    (hg : PowerSeries.IsMulDistinguished (c none) s
      (restrictedOptionEquiv g : PowerSeries Inner)) :
    PowerSeries.IsMulDistinguished (c none) s
      (restrictedOptionEquiv (restrictedMap φ hφ g) : PowerSeries Inner') := by
  rw [MvPowerSeries.coe_restrictedOptionEquiv_restrictedMap]
  exact hg.map _ (norm_restrictedMap φ hφ hφ')

end TauCeti.MvPowerSeries
