/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.ScalarIsogeny
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational points of $`\operatorname{GSp}_{2m}` that are not scalar multiples of symplectic matrices

Multiplication by scalars $`\mathbb{G}_m \times \operatorname{Sp}_{2m} \to \operatorname{GSp}_{2m}`,
$`(c, h) \mapsto (c \cdot h, c^2)`, is a central isogeny with kernel the antidiagonal $`\mu_2`, and
it identifies $`\operatorname{GSp}_{2m}` with the quotient
$`(\mathbb{G}_m \times \operatorname{Sp}_{2m})/\mu_2` of group schemes over any base: this is
{name}`TauCeti.ConstantFormSimilitude.isCentralIsogeny_scalarMulMap` and
{name}`TauCeti.ConstantFormSimilitude.isIso_kernelFppfQuotientHom_scalarMulMap` at the standard
alternating form $`C = J_m`, where the constant-form group TauCeti.ConstantForm and the
constant-form similitude group TauCeti.ConstantFormSimilitude specialize to the symplectic group
TauCeti.Symplectic and the symplectic similitude group TauCeti.SymplecticSimilitude.

That isomorphism is one of fppf sheaves, so on sections over an $`R`-algebra $`A` it identifies the
$`A`-points of the fppf quotient with $`\operatorname{GSp}_{2m}(A)`. Those are not the pointwise
quotient $`(\mathbb{G}_m(A) \times \operatorname{Sp}_{2m}(A))/\mu_2(A)`: the comparison from the
pointwise quotient to $`\operatorname{GSp}_{2m}(A)` is injective, and its image, the image of
$`\mathbb{G}_m(A) \times \operatorname{Sp}_{2m}(A)`, is the group of similitudes whose multiplier is
a square, while the multiplier $`\operatorname{GSp}_{2m}(A) \to A^\times` is surjective
({name}`TauCeti.SymplecticSimilitude.multiplierPoints_surjective`), the Siegel cocharacter
$`c \mapsto \operatorname{diag}(1, c)` being a section. So multiplication by scalars
$`\mathbb{G}_m(A) \times \operatorname{Sp}_{2m}(A) \to \operatorname{GSp}_{2m}(A)` is surjective
exactly when every unit of $`A` is a square. Over $`\mathbb{Q}` it is not:
$`\operatorname{diag}(1, 2)` is a similitude with multiplier $`2`, which is not a square.

## Main results

* {forward}`TauCeti.SymplecticSimilitude.scalarMulPoints_surjective_iff`:
  $`\mathbb{G}_m(A) \times \operatorname{Sp}_{2m}(A) \to \operatorname{GSp}_{2m}(A)` is surjective
  exactly when every unit of $`A` is a square.
* {forward}`TauCeti.SymplecticSimilitude.not_surjective_scalarMulPoints_rat`: it is not surjective
  for $`A = \mathbb{Q}`.

## References

* J. S. Milne, _Introduction to Shimura varieties_ (2005), §6, for the group of symplectic
  similitudes and its multiplier.
-/

public section

open Matrix

namespace TauCeti.SymplecticSimilitude

universe u w

variable {R : Type u} [CommRing R] {m : ℕ} {A : Type w} [CommRing A] [Algebra R A]

variable (R m A) in
/-- *Multiplication
$`\mathbb{G}_m(A) \times \operatorname{Sp}_{2m}(A) \to \operatorname{GSp}_{2m}(A)` is surjective
exactly when every unit of {lean}`A` is a square*: its image consists of the similitudes with square
multiplier, and the multiplier is surjective. -/
theorem scalarMulPoints_surjective_iff :
    Function.Surjective (ConstantFormSimilitude.scalarMulPoints R (m + m) (JFin m R) A) ↔
      ∀ c : Aˣ, IsSquare c := by
  rw [ConstantFormSimilitude.scalarMulPoints_surjective_iff]
  exact ⟨fun h c ↦ by
    obtain ⟨p, rfl⟩ := multiplierPoints_surjective R m A c
    exact h p, fun h p ↦ h _⟩

/-- *$`\mathbb{G}_m(\mathbb{Q})\times\mathrm{Sp}_{2m}(\mathbb{Q})\to\mathrm{GSp}_{2m}(\mathbb{Q})`
is not surjective*: the similitude $`\operatorname{diag}(1, 2)` has multiplier $`2`, which is not a
square. -/
theorem not_surjective_scalarMulPoints_rat (R : Type u) [CommRing R] [Algebra R ℚ] (m : ℕ) :
    ¬ Function.Surjective (ConstantFormSimilitude.scalarMulPoints R (m + m) (JFin m R) ℚ) := by
  rw [scalarMulPoints_surjective_iff]
  intro h
  have h2 : IsSquare (2 : ℚ) := (h (Units.mk0 2 two_ne_zero)).map (Units.coeHom ℚ)
  exact Nat.prime_two.prime.not_isSquare (Rat.isSquare_ofNat_iff.mp h2)

end TauCeti.SymplecticSimilitude
