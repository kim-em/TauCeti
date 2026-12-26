/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.Algebra.Group.AddChar.Reduction
import scripts.DocRoles

set_option doc.verso true

/-!
# The primitive additive character modulo a completed ideal

Let $`R` be a Dedekind domain with fraction field $`K`, $`\psi` an additive character of the finite
adeles $`\mathbb{A}_f` with conductor {forward_lean}`Ô`, that is, $`\psi(z u) = 1` for every
$`u \in \hat{O}` exactly when $`z \in \hat{O}`, $`N` a nonzero ideal of $`R` and $`t` a finite idele
representing $`N`. Then $`N \hat{O} = t \hat{O}`
({name}`IsDedekindDomain.FiniteAdeleRing.completedIdeal_eq_span_singleton`), and the formula
$`\psi_N(x \bmod N \hat{O}) = \psi(t^{-1} x)` defines a primitive additive character $`\psi_N` of
$`\hat{O} / N \hat{O}`: for every nonzero $`a`, the character $`x \mapsto \psi_N(a x)` is
nontrivial.

## Main declarations

* {forward}`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`: the character $`\psi_N` of
  $`\hat{O} / N \hat{O}`, with
  {forward (full := IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar_mk)}`completedIdealAddChar_mk`,
  {forward (full := IsDedekindDomain.FiniteAdeleRing.isPrimitive_completedIdealAddChar)}`isPrimitive_completedIdealAddChar`
  and
  {forward (full := IsDedekindDomain.FiniteAdeleRing.eq_completedIdealAddChar)}`eq_completedIdealAddChar`:
  its defining formula, primitivity and uniqueness.

## References

The character follows the source's existence lemma for a primitive additive character, its
definition of the primitive additive character, its reduction formula for that character and its
primitivity lemma in [grh/src/Lib/Weil/DualPair/Defs.lean][Defs] of
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/
(lsernau/grh-lean at [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC), stated
there for the self-dual character of a CM field and residues in $`\mathcal{O}_E / \mathfrak{m}`.

[Defs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/Defs.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {M : Type*} [CommMonoid M] (ψ : AddChar (FiniteAdeleRing R K) M)
  (hψ : ∀ z, (∀ u ∈ integralAdeles R K, ψ (z * u) = 1) ↔ z ∈ integralAdeles R K)
  {N : Ideal R} (hN : N ≠ ⊥) {t : (FiniteAdeleRing R K)ˣ}
  (ht : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)

include hψ ht in
/-- *The primitive character modulo $`N \hat{O}`.* Let {lean}`ψ` be an additive character of the
finite adeles with conductor {forward_lean}`Ô` and {lean}`t` a finite idele representing a nonzero
ideal {lean}`N` of {lean}`R`. Then there is a primitive additive character $`\psi_N` of
$`\hat{O} / N \hat{O}` with $`\psi_N(x \bmod N \hat{O}) = \psi(t^{-1} x)` for $`x \in \hat{O}`. -/
theorem exists_isPrimitive_addChar_quotient_completedIdeal :
    ∃ φ : AddChar (integralAdeles R K ⧸ completedIdeal K N) M, φ.IsPrimitive ∧
      ∀ x : integralAdeles R K,
        φ (Ideal.Quotient.mk _ x) = ψ ((t⁻¹ : (FiniteAdeleRing R K)ˣ) * x) :=
  TauCeti.exists_isPrimitive_addChar_apply_eq (O := (integralAdeles R K).toSubring)
    (coe_mem_integralAdeles_of_toFractionalIdeal_eq hN ht) Ideal.Quotient.mk_surjective
    ((Ideal.mk_ker).trans (completedIdeal_eq_span_singleton hN ht)) (hψ ·)

/-- The primitive additive character $`\psi_N(x \bmod N \hat{O}) = \psi(t^{-1} x)` of
$`\hat{O} / N \hat{O}`, for an additive character {lean}`ψ` of the finite adeles with conductor
{forward_lean}`Ô` and a finite idele {lean}`t` representing a nonzero ideal {lean}`N` of {lean}`R`
({forward}`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar_mk`,
{forward}`IsDedekindDomain.FiniteAdeleRing.isPrimitive_completedIdealAddChar`). -/
def completedIdealAddChar : AddChar (integralAdeles R K ⧸ completedIdeal K N) M :=
  (exists_isPrimitive_addChar_quotient_completedIdeal ψ hψ hN ht).choose

/-- The defining formula $`\psi_N(x \bmod N \hat{O}) = \psi(t^{-1} x)` of
{name}`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`. -/
@[simp]
theorem completedIdealAddChar_mk (x : integralAdeles R K) :
    completedIdealAddChar ψ hψ hN ht (Ideal.Quotient.mk _ x) =
      ψ ((t⁻¹ : (FiniteAdeleRing R K)ˣ) * x) :=
  (exists_isPrimitive_addChar_quotient_completedIdeal ψ hψ hN ht).choose_spec.2 x

/-- The character {name}`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar` of
$`\hat{O} / N \hat{O}` is primitive: for every nonzero {lean}`a`, the character
$`x \mapsto \psi_N(a x)` is nontrivial. -/
theorem isPrimitive_completedIdealAddChar : (completedIdealAddChar ψ hψ hN ht).IsPrimitive :=
  (exists_isPrimitive_addChar_quotient_completedIdeal ψ hψ hN ht).choose_spec.1

/-- *Uniqueness.* A character {lean}`φ` of $`\hat{O} / N \hat{O}` with
$`\varphi(x \bmod N \hat{O}) = \psi(t^{-1} x)` for every $`x \in \hat{O}` is
{name}`IsDedekindDomain.FiniteAdeleRing.completedIdealAddChar`. -/
theorem eq_completedIdealAddChar {φ : AddChar (integralAdeles R K ⧸ completedIdeal K N) M}
    (hφ : ∀ x : integralAdeles R K,
      φ (Ideal.Quotient.mk _ x) = ψ ((t⁻¹ : (FiniteAdeleRing R K)ˣ) * x)) :
    φ = completedIdealAddChar ψ hψ hN ht := by
  ext a
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [hφ, completedIdealAddChar_mk]

end IsDedekindDomain.FiniteAdeleRing
