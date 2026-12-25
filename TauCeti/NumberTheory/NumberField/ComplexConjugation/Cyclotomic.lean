/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.FieldTheory.IntermediateField.Adjoin.AddInv
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
public import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Field.Basic
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.NumberTheory.Cyclotomic.Aut
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation and the cyclotomic character

The conjugation attached to a complex infinite place above a real place acts on roots of unity
by inversion. Its cyclotomic exponent is therefore $`-1`. This identifies the arithmetic
complex-conjugation element when a character on modular units is used to cut out a subfield.

More generally, let the ring homomorphism $`\varphi : L \to \mathbb{C}` be an embedding of a field
and $`\sigma` an automorphism of $`L` with
$`\varphi \circ \sigma = \operatorname{conj} \circ \varphi` (Mathlib's
{name}`NumberField.ComplexEmbedding.IsConj` φ σ). Every root of unity $`\zeta` of $`L` has
$`|\varphi \zeta| = 1`, so $`\sigma \zeta = \zeta^{-1}`, and the $`p`-adic cyclotomic character of
$`\sigma` is $`-1`. Likewise, for a primitive $`n`-th root of unity $`\zeta` with $`n > 2`, the
quadratic character $`\delta` of $`L / k(\zeta + \zeta^{-1})`
({name}`TauCeti.IntermediateField.addInvCharacter`) is $`-1` at $`\sigma`, since
$`\zeta^{-1} \ne \zeta`. Conversely, if a complex embedding sends the coefficients of the minimal
polynomial over $`F` of a primitive $`n`-th root of unity to real numbers, conjugation inverts that
root of unity over $`F`: some automorphism of an $`n`-th cyclotomic extension of $`F` inverts the
$`n`-th roots of unity.

## Main results

* {forward}`NumberField.ComplexEmbedding.IsConj.apply_eq_inv_of_pow_eq_one`: a complex conjugation
  inverts every root of unity.
* {forward}`IsPrimitiveRoot.autToPow_complexConjugationAt`: the cyclotomic exponent of the
  conjugation at a ramified infinite place is $`-1`.
* {forward}`IsPrimitiveRoot.exists_apply_eq_inv_of_star_coeff_minpoly`: real coefficients of the
  minimal polynomial of a primitive root of unity give an automorphism inverting the roots of unity.
* {forward}`IsPrimitiveRoot.addInvCharacter_apply_eq_neg_one_of_isConj`: for $`n > 2`, complex
  conjugation has value $`-1` under the quadratic character of $`L / k(\zeta + \zeta^{-1})`.
* {forward}`TauCeti.cyclotomicCharacter_eq_neg_one_of_isConj`,
  {forward}`TauCeti.localCyclotomicCharacter_eq_neg_one_of_isConj`: complex conjugation has
  $`p`-adic cyclotomic character $`-1`.
* {forward}`TauCeti.localModularCyclotomicCharacter_eq_neg_one_of_isConj`: complex conjugation has
  cyclotomic character $`-1` mod every $`N`.

## Reference

* J. S. Milne, _Class Field Theory_, Chapter VII, Lemma 7.3,
  {url}`https://www.jmilne.org/math/CourseNotes/CFT.pdf`.
-/

public section

namespace NumberField.ComplexEmbedding.IsConj

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {φ : L →+* ℂ} {σ : L ≃ₐ[k] L}

/-- A complex conjugation inverts every root of unity: if
$`\varphi \circ \sigma = \operatorname{conj} \circ \varphi` and $`t^m = 1` with $`m \ne 0`, then
{lean}`σ t = t⁻¹`. -/
theorem apply_eq_inv_of_pow_eq_one (hσ : IsConj φ σ) {m : ℕ} (hm : m ≠ 0) {t : L}
    (ht : t ^ m = 1) : σ t = t⁻¹ := by
  apply φ.injective
  rw [hσ.eq, map_inv₀, Complex.star_def]
  exact (Complex.inv_eq_conj
    (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, ht, map_one]) hm)).symm

end NumberField.ComplexEmbedding.IsConj

open NumberField NumberField.InfinitePlace TauCeti.NumberField

namespace IsPrimitiveRoot

variable {K L : Type*} [Field K] [Field L]
  [Algebra K L] [IsGalois K L] {m : ℕ} [NeZero m] {ζ : L}

/-- Complex conjugation at a ramified infinite place has cyclotomic exponent $`-1` on every
primitive root of unity. -/
theorem autToPow_complexConjugationAt (hζ : IsPrimitiveRoot ζ m)
    (w : InfinitePlace L) (hw : w.IsRamified K) :
    hζ.autToPow K (complexConjugationAt K w hw) = -1 :=
  (hζ.autToPow_eq_neg_one_iff _).2
    ((isConj_complexConjugationAt K w hw).apply_eq_inv_of_pow_eq_one (NeZero.ne m) hζ.pow_eq_one)

/-- *Inversion from real coefficients.* Let {lean}`ζ` be a primitive {lean}`n`-th root of unity in
an extension {lean}`E` of {lean}`F`, and {lean}`φ : E →+* ℂ` a ring homomorphism sending the
coefficients of the minimal polynomial of {lean}`ζ` over {lean}`F` to real numbers. Then some
automorphism of an {lean}`n`-th cyclotomic extension of {lean}`F` inverts the {lean}`n`-th roots of
unity. -/
theorem exists_apply_eq_inv_of_star_coeff_minpoly {n : ℕ} [NeZero n] {F E : Type*} [Field F]
    [Field E] [Algebra F E] {ζ : E} (hζ : IsPrimitiveRoot ζ n) (φ : E →+* ℂ)
    (hφ : ∀ i, star (φ (algebraMap F E ((minpoly F ζ).coeff i))) =
      φ (algebraMap F E ((minpoly F ζ).coeff i)))
    (L : Type*) [Field L] [Algebra F L] [IsCyclotomicExtension {n} F L] :
    ∃ σ : Gal(L/F), ∀ x : L, x ^ n = 1 → σ x = x⁻¹ := by
  -- The minimal polynomial of `ζ` also vanishes at `ζ⁻¹`, the conjugate of `ζ` under `φ`.
  rw [hζ.exists_apply_eq_inv_iff_aeval_inv, ← Polynomial.eval_map_algebraMap]
  refine (Polynomial.IsRoot.inv_of_norm_eq_one ?_ φ (fun i ↦ ?_) ?_).eq_zero
  · rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F _
  · rw [Polynomial.coeff_map]
    exact hφ i
  · exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ.pow_eq_one, map_one])
      (NeZero.ne n)

end IsPrimitiveRoot

/-! ### The quadratic character of $`L / k(\zeta + \zeta^{-1})` at complex conjugation -/

namespace IsPrimitiveRoot

open NumberField.ComplexEmbedding IntermediateField TauCeti.IntermediateField

variable {n : ℕ} {k L : Type*} [Field k] [Field L] [Algebra k L] {ζ : L}

/-- *$`\delta` is $`-1` at complex conjugation.* For $`n > 2`, an automorphism of {lean}`L` fixing
$`k(\zeta + \zeta^{-1})` that is complex conjugation for a complex embedding {lean}`φ` of {lean}`L`
has character $`-1`: it sends {lean}`ζ` to the complex conjugate $`\zeta^{-1} \ne \zeta`. -/
theorem addInvCharacter_apply_eq_neg_one_of_isConj (hn : 2 < n) (hζ : IsPrimitiveRoot ζ n)
    {φ : L →+* ℂ} {σ : L ≃ₐ[k⟮ζ + ζ⁻¹⟯] L} (hσ : IsConj φ σ) :
    addInvCharacter k ζ σ = -1 := by
  rw [addInvCharacter_apply_eq_neg_one_iff,
    hσ.apply_eq_inv_of_pow_eq_one (by omega) hζ.pow_eq_one]
  intro h
  exact hζ.pow_ne_one_of_pos_of_lt two_ne_zero hn
    ((TauCeti.sub_inv_eq_zero_iff (hζ.ne_zero (by omega))).1 (sub_eq_zero.2 h.symm))

end IsPrimitiveRoot

namespace TauCeti

open NumberField.ComplexEmbedding

variable (p : ℕ) [Fact p.Prime]

/-- *Complex conjugation has cyclotomic character $`-1`.* If {lean}`σ` is the conjugation of an
embedding {lean}`φ : L →+* ℂ` of a field with all roots of unity of {lean}`p`-power order, then
{lean}`σ` inverts them, so $`\chi_p(\sigma) = -1`. -/
theorem cyclotomicCharacter_eq_neg_one_of_isConj {k L : Type*} [Field k] [Field L] [Algebra k L]
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)] {φ : L →+* ℂ} {σ : L ≃ₐ[k] L} (hσ : IsConj φ σ) :
    cyclotomicCharacter L p σ.toRingEquiv = -1 :=
  cyclotomicCharacter_eq_neg_one p fun _ t ht ↦ by
    have ht0 : t ≠ 0 := by rintro rfl; simp [(Fact.out : p.Prime).ne_zero] at ht
    rw [AlgEquiv.coe_toRingEquiv,
      hσ.apply_eq_inv_of_pow_eq_one (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) ht,
      inv_mul_cancel₀ ht0]

/-- *Complex conjugation in $`G_F` has cyclotomic character $`-1`.* For an embedding a ring
homomorphism $`\iota` from $`F^{alg}` to $`\mathbb{C}` and its conjugation $`\sigma \in G_F`,
$`\chi_p(\sigma) = -1`. -/
theorem localCyclotomicCharacter_eq_neg_one_of_isConj {F : Type*} [Field F]
    {ι : AlgebraicClosure F →+* ℂ} {σ : Field.absoluteGaloisGroup F} (hσ : IsConj ι σ) :
    localCyclotomicCharacter p F σ = -1 := by
  have : CharZero (AlgebraicClosure F) := ι.charZero
  have : NeZero (p : AlgebraicClosure F) := ⟨Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero⟩
  rw [localCyclotomicCharacter_apply]
  exact cyclotomicCharacter_eq_neg_one_of_isConj p hσ

/-- *Complex conjugation in $`G_F` has cyclotomic character $`-1` mod {lean}`N`.* For an embedding a
ring homomorphism $`\iota` from $`F^{alg}` to $`\mathbb{C}` and its conjugation $`\sigma \in G_F`,
$`\chi_N(\sigma) = -1`. -/
theorem localModularCyclotomicCharacter_eq_neg_one_of_isConj {F : Type*} [Field F] (N : ℕ)
    [NeZero (N : F)] {ι : AlgebraicClosure F →+* ℂ} {σ : Field.absoluteGaloisGroup F}
    (hσ : IsConj ι σ) :
    localModularCyclotomicCharacter F N σ = -1 := by
  have : NeZero N := .of_neZero_natCast F
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) N
  rw [localModularCyclotomicCharacter_apply, ← hζ.autToPow_eq_modularCyclotomicCharacter N F σ]
  exact (hζ.autToPow_eq_neg_one_iff _).2
    (hσ.apply_eq_inv_of_pow_eq_one (NeZero.ne N) hζ.pow_eq_one)

end TauCeti
