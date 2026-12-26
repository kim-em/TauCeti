/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.External.Product
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import scripts.DocRoles

set_option doc.verso true

/-!
# The induction product of class functions of symmetric groups

The block embedding {name}`Equiv.Perm.finSumPermHom`, a monoid hom
$`S_m \times S_n \to S_{m+n}`, lets $`S_m` permute the first $`m` points of
{forward_lean}`Fin (m + n)` and $`S_n` the last $`n`. For class functions $`f`
of $`S_m` and $`g` of $`S_n`, the *induction product* $`f \circ g` is the class function of
$`S_{m+n}` induced from the block subgroup by the external product
$`(\sigma, \tau) \mapsto f(\sigma) g(\tau)`. On characters it is the character of the representation
induced from the external tensor product.

The main theorem says that the Frobenius characteristic turns the induction product into the
product of symmetric polynomials:

$`ch(f \circ g) = ch(f) \cdot ch(g)`,

in every alphabet of at least $`m + n` letters. The proof goes through the cycle-type formula
$`ch(f) = (1 / n!) \sum_{\pi} f(\pi) p_{\rho(\pi)}`. Frobenius reciprocity, applied coefficientwise
to the power-sum products, replaces the average of the induced class function over $`S_{m+n}` by the
average of the inducing class function over the block subgroup. On that subgroup the power-sum
product of $`\sigma \oplus \tau` is $`p_{\rho(\sigma)} p_{\rho(\tau)}`, because the cycle type of a
block permutation is the union of the cycle types of its blocks, and the average splits as a
product.

## Main definitions

* {forward}`TauCeti.ClassFunction.inductionProduct` $`f` $`g`: the induction product of class
  functions of $`S_m` and $`S_n`, a class function of $`S_{m+n}`.

## Main results

* {forward}`TauCeti.ofCharacter_ind_finSumPermHom_externalTensor`: the character of the
  representation induced from $`\rho \boxtimes \sigma` along the block embedding is the induction
  product $`\chi_{\rho} \circ \chi_{\sigma}`.
* {forward}`TauCeti.frobeniusCharacteristic_indClassFunction`: for a subgroup $`S` of $`S_n`, the
  Frobenius characteristic of a class function induced from $`S` is the average over $`S` of the
  power-sum products,
  $`ch(\operatorname{Ind}_S^{S_n} F) = (1 / |S|) \sum_{s \in S} F(s) p_{\rho(s)}`.
* {forward}`TauCeti.frobeniusCharacteristic_inductionProduct`: *the Frobenius characteristic is
  multiplicative*, $`ch(f \circ g) = ch(f) \cdot ch(g)`.

## References

* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Chapter I, Section 7,
  formula (7.3) and the proof of (7.4), where the characteristic map is shown to be a ring
  homomorphism for the induction product.
-/

public section

open Equiv MvPolynomial

namespace TauCeti

namespace ClassFunction

variable {k : Type*} [Semiring k] {m n : ℕ}

/-- The *induction product* of a class function {lean}`f` of $`S_m` and a class function {lean}`g`
of $`S_n`: the class function of $`S_{m+n}` induced from the block subgroup $`S_m \times S_n` by the
external product $`(\sigma, \tau) \mapsto f(\sigma) g(\tau)`. -/
noncomputable def inductionProduct (f : ClassFunction k (Perm (Fin m)))
    (g : ClassFunction k (Perm (Fin n))) : ClassFunction k (Perm (Fin (m + n))) :=
  Subgroup.indClassFunction (Perm.finSumPermHom m n).range
    (comap (Perm.finSumPermEquivRange m n).symm.toMonoidHom (externalProduct f g))

/-- The induction product is induced from the external product, transported to the block
subgroup along {name}`Equiv.Perm.finSumPermEquivRange`. -/
theorem inductionProduct_def (f : ClassFunction k (Perm (Fin m)))
    (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct f g =
      Subgroup.indClassFunction (Perm.finSumPermHom m n).range
        (comap (Perm.finSumPermEquivRange m n).symm.toMonoidHom (externalProduct f g)) :=
  (rfl)

/-- The induction product with the zero class function on the left is zero. -/
@[simp]
theorem inductionProduct_zero_left (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct (0 : ClassFunction k (Perm (Fin m))) g = 0 := by
  simp only [inductionProduct_def, externalProduct_zero_left, map_zero]

/-- The induction product with the zero class function on the right is zero. -/
@[simp]
theorem inductionProduct_zero_right (f : ClassFunction k (Perm (Fin m))) :
    inductionProduct f (0 : ClassFunction k (Perm (Fin n))) = 0 := by
  simp only [inductionProduct_def, externalProduct_zero_right, map_zero]

/-- The induction product is additive in its left factor. -/
@[simp]
theorem inductionProduct_add_left (f₁ f₂ : ClassFunction k (Perm (Fin m)))
    (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct (f₁ + f₂) g = inductionProduct f₁ g + inductionProduct f₂ g := by
  simp only [inductionProduct_def, externalProduct_add_left, map_add]

/-- The induction product is additive in its right factor. -/
@[simp]
theorem inductionProduct_add_right (f : ClassFunction k (Perm (Fin m)))
    (g₁ g₂ : ClassFunction k (Perm (Fin n))) :
    inductionProduct f (g₁ + g₂) = inductionProduct f g₁ + inductionProduct f g₂ := by
  simp only [inductionProduct_def, externalProduct_add_right, map_add]

/-- The induction product is linear in its left factor. -/
@[simp]
theorem inductionProduct_smul_left (c : k) (f : ClassFunction k (Perm (Fin m)))
    (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct (c • f) g = c • inductionProduct f g := by
  simp only [inductionProduct_def, externalProduct_smul_left, map_smul]

/-- Over a commutative semiring, the induction product is linear in its right factor. -/
@[simp]
theorem inductionProduct_smul_right {k : Type*} [CommSemiring k] (c : k)
    (f : ClassFunction k (Perm (Fin m))) (g : ClassFunction k (Perm (Fin n))) :
    inductionProduct f (c • g) = c • inductionProduct f g := by
  simp only [inductionProduct_def, externalProduct_smul_right, map_smul]

end ClassFunction

/-! ### Characters of block-induced representations -/

section Character

universe u

variable {k : Type u} [Field k] {m n : ℕ} {V W : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- *The character of a block-induced representation is the induction product of the
characters*: inducing the external tensor product $`\rho \boxtimes \sigma` along the block embedding
{lean}`Equiv.Perm.finSumPermHom m n` gives the class function $`\chi_{\rho} \circ \chi_{\sigma}`. -/
@[simp]
theorem ofCharacter_ind_finSumPermHom_externalTensor (ρ : Representation k (Perm (Fin m)) V)
    (σ : Representation k (Perm (Fin n)) W) :
    ClassFunction.ofCharacter
        (Representation.ind (Perm.finSumPermHom m n) (ρ.externalTensor σ)) =
      ClassFunction.inductionProduct (ClassFunction.ofCharacter ρ)
        (ClassFunction.ofCharacter σ) := by
  have he : MonoidHom.ofInjective (Perm.finSumPermHom_injective m n) =
      Perm.finSumPermEquivRange m n :=
    MulEquiv.ext fun p => Subtype.ext (by
      rw [MonoidHom.ofInjective_apply, Perm.coe_finSumPermEquivRange, Perm.finSumPermHom_apply])
  rw [ofCharacter_ind_of_injective (Perm.finSumPermHom_injective m n), he,
    ClassFunction.inductionProduct_def]
  congr 2
  refine Subtype.ext (funext fun p => ?_)
  rw [ClassFunction.ofCharacter_apply, Representation.char_externalTensor,
    ClassFunction.externalProduct_apply, ClassFunction.ofCharacter_apply,
    ClassFunction.ofCharacter_apply]

end Character

/-! ### The Frobenius characteristic of an induced class function -/

variable {σ : Type*} [Fintype σ]

/-- The coefficient of a monomial in the power-sum product of the cycle type, as a class function
of $`S_n`. -/
private noncomputable def coeffPsumPartClassFunction (n : ℕ) (d : σ →₀ ℕ) :
    ClassFunction ℂ (Perm (Fin n)) :=
  ⟨fun π => (psumPart σ ℂ π.partition).coeff d, ClassFunction.mem_iff.2 fun π c => by
    simp only [psumPart, Perm.parts_partition_conj]⟩

open scoped Classical in
/-- *The Frobenius characteristic of an induced class function* is the average over the
subgroup of the inducing class function weighted by the power-sum products of the cycle types:
for a subgroup {lean}`S` of $`S_n` and a class function {lean}`F` of {lean}`S`,
$`ch(\operatorname{Ind}_S^{S_n} F) = (1 / |S|) \sum_{s \in S} F(s) p_{\rho(s)}`. -/
theorem frobeniusCharacteristic_indClassFunction {n : ℕ} (h : n ≤ Fintype.card σ)
    (S : Subgroup (Perm (Fin n))) (F : ClassFunction ℂ S) :
    (frobeniusCharacteristic σ n h (Subgroup.indClassFunction S F) : MvPolynomial σ ℂ) =
      (Nat.card S : ℂ)⁻¹ • ∑ s : S, F.val s • psumPart σ ℂ (s : Perm (Fin n)).partition := by
  have hcard : (Nat.card (Perm (Fin n)) : ℂ) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hG : IsUnit (Nat.card (Perm (Fin n)) : ℂ) :=
    hcard ▸ (Nat.cast_ne_zero.mpr n.factorial_ne_zero).isUnit
  rw [frobeniusCharacteristic_eq_sum_psumPart]
  ext d
  -- Frobenius reciprocity against the class function `π ↦ [x^d] p_(ρ(π))`
  have hd := frobenius_reciprocity_classFunction hG F (coeffPsumPartClassFunction n d)
  simp only [coeffPsumPartClassFunction, psumPart, Perm.parts_partition_inv, hcard] at hd
  simpa only [psumPart, AddMonoidAlgebra.coeff_smul_apply, coeff_sum, smul_eq_mul, Finset.mul_sum,
    Subgroup.indClassFunction_apply] using hd

/-! ### Multiplicativity of the Frobenius characteristic -/

variable {m n : ℕ}

/-- *The Frobenius characteristic is multiplicative*: in an alphabet of at least $`m + n` letters,
the Frobenius characteristic of the induction product of class functions {lean}`f` of $`S_m` and
{lean}`g` of $`S_n` is the product of their Frobenius characteristics,
$`ch(f \circ g) = ch(f) \cdot ch(g)`. -/
@[simp]
theorem frobeniusCharacteristic_inductionProduct (h : m + n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Perm (Fin m))) (g : ClassFunction ℂ (Perm (Fin n))) :
    (frobeniusCharacteristic σ (m + n) h (ClassFunction.inductionProduct f g) :
        MvPolynomial σ ℂ) =
      (frobeniusCharacteristic σ m ((Nat.le_add_right m n).trans h) f : MvPolynomial σ ℂ) *
        frobeniusCharacteristic σ n ((Nat.le_add_left n m).trans h) g := by
  classical
  let e := Perm.finSumPermEquivRange m n
  rw [ClassFunction.inductionProduct_def, frobeniusCharacteristic_indClassFunction,
    Perm.card_range_finSumPermHom,
    frobeniusCharacteristic_eq_sum_psumPart, frobeniusCharacteristic_eq_sum_psumPart]
  -- transport the average over the block subgroup to `Sₘ × Sₙ`, where it splits as a product
  rw [Finset.sum_equiv e.toEquiv.symm (t := Finset.univ)
    (g := fun q : Perm (Fin m) × Perm (Fin n) =>
      (f.val q.1 * g.val q.2) • psumPart σ ℂ (Perm.finSumPerm q.1 q.2).partition)
    (fun _ => by simp) fun s _ => ?_]
  · simp only [Fintype.sum_prod_type, psumPart_partition_finSumPerm, smul_mul_smul_comm,
      Finset.sum_mul_sum, Nat.cast_mul, mul_inv]
  · obtain ⟨q, rfl⟩ := e.surjective s
    simp [e]

end TauCeti
