/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on complex characters

The values of a multiplicative character $`\chi` of a monoid with finitely many units are $`0` and
roots of unity, hence algebraic integers ({name}`MulChar.isIntegral_apply`). So they lie in the
field $`\mathbb{Q}^{alg} = \operatorname{algebraicClosure}(\mathbb{Q}, \mathbb{C})` of algebraic
numbers in $`\mathbb{C}`, and $`\chi` restricts to a character
{forward_lean (ns := MulChar)}`MulChar.toAlgebraicClosure χ` with values in $`\mathbb{Q}^{alg}`.
An automorphism $`\sigma` of $`\mathbb{Q}^{alg}` acts on complex characters
through their values: $`\sigma \cdot \chi` is this restriction followed by $`\sigma` and the
inclusion $`\mathbb{Q}^{alg} \subseteq \mathbb{C}`, so
$`(\sigma \cdot \chi)(a) = \sigma(\chi(a))`. This is an action by group automorphisms. It is defined
by $`\sigma` alone, not by a choice of an extension of $`\sigma` to $`\mathbb{C}`; every such
extension $`\tau` gives the same character $`\tau \circ \chi`
({forward}`MulChar.smul_eq_ringHomComp`), and one exists
({forward}`MulChar.exists_ringEquiv_smul_eq_ringHomComp`).

## Main definitions

* {forward}`MulChar.toAlgebraicClosure`: a complex character of a monoid with finitely many units,
  with values in $`\mathbb{Q}^{alg}`.
* {forward}`MulChar.instMulDistribMulActionAlgEquivAlgebraicClosure`: the action of
  {lean}`algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ` on the complex characters of a monoid
  with finitely many units.

## Main results

* {forward}`MulChar.apply_mem_algebraicClosure`: the values of a complex character are algebraic.
* {forward}`MulChar.ringHomComp_toAlgebraicClosure_algebraMap`: including the values of
  {forward_lean (ns := MulChar)}`MulChar.toAlgebraicClosure χ` back into $`\mathbb{C}` recovers
  $`\chi`.
* {forward}`MulChar.smul_apply`: $`(\sigma \cdot \chi)(a) = \sigma(\chi(a))`.
* {forward}`MulChar.smul_eq_ringHomComp`: $`\sigma \cdot \chi = \tau \circ \chi` for every ring
  endomorphism $`\tau` of $`\mathbb{C}` extending $`\sigma`.
* {forward}`MulChar.exists_ringEquiv_smul_eq_ringHomComp`: $`\sigma` extends to an automorphism
  $`\tau` of $`\mathbb{C}`, and then $`\sigma \cdot \chi = \tau \circ \chi` for every complex
  character $`\chi`.
-/

public section

universe u

namespace MulChar

variable {M : Type*} [CommMonoid M] [Finite Mˣ]

/-- The values of a complex character of a monoid with finitely many units are algebraic. -/
theorem apply_mem_algebraicClosure (χ : MulChar M ℂ) (a : M) : χ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr ((χ.isIntegral_apply a).tower_top (A := ℚ)).isAlgebraic

/-- A complex character of a monoid with finitely many units, with values in the algebraic
numbers $`\mathbb{Q}^{alg} \subseteq \mathbb{C}`. -/
def toAlgebraicClosure (χ : MulChar M ℂ) : MulChar M (algebraicClosure ℚ ℂ) where
  toFun a := ⟨χ a, χ.apply_mem_algebraicClosure a⟩
  map_one' := Subtype.ext χ.map_one
  map_mul' a b := Subtype.ext (χ.map_mul a b)
  map_nonunit' _ ha := Subtype.ext (χ.map_nonunit ha)

/-- The values of {lean}`MulChar.toAlgebraicClosure χ` are those of {lean}`χ`. -/
@[simp]
theorem coe_toAlgebraicClosure_apply (χ : MulChar M ℂ) (a : M) :
    (χ.toAlgebraicClosure a : ℂ) = χ a :=
  (rfl)

/-- Including the values of {lean}`MulChar.toAlgebraicClosure χ` back into $`\mathbb{C}` recovers
{lean}`χ`. -/
@[simp]
theorem ringHomComp_toAlgebraicClosure_algebraMap (χ : MulChar M ℂ) :
    χ.toAlgebraicClosure.ringHomComp (algebraMap (algebraicClosure ℚ ℂ) ℂ) = χ :=
  ext fun a ↦ by
    rw [ringHomComp_apply, IntermediateField.algebraMap_apply, coe_toAlgebraicClosure_apply]

/-- The trivial character restricts to the trivial character. -/
@[simp]
theorem toAlgebraicClosure_one : (1 : MulChar M ℂ).toAlgebraicClosure = 1 :=
  ext fun _ ↦ Subtype.ext (by simp)

/-- Restricting the values to $`\mathbb{Q}^{alg}` is multiplicative. -/
@[simp]
theorem toAlgebraicClosure_mul (χ χ' : MulChar M ℂ) :
    (χ * χ').toAlgebraicClosure = χ.toAlgebraicClosure * χ'.toAlgebraicClosure :=
  ext fun _ ↦ Subtype.ext (by simp)

/-- *Galois conjugation of complex characters.* An automorphism $`\sigma` of
$`\mathbb{Q}^{alg} \subseteq \mathbb{C}` sends a character $`\chi` to the character with values
$`\sigma(\chi(a))`: the restriction of $`\chi` to $`\mathbb{Q}^{alg}`, followed by $`\sigma` and the
inclusion $`\mathbb{Q}^{alg} \subseteq \mathbb{C}`. -/
noncomputable instance instSMulAlgEquivAlgebraicClosure :
    SMul (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (MulChar M ℂ) :=
  ⟨fun σ χ ↦ (χ.toAlgebraicClosure.ringHomComp (σ : algebraicClosure ℚ ℂ →+* _)).ringHomComp
    (algebraMap (algebraicClosure ℚ ℂ) ℂ)⟩

/-- $`\sigma \cdot \chi` is the restriction of {lean}`χ` to $`\mathbb{Q}^{alg}`, followed by
{lean}`σ` and the inclusion into $`\mathbb{C}`. -/
theorem smul_def (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (χ : MulChar M ℂ) :
    σ • χ = (χ.toAlgebraicClosure.ringHomComp (σ : algebraicClosure ℚ ℂ →+* _)).ringHomComp
      (algebraMap (algebraicClosure ℚ ℂ) ℂ) :=
  (rfl)

/-- The values of $`\sigma \cdot \chi` are the conjugates by {lean}`σ` of the values of {lean}`χ`.
-/
@[simp]
theorem smul_apply (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (χ : MulChar M ℂ)
    (a : M) : (σ • χ) a = σ (χ.toAlgebraicClosure a) := by
  rw [smul_def, ringHomComp_apply, ringHomComp_apply, IntermediateField.algebraMap_apply,
    RingHom.coe_coe]

/-- The values of $`\sigma \cdot \chi` in $`\mathbb{Q}^{alg}` are the conjugates by {lean}`σ` of
those of {lean}`χ`. -/
@[simp]
theorem toAlgebraicClosure_smul (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : MulChar M ℂ) :
    (σ • χ).toAlgebraicClosure =
      χ.toAlgebraicClosure.ringHomComp (σ : algebraicClosure ℚ ℂ →+* _) :=
  ext fun _ ↦ Subtype.ext (by simp)

/-- *The Galois action on complex characters* is an action by group automorphisms. -/
noncomputable instance instMulDistribMulActionAlgEquivAlgebraicClosure :
    MulDistribMulAction (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (MulChar M ℂ) where
  one_smul χ := ext fun u ↦ by
    simp only [smul_apply, AlgEquiv.one_apply, coe_toAlgebraicClosure_apply]
  mul_smul σ τ χ := ext fun u ↦ by
    simp only [smul_apply, toAlgebraicClosure_smul, ringHomComp_apply, RingHom.coe_coe,
      AlgEquiv.mul_apply]
  smul_one σ := by
    simp only [smul_def, toAlgebraicClosure_one, ringHomComp_one]
  smul_mul σ χ χ' := by
    simp only [smul_def, toAlgebraicClosure_mul, ringHomComp_mul]

/-- The conjugate $`\sigma \cdot \chi` is {lean}`χ` composed with any ring endomorphism of
$`\mathbb{C}` extending {lean}`σ`. -/
theorem smul_eq_ringHomComp (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : MulChar M ℂ) {τ : ℂ →+* ℂ} (hτ : ∀ x : algebraicClosure ℚ ℂ, τ x = σ x) :
    σ • χ = χ.ringHomComp τ :=
  ext fun u ↦ by
    rw [smul_apply, ringHomComp_apply, ← coe_toAlgebraicClosure_apply χ, hτ]

/-- *Galois conjugation through $`\mathbb{C}`.* An automorphism {lean}`σ` of
$`\mathbb{Q}^{alg} \subseteq \mathbb{C}` extends to a ring automorphism $`\tau` of $`\mathbb{C}`,
and then $`\sigma \cdot \chi = \tau \circ \chi` for every complex character $`\chi` of a monoid with
finitely many units. -/
theorem exists_ringEquiv_smul_eq_ringHomComp
    (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) :
    ∃ τ : ℂ ≃+* ℂ, (∀ x : algebraicClosure ℚ ℂ, τ x = σ x) ∧
      ∀ {M : Type u} [CommMonoid M] [Finite Mˣ] (χ : MulChar M ℂ),
        σ • χ = χ.ringHomComp τ := by
  obtain ⟨τ, hτ⟩ := σ.toRingEquiv.exists_ringEquiv_apply_algebraMap (Ω := ℂ)
  have hτ' (x : algebraicClosure ℚ ℂ) : τ x = σ x := by
    simpa only [IntermediateField.algebraMap_apply, AlgEquiv.coe_toRingEquiv] using hτ x
  exact ⟨τ, hτ', fun χ ↦ smul_eq_ringHomComp σ χ fun x ↦ by
    rw [RingHom.coe_coe, hτ']⟩

end MulChar
