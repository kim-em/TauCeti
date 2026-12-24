/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Radicals and numerical quotients of small integral pairings

These examples test the separate left and right radicals of
{module}`TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic` and the hypotheses of their
functoriality in {module}`TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Functoriality`.

* A map of pairings need not descend to the numerical quotients. The pair $`f = \operatorname{id}`,
  $`g = 0` carries the zero pairing on $`\mathbb{Z}` to the product pairing $`(x, y) \mapsto xy`,
  yet $`f` sends the left radical $`\mathbb{Z}` of the zero pairing onto $`\mathbb{Z}`, which is not
  inside the left radical $`0` of the product. Here $`g` is not surjective, and surjectivity of the
  map on the other side is the hypothesis of
  {name}`TauCeti.leftRadical_le_comap_of_surjective_of_pairing`; dually on the right.
* The two radicals of a nonsymmetric pairing differ. For $`b(x, y) = x_0 y_1` on $`\mathbb{Z}^2`,
  the left radical is {forward_lean}`{x | x₀ = 0}` and the right radical is
  {forward_lean}`{y | y₁ = 0}`, while the symmetrization $`x_0 y_1 + x_1 y_0` has both radicals
  zero. A definition taking one radical for both sides, or the radicals of the symmetrization, gets
  this wrong.
* Zero radicals do not make a pairing perfect. The pairing $`(x, y) \mapsto 2xy` on $`\mathbb{Z}`
  has both radicals zero but is not a perfect pairing, since no $`x` satisfies $`2xy = y` for every
  $`y`.

The zero pairing and the product pairing of a unital algebra themselves are covered in general by
{name}`TauCeti.leftRadical_zero`, {name}`TauCeti.rightRadical_zero`, {name}`TauCeti.leftRadical_mul`
and {name}`TauCeti.rightRadical_mul`.

## References

Dancso--Licata, _Koszul algebras and flow lattices_, Section 3.1, for the distinction between the
left and right numerical quotients of a nonsymmetric pairing.
-/

public section

namespace TauCeti.NumericalQuotientExamples

/-! ### A pairing-preserving pair that does not descend -/

/-- *Preserving a pairing does not send left radical into left radical.* The identity and the zero
map carry the zero pairing on $`\mathbb{Z}` to the product pairing, but the identity does not send
the left radical $`\mathbb{Z}` of the zero pairing into the left radical $`0` of the product
pairing. -/
theorem not_forall_leftRadical_le_comap_of_pairing :
    ¬ ∀ (b c : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) (f g : ℤ →ₗ[ℤ] ℤ),
      (∀ x y, c (f x) (g y) = b x y) → leftRadical b ≤ (leftRadical c).comap f := by
  intro h
  have h₁ := h 0 (LinearMap.mul ℤ ℤ) LinearMap.id 0 (by simp) (x := 1) (by simp)
  simp at h₁

/-- *Preserving a pairing does not send right radical into right radical.* The zero map and the
identity carry the zero pairing on $`\mathbb{Z}` to the product pairing, but the identity does not
send the right radical $`\mathbb{Z}` of the zero pairing into the right radical $`0` of the product
pairing. -/
theorem not_forall_rightRadical_le_comap_of_pairing :
    ¬ ∀ (b c : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) (f g : ℤ →ₗ[ℤ] ℤ),
      (∀ x y, c (f x) (g y) = b x y) → rightRadical b ≤ (rightRadical c).comap g := by
  intro h
  have h₁ := h 0 (LinearMap.mul ℤ ℤ) 0 LinearMap.id (by simp) (x := 1) (by simp)
  simp at h₁

/-! ### A nonsymmetric pairing with different radicals -/

/-- The pairing $`b(x, y) = x_0 y_1` on $`\mathbb{Z}^2`. -/
def cornerPairing : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1)

@[simp]
theorem cornerPairing_apply (x y : Fin 2 → ℤ) : cornerPairing x y = x 0 * y 1 :=
  (rfl)

/-- The left radical of $`x_0 y_1` consists of the vectors with $`x_0 = 0`. -/
theorem mem_leftRadical_cornerPairing_iff (x : Fin 2 → ℤ) :
    x ∈ leftRadical cornerPairing ↔ x 0 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ (mem_leftRadical_iff _ x).mpr fun y ↦ by simp [hx]⟩
  simpa using (mem_leftRadical_iff _ x).mp hx (Pi.single 1 1)

/-- The right radical of $`x_0 y_1` consists of the vectors with $`y_1 = 0`. -/
theorem mem_rightRadical_cornerPairing_iff (y : Fin 2 → ℤ) :
    y ∈ rightRadical cornerPairing ↔ y 1 = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ (mem_rightRadical_iff _ y).mpr fun x ↦ by simp [hy]⟩
  simpa using (mem_rightRadical_iff _ y).mp hy (Pi.single 0 1)

/-- The left and right radicals of $`x_0 y_1` are different subgroups of $`\mathbb{Z}^2`. -/
theorem leftRadical_cornerPairing_ne_rightRadical :
    leftRadical cornerPairing ≠ rightRadical cornerPairing := by
  intro h
  have h₁ : (Pi.single 1 1 : Fin 2 → ℤ) ∈ leftRadical cornerPairing :=
    (mem_leftRadical_cornerPairing_iff _).mpr (by simp)
  rw [h, mem_rightRadical_cornerPairing_iff] at h₁
  simp at h₁

/-- The symmetrization $`x_0 y_1 + x_1 y_0` of {name}`cornerPairing` has trivial left radical. -/
theorem leftRadical_cornerPairing_add_flip :
    leftRadical (cornerPairing + cornerPairing.flip) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  have h₀ := (mem_leftRadical_iff _ x).mp hx (Pi.single 0 1)
  have h₁ := (mem_leftRadical_iff _ x).mp hx (Pi.single 1 1)
  simp only [LinearMap.add_apply, LinearMap.flip_apply, cornerPairing_apply] at h₀ h₁
  funext i
  fin_cases i <;> simp_all

/-- The symmetrization $`x_0 y_1 + x_1 y_0` of {name}`cornerPairing` has trivial right radical. -/
theorem rightRadical_cornerPairing_add_flip :
    rightRadical (cornerPairing + cornerPairing.flip) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_
  have h₀ := (mem_rightRadical_iff _ y).mp hy (Pi.single 0 1)
  have h₁ := (mem_rightRadical_iff _ y).mp hy (Pi.single 1 1)
  simp only [LinearMap.add_apply, LinearMap.flip_apply, cornerPairing_apply] at h₀ h₁
  funext i
  fin_cases i <;> simp_all

/-! ### Zero radicals without perfectness -/

/-- The pairing $`(x, y) \mapsto 2xy` on $`\mathbb{Z}` has trivial left radical. -/
theorem leftRadical_two_smul_mul : leftRadical ((2 : ℤ) • LinearMap.mul ℤ ℤ) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    simpa using (mem_leftRadical_iff _ x).mp hx 1

/-- The pairing $`(x, y) \mapsto 2xy` on $`\mathbb{Z}` has trivial right radical. -/
theorem rightRadical_two_smul_mul : rightRadical ((2 : ℤ) • LinearMap.mul ℤ ℤ) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
    simpa using (mem_rightRadical_iff _ y).mp hy 1

/-- *Zero radicals do not make a pairing perfect.* The pairing $`(x, y) \mapsto 2xy` on
$`\mathbb{Z}` is not a perfect pairing: the identity functional $`y \mapsto y` is not of the form
$`y \mapsto 2xy`. -/
theorem not_isPerfPair_two_smul_mul : ¬ ((2 : ℤ) • LinearMap.mul ℤ ℤ).IsPerfPair := by
  intro h
  obtain ⟨x, hx⟩ := h.bijective_left.surjective LinearMap.id
  have h₁ := LinearMap.congr_fun hx 1
  simp only [LinearMap.smul_apply, LinearMap.mul_apply', mul_one, smul_eq_mul,
    LinearMap.id_coe, id_eq] at h₁
  omega

end TauCeti.NumericalQuotientExamples
