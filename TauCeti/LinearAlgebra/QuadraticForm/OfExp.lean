/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic maps from exponentials of a biadditive form

Let $`H` be a subgroup of an abelian group $`G` with $`G / H` a torsion group (for instance finite),
$`\psi` a biadditive complex form on $`G`, and $`q` a function on $`G / H` with
$`q (x) = \exp (\psi (x, x))` for every representative $`x`. With $`n` the order of the class of
$`x`, $`n x \in H`, so $`q (x)^{n^2} = \exp (\psi (n x, n x)) = q (0) = 1`: every value of $`q` is a
root of unity, hence $`e^{2\pi i Q (x)}` for a class $`Q (x) \in \mathbb{Q}/\mathbb{Z}`
({name}`TauCeti.mem_range_expCircle_iff`). The function $`Q` is a $`\mathbb{Q}/\mathbb{Z}`-valued
quadratic map on $`G / H` ({forward}`TauCeti.exists_quadraticMap_expCircle_eq`). For any $`Q` with
$`e^{2\pi i Q} = q`, quadratic or not, the polar form of $`Q` corresponds to
$`\exp (\psi (x, y) + \psi (y, x))` ({forward}`TauCeti.expCircle_polar`).

## Main results

* {forward}`TauCeti.exists_quadraticMap_expCircle_eq`: $`q = e^{2\pi i Q}` for a
  $`\mathbb{Q}/\mathbb{Z}`-valued quadratic map $`Q` on $`G / H`.
* {forward}`TauCeti.expCircle_polar`:
  $`e^{2\pi i \operatorname{polar} Q (x, y)} = \exp (\psi (x, y) + \psi (y, x))`.
-/

public section

open Complex

namespace TauCeti

variable {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {ψ : G →+ G →+ ℂ} {q : G ⧸ H → ℂ}

/-- On a torsion quotient, every value of {lean}`q` is a value of {name}`expCircle`: it is a root of
unity. -/
private theorem exists_expCircle_eq (ht : IsAddTorsion (G ⧸ H)) (hq : ∀ x : G, q x = exp (ψ x x))
    (z : G ⧸ H) : ∃ r : AddCircle (1 : ℚ), expCircle r = q z := by
  induction z using QuotientAddGroup.induction_on with | H x =>
  set n : ℕ := addOrderOf (x : G ⧸ H)
  have hn : 0 < n := (ht _).addOrderOf_pos
  -- `n x ∈ H`, so `q (n x) = q (0) = 1`.
  have h0 : q ((n • x : G) : G ⧸ H) = 1 := by
    rw [QuotientAddGroup.mk_nsmul, addOrderOf_nsmul_eq_zero, ← QuotientAddGroup.mk_zero, hq]
    simp
  refine mem_range_expCircle_iff.mpr ⟨n * n, (Nat.mul_pos hn hn).ne', ?_⟩
  rw [← h0, hq, hq, ← exp_natCast_mul]
  congr 1
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
  push_cast
  ring

/-- *The polar form of an exponent of {lean}`q`.* If $`q (x) = \exp (\psi (x, x))` for every
representative {lean}`x` and $`e^{2\pi i Q} = q`, then
$`e^{2\pi i \operatorname{polar} Q (x, y)} = \exp (\psi (x, y) + \psi (y, x))`. -/
theorem expCircle_polar {Q : G ⧸ H → AddCircle (1 : ℚ)} (hq : ∀ x : G, q x = exp (ψ x x))
    (hQ : ∀ z, expCircle (Q z) = q z) (x y : G) :
    expCircle (QuadraticMap.polar Q (x : G ⧸ H) y) = exp (ψ x y + ψ y x) := by
  -- The character turns the polar form into a quotient of three values of `q`.
  have hdiv : expCircle (QuadraticMap.polar Q (x : G ⧸ H) y) =
      q ((x + y : G) : G ⧸ H) / q x / q y := by
    rw [QuadraticMap.polar, AddChar.map_sub_eq_div, AddChar.map_sub_eq_div,
      QuotientAddGroup.mk_add]
    simp only [hQ]
  simp only [hdiv, hq, ← exp_sub]
  congr 1
  simp only [map_add, AddMonoidHom.add_apply]
  ring

/-- *The exponential of a biadditive form on a torsion quotient comes from a quadratic map.* If
$`G / H` is a torsion group (for instance finite) and $`q (x) = \exp (\psi (x, x))` for every
representative $`x`, then $`q = e^{2\pi i Q}` for a $`\mathbb{Q}/\mathbb{Z}`-valued quadratic map
$`Q` on $`G / H`. -/
theorem exists_quadraticMap_expCircle_eq (ht : IsAddTorsion (G ⧸ H))
    (hq : ∀ x : G, q x = exp (ψ x x)) :
    ∃ Q : QuadraticMap ℤ (G ⧸ H) (AddCircle (1 : ℚ)), ∀ z, expCircle (Q z) = q z := by
  choose Q hQ using exists_expCircle_eq ht hq
  have hpolar := expCircle_polar hq hQ
  refine ⟨QuadraticMap.ofPolar Q (fun a z ↦ ?_) (fun x x' y ↦ ?_) (fun a x y ↦ ?_), hQ⟩
  · induction z using QuotientAddGroup.induction_on with | H x =>
    apply expCircle_injective
    -- Put the argument in constructor form, then evaluate `expCircle ∘ Q = q` everywhere.
    rw [← QuotientAddGroup.mk_zsmul, AddChar.map_zsmul_eq_zpow]
    simp only [hQ, hq, ← exp_intCast_mul]
    congr 1
    simp only [map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul, Int.cast_mul]
    ring
  · induction x using QuotientAddGroup.induction_on with | H x =>
    induction x' using QuotientAddGroup.induction_on with | H x' =>
    induction y using QuotientAddGroup.induction_on with | H y =>
    apply expCircle_injective
    rw [← QuotientAddGroup.mk_add, AddChar.map_add_eq_mul]
    simp only [hpolar, ← exp_add]
    congr 1
    simp only [map_add, AddMonoidHom.add_apply]
    ring
  · induction x using QuotientAddGroup.induction_on with | H x =>
    induction y using QuotientAddGroup.induction_on with | H y =>
    apply expCircle_injective
    rw [← QuotientAddGroup.mk_zsmul, AddChar.map_zsmul_eq_zpow]
    simp only [hpolar, ← exp_intCast_mul]
    congr 1
    simp only [map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul]
    ring

end TauCeti
