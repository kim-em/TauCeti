/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Residues modulo $`m \cdot n` as pairs of residues modulo $`m` and $`n`

For $`m, n \ne 0`, every residue modulo $`m \cdot n` is $`a + m \cdot b` for unique residues $`a`
modulo $`m` and $`b` modulo $`n`, read through their canonical representatives: the mixed-radix
digits of the representative in $`[0, m \cdot n)`. This is an equivalence of types, not of rings:
the digit $`b` is not additive in the residue. At $`m = n = p` it is the form in which the residues
modulo $`p \cdot p` are counted fibrewise over their reduction modulo $`p`, for instance in local
density computations for polynomials. For a composite length $`m \cdot n` it is the input reindexing
of the Cooley–Tukey splitting of the discrete Fourier transform.

## Main definitions

* {forward}`TauCeti.zmodAddMulEquiv` applied to $`m` and $`n`: the equivalence
  $`(a, b) \mapsto a + m \cdot b` from {forward_lean}`ZMod m × ZMod n` to
  {forward_lean}`ZMod (m * n)`. It takes moduli rather than {name}`ZMod` values, so it is not dot
  notation on {name}`ZMod` and lives in the TauCeti namespace.
* {forward}`TauCeti.zmodSqPairEquiv` applied to $`p` and $`n`: tuples of $`n` residues modulo $`p^2`
  as pairs of tuples of residues modulo $`p`, through
  $`(a, b) \mapsto \operatorname{val}(a) + p \cdot \operatorname{val}(b)` in each slot.

## Main results

* {forward}`TauCeti.val_zmodAddMulEquiv`: the representative of $`a + m \cdot b` is
  $`\operatorname{val}(a) + m \cdot \operatorname{val}(b)`.
* {forward}`TauCeti.zmodAddMulEquiv_symm_apply`: the inverse sends $`x` to the digits
  $`(\operatorname{val}(x) \bmod m, \operatorname{val}(x) / m)` of its representative.
* {forward}`TauCeti.val_zmodSqPairEquiv_apply`: the representative of slot $`i` of
  {forward}`TauCeti.zmodSqPairEquiv` applied to $`p`, $`n` and $`(a, b)` is
  $`\operatorname{val}(a(i)) + p \cdot \operatorname{val}(b(i))`.
-/

public section

namespace TauCeti

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- A residue $`a + m \cdot b` modulo $`m \cdot n` built from the canonical lifts of residues
{lean}`a` modulo {lean}`m` and {lean}`b` modulo {lean}`n` has canonical lift
{lean}`a.val + m * b.val`. -/
private theorem val_natCast_val_add_mul_val (a : ZMod m) (b : ZMod n) :
    ((a.val + m * b.val : ℕ) : ZMod (m * n)).val = a.val + m * b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := a.val_lt
  have := b.val_lt
  nlinarith

variable (m n) in
/-- A residue modulo $`m \cdot n` is $`a + m \cdot b` for unique residues $`a` modulo {lean}`m` and
$`b` modulo {lean}`n`, read through their canonical lifts. -/
noncomputable def zmodAddMulEquiv : ZMod m × ZMod n ≃ ZMod (m * n) :=
  Equiv.ofBijective (fun x => ((x.1.val + m * x.2.val : ℕ) : ZMod (m * n))) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, by simp [ZMod.card]⟩
    have h' := congrArg ZMod.val h
    simp only [val_natCast_val_add_mul_val] at h'
    have hm : 0 < m := Nat.pos_of_neZero m
    have h₁ : x.1.val = y.1.val := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using
        congrArg (· % m) h'
    have h₂ : x.2.val = y.2.val := by
      simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _)] using
        congrArg (· / m) h'
    exact Prod.ext (ZMod.val_injective _ h₁) (ZMod.val_injective _ h₂)

/-- {lean}`TauCeti.zmodAddMulEquiv m n` sends $`(a, b)` to the cast of
$`\operatorname{val}(a) + m \cdot \operatorname{val}(b)`. -/
theorem zmodAddMulEquiv_apply (x : ZMod m × ZMod n) :
    zmodAddMulEquiv m n x = ((x.1.val + m * x.2.val : ℕ) : ZMod (m * n)) := by
  rw [zmodAddMulEquiv, Equiv.ofBijective_apply]

/-- The canonical representative of {lean}`TauCeti.zmodAddMulEquiv m n` applied to $`(a, b)` is
$`\operatorname{val}(a) + m \cdot \operatorname{val}(b)`. -/
@[simp]
theorem val_zmodAddMulEquiv (x : ZMod m × ZMod n) :
    (zmodAddMulEquiv m n x).val = x.1.val + m * x.2.val :=
  val_natCast_val_add_mul_val x.1 x.2

/-- The inverse of {lean}`TauCeti.zmodAddMulEquiv m n` reads off the digits of the canonical
representative: $`x \mapsto (\operatorname{val}(x) \bmod m, \operatorname{val}(x) / m)`. -/
@[simp]
theorem zmodAddMulEquiv_symm_apply (x : ZMod (m * n)) :
    (zmodAddMulEquiv m n).symm x = (((x.val % m : ℕ) : ZMod m), ((x.val / m : ℕ) : ZMod n)) := by
  have hdiv : x.val / m < n := Nat.div_lt_of_lt_mul x.val_lt
  have hmod : x.val % m < m := Nat.mod_lt _ (Nat.pos_of_neZero m)
  rw [Equiv.symm_apply_eq]
  refine ZMod.val_injective _ ?_
  rw [val_zmodAddMulEquiv, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmod,
    Nat.mod_eq_of_lt hdiv, Nat.mod_add_div]

/-- Tuples of {lean}`n` residues modulo $`p^2` as pairs $`(a, b)` of tuples of residues modulo
{lean}`p`: the residue in slot $`i` is the class of
$`\operatorname{val}(a(i)) + p \cdot \operatorname{val}(b(i))`. -/
noncomputable def zmodSqPairEquiv (p n : ℕ) [NeZero p] :
    (Fin n → ZMod p) × (Fin n → ZMod p) ≃ (Fin n → ZMod (p ^ 2)) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (zmodAddMulEquiv p p).trans (ZMod.ringEquivCongr (sq p).symm).toEquiv)

/-- The canonical representative of slot {lean}`i` of {forward}`TauCeti.zmodSqPairEquiv` applied to
$`p`, $`n` and $`(a, b)` is $`\operatorname{val}(a(i)) + p \cdot \operatorname{val}(b(i))`. -/
@[simp]
theorem val_zmodSqPairEquiv_apply [NeZero p] {n : ℕ} (ab : (Fin n → ZMod p) × (Fin n → ZMod p))
    (i : Fin n) : (zmodSqPairEquiv p n ab i).val = (ab.1 i).val + p * (ab.2 i).val := by
  simp [zmodSqPairEquiv, ZMod.ringEquivCongr_val]

end TauCeti
