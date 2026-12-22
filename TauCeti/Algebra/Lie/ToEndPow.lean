/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module
-- Non-public: the associative commutator identities that the formulas below are images of.
import TauCeti.Algebra.Lie.Sl2.Associative
import scripts.DocRoles

set_option doc.verso true

/-!
# Moving a bracket past the powers of an action

Let $`L` be a Lie algebra over a commutative ring $`R` acting on a module $`M`, and write $`Z` for
the action {name}`LieModule.toEnd` applied to $`R`, $`L`, $`M` and $`z` of an element $`z : L`. This
file computes $`[e, Z^k(w)]` in two cases: when $`[e, z]` commutes with $`z`, and when $`h = [e, z]`
satisfies $`[h, z] = -2 z`, as for the raising and lowering elements of an $`sl_2`-triple, and $`w`
is an eigenvector of $`h`.

* If $`[e, z] = y` and $`[y, z] = 0`, then $`[e, Z^k(w)] = Z^k([e, w]) + k [y, Z^{k-1}(w)]`; in
  particular, if $`[e, z] = 0`, then $`[e, Z^k(w)] = Z^k([e, w])`.
* If $`[e, f] = h` and $`[h, f] = -2 f`, as for an $`sl_2`-triple $`(h, e, f)`, and $`w` is an
  eigenvector of $`h` of eigenvalue $`c`, then
  $`[e, F^p(w)] = F^p([e, w]) + p (c - p + 1) F^{p-1}(w)`.

At $`k = 0` the natural-number subtraction $`k - 1` truncates, but the term it occurs in then has
coefficient zero.

Both formulas are images under $`\operatorname{toEnd} : L \to \operatorname{End}(M)` of identities
in an associative ring, {name}`TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq`
and {name}`TauCeti.Sl2.e_mul_f_pow_succ`, evaluated at $`w`. The second is the basic computation of
the representation theory of $`sl_2`;
{name}`IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f` is its case of a primitive vector,
where $`[e, w] = 0`. Here $`w` is an arbitrary eigenvector of $`h`, not necessarily a primitive
vector, as is needed when the powers of $`F` are applied after other operators, as in the singular
vectors of Verma modules.

## Main results

* {forward}`TauCeti.lie_pow_toEnd_of_lie_eq`: the commutator formula when $`[e, z]` commutes with
  $`z`.
* {forward}`TauCeti.lie_pow_toEnd_of_lie_eq_zero`: an element commuting with $`z` commutes with the
  powers of its action.
* {forward}`TauCeti.lie_pow_toEnd_of_lie_eq_smul`: the $`sl_2` commutator formula for an arbitrary
  eigenvector of $`h`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §7.2.
-/

public section

open LieModule

-- The bracket of `Module.End R M` is the ring commutator, through which `toEnd` is a Lie morphism.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- *Moving {lean}`e` past the powers of {lean}`z` when {lean}`⁅e, z⁆` commutes with {lean}`z`.* If
{lean}`⁅e, z⁆ = y` and {lean}`⁅y, z⁆ = 0`, then $`[e, Z^k(w)] = Z^k([e, w]) + k [y, Z^{k-1}(w)]`,
where $`Z = \operatorname{toEnd}(R, L, M, z)`. -/
theorem lie_pow_toEnd_of_lie_eq {e y z : L} (hez : ⁅e, z⁆ = y) (hyz : ⁅y, z⁆ = 0) (w : M)
    (k : ℕ) : ⁅e, (toEnd R L M z ^ k) w⁆ =
      (toEnd R L M z ^ k) ⁅e, w⁆ + (k : R) • ⁅y, (toEnd R L M z ^ (k - 1)) w⁆ := by
  have hxy : toEnd R L M e * toEnd R L M z = toEnd R L M z * toEnd R L M e + toEnd R L M y := by
    rw [← hez, LieHom.map_lie, Ring.lie_def]
    abel
  have hcomm : Commute (toEnd R L M z) (toEnd R L M y) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, ← lie_skew, hyz, neg_zero, map_zero]
  have h := LinearMap.congr_fun
    (Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hxy hcomm k) w
  rw [(hcomm.pow_left (k - 1)).eq] at h
  simpa only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, toEnd_apply_apply,
    Nat.cast_smul_eq_nsmul] using h

/-- *An element commuting with {lean}`z` commutes with the powers of its action.* If
{lean}`⁅e, z⁆ = 0`, then $`[e, Z^k(w)] = Z^k([e, w])`, where
$`Z = \operatorname{toEnd}(R, L, M, z)`.
-/
theorem lie_pow_toEnd_of_lie_eq_zero {e z : L} (hez : ⁅e, z⁆ = 0) (w : M) (k : ℕ) :
    ⁅e, (toEnd R L M z ^ k) w⁆ = (toEnd R L M z ^ k) ⁅e, w⁆ := by
  simpa using lie_pow_toEnd_of_lie_eq (R := R) hez (zero_lie z) w k

/-- *The $`sl_2` commutator formula.* If {lean}`⁅e, f⁆ = h` and $`[h, f] = -2 f`, and {lean}`w` is
an eigenvector of {lean}`h` of eigenvalue {lean}`c`, then
$`[e, F^p(w)] = F^p([e, w]) + p (c - p + 1) F^{p-1}(w)`, where
$`F = \operatorname{toEnd}(R, L, M, f)`.
-/
theorem lie_pow_toEnd_of_lie_eq_smul {e f h : L} (hef : ⁅e, f⁆ = h)
    (hhf : ⁅h, f⁆ = (-2 : R) • f) {w : M} {c : R} (hw : ⁅h, w⁆ = c • w) :
    ∀ p : ℕ, ⁅e, (toEnd R L M f ^ p) w⁆ =
      (toEnd R L M f ^ p) ⁅e, w⁆ + ((p : R) * (c - p + 1)) • (toEnd R L M f ^ (p - 1)) w
  | 0 => by simp
  | p + 1 => by
    have hef' : toEnd R L M e * toEnd R L M f - toEnd R L M f * toEnd R L M e =
        toEnd R L M h := by
      rw [← Ring.lie_def, ← LieHom.map_lie, hef]
    have hhf' : toEnd R L M h * toEnd R L M f - toEnd R L M f * toEnd R L M h =
        -(2 • toEnd R L M f) := by
      rw [← Ring.lie_def, ← LieHom.map_lie, hhf, map_smul]
      module
    have key := LinearMap.congr_fun (Sl2.e_mul_f_pow_succ hef' hhf' p) w
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      natCast_apply_eq_smul, toEnd_apply_apply, hw, map_sub, map_smul, map_nsmul] at key
    rw [key, Nat.add_sub_cancel]
    push_cast
    module

end TauCeti
