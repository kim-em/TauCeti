/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic
-- Private: `CliffordAlgebra.finrank_even` and `CliffordAlgebra.finrank_evenOdd` are used only
-- inside proofs; they are not named by an exported statement.
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The dimensions of the half-spin summands

{name}`TauCeti.spinRep` realizes the spinor module of a polarized quadratic space $`(V, Q)` on the
exterior algebra $`S = \bigwedge^{\bullet} W` of the isotropic summand $`W` of the polarization, and
{name}`TauCeti.spinPlus` and {name}`TauCeti.spinMinus` cut it into its even and odd halves. This
file counts those halves.

The count of $`S` itself needs nothing new: it is {name}`TauCeti.ExteriorAlgebra.finrank_eq_two_pow`
read on the module $`\bigwedge^{\bullet} W` that carries the spin representation, giving
$`\dim S = 2^{\dim W}`. The count of the two halves is not a formality, because
$`\bigwedge^{\bullet} W` is the Clifford algebra of the _zero_ form, where the classical argument —
multiply by an anisotropic vector, which is odd and invertible — has nothing to multiply by. The odd
invertible operator is instead multiplication corrected by a contraction, Mathlib's
{name}`CliffordAlgebra.changeFormAux`, turned into an automorphism of the grading in
{module}`TauCeti.LinearAlgebra.CliffordAlgebra.ParitySwap`; here the count it yields,
{name}`CliffordAlgebra.finrank_evenOdd`, is only consumed. So each half is exactly half of $`S`, of
dimension $`2^{\dim W - 1}` — the dimension of a half-spin representation.

For $`W = 0` the spinor module is the ground field, sitting entirely in the even half, and there is
no half-spin splitting to speak of. The even half still has dimension $`1 = 2^{0 - 1}` by truncated
subtraction, so {forward}`TauCeti.finrank_spinPlus` needs no hypothesis, whereas the odd half is
$`0` and {forward}`TauCeti.finrank_spinMinus` requires $`W \ne \bot`.

A polarization also fixes $`\dim W` in terms of $`\dim V`, by the dimension count that comes with
the polarization data itself ({module}`TauCeti.RepresentationTheory.Spin.Polarization.Basic`):
$`\dim W = l` both in even dimension $`2l`, the type $`D_l` case, where the remainder of the
polarization vanishes ({name}`TauCeti.SpinPolarizationData.line_eq_bot_of_even_finrank`) so that the
two halves are subrepresentations of dimension $`2^{l - 1}`, and in odd dimension $`2l + 1`, the
type $`B_l` case, where the remainder is a line, the splitting is not one of representations (see
{module}`TauCeti.RepresentationTheory.Spin.HalfSpin.Basic`) and the spin module of dimension $`2^l`
is the one that matters.

## Main results

* {forward}`TauCeti.finrank_spinPlus` and {forward}`TauCeti.finrank_spinMinus`: *each half-spin
  summand has dimension $`2^{\dim W - 1}`.*

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), §20.1: the spin module
  $`S = \bigwedge^{\bullet} W` of dimension $`2^l` and its half-spin summands $`S^+`, $`S^-` of
  dimension $`2^{l-1}`.
-/

public section

open Module CliffordAlgebra

namespace TauCeti

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q) [FiniteDimensional K P.W]

/-- *The even half-spin summand has dimension $`2^{\dim W - 1}`.*

Half the dimension $`2^{\dim W}` of the spinor module $`\bigwedge^{\bullet} W`, so $`2^{l - 1}` for
a polarization of a $`2l`-dimensional space, where $`\dim W = l` by
{name}`TauCeti.SpinPolarizationData.finrank_W_eq_of_finrank_eq_two_mul`. In the degenerate case
$`W = \bot` the spinor module $`\bigwedge^{\bullet} W = K` is entirely even, of dimension
$`1 = 2^{0 - 1}` by truncated subtraction. -/
theorem finrank_spinPlus :
    finrank K (spinPlus Q P) = 2 ^ (finrank K P.W - 1) := by
  rw [spinPlus_def]
  -- `finrank_even` is about the type of `even`, which is that of `(even _).toSubmodule` by
  -- definition of `Subalgebra.toSubmodule`.
  exact (LinearEquiv.ofEq _ _ (even_toSubmodule (0 : QuadraticForm K P.W))).finrank_eq.symm.trans
    (finrank_even _)

/-- *The odd half-spin summand has dimension $`2^{\dim W - 1}`*, the same as the even one:
{name}`TauCeti.finrank_spinPlus` for the other parity. -/
theorem finrank_spinMinus (hW : P.W ≠ ⊥) :
    finrank K (spinMinus Q P) = 2 ^ (finrank K P.W - 1) := by
  have : Nontrivial P.W := Submodule.nontrivial_iff_ne_bot.2 hW
  rw [spinMinus_def]
  exact finrank_evenOdd 0 1

end TauCeti
