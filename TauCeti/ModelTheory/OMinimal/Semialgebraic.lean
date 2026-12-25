/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.ModelTheory.OMinimal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Semialgebraic sets in o-minimal structures

Let $`R` be a commutative ring carrying a linear order, which need not be compatible with the ring
operations, and let $`S` be an o-minimal structure on $`R` in which the graphs
$`\{x \in R^3 \mid x(2) = x(0) + x(1)\}` and $`\{x \in R^3 \mid x(2) = x(0) \cdot x(1)\}` of
addition and multiplication are definable. Then every semialgebraic subset of $`R^n` is definable in
$`S`. Since the semialgebraic subsets of $`\mathbb{R}^n` are themselves the definable sets of an
o-minimal structure
({name (scope := "TauCeti.Geometry.RealAlgebraic.Semialgebraic.OMinimal")}`TauCeti.exists_oMinimalStructure_isSemialgebraic`),
they form the smallest o-minimal expansion of the real field.

Definable functions are closed under addition and multiplication
({name}`TauCeti.OMinimalStructure.DefinableFunOn.add`,
{name}`TauCeti.OMinimalStructure.DefinableFunOn.mul`), so the evaluation $`x \mapsto p(x)` of a
polynomial is definable, by induction on $`p`. The zero set $`\{p = 0\}` and the positivity set
$`\{0 < p\}` are the preimages under this function of the definable sets $`\{0\}` and $`(0, \infty)`
of $`R`, and the semialgebraic sets form the algebra of sets they generate. No step uses
compatibility of the order with the ring operations.

## Main results

* {forward}`TauCeti.OMinimalStructure.definableFunOn_eval`: polynomial functions are definable.
* {forward}`TauCeti.OMinimalStructure.definable_of_isSemialgebraic`: semialgebraic sets are
  definable.

## References

L. van den Dries, _Tame Topology and o-minimal Structures_, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 1, §2 and Chapter 2.
-/

public section

open MvPolynomial Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] {S : OMinimalStructure R} {m : ℕ}

section CommSemiring

variable [CommSemiring R] (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
  (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
include hadd hmul

/-- If the graphs of addition and multiplication are definable, then every polynomial function
$`x \mapsto p(x)` on $`R^m` is definable. -/
theorem definableFunOn_eval (p : MvPolynomial (Fin m) R) :
    S.DefinableFunOn (fun x => eval x p) univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using definableFunOn_const (S.definable_univ m) a
  | add p q hp hq => simpa using hp.add hadd hq
  | mul_X p i hp => simpa using hp.mul hmul (definableFunOn_apply (S.definable_univ m) i)

/-- If the graphs of addition and multiplication are definable, then the zero set of every
polynomial is definable. -/
theorem definable_setOf_eval_eq_zero (p : MvPolynomial (Fin m) R) :
    S.Definable m {x | eval x p = 0} := by
  simpa [preimage] using (definableFunOn_eval hadd hmul p).definable_inter_preimage (B := {0})
    (by simp)

/-- If the graphs of addition and multiplication are definable, then the positivity set of every
polynomial is definable. -/
theorem definable_setOf_eval_pos (p : MvPolynomial (Fin m) R) :
    S.Definable m {x | 0 < eval x p} := by
  have hpos : S.Definable 1 {y : Fin 1 → R | y 0 ∈ Ioi 0} :=
    S.definable_one_iff.mpr ⟨∅, {(((0 : R) : WithBot R), ⊤)}, by ext; simp⟩
  simpa [preimage] using (definableFunOn_eval hadd hmul p).definable_inter_preimage hpos

end CommSemiring

/-- *Semialgebraic sets are definable in every o-minimal structure with definable ring
operations.* Over a commutative ring carrying a linear order, which need not be compatible with
the ring operations, an o-minimal structure in which the graphs of addition and multiplication are
definable contains every semialgebraic set. -/
theorem definable_of_isSemialgebraic [CommRing R] (S : OMinimalStructure R)
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {n : ℕ} {s : Set (Fin n → R)} (hs : IsSemialgebraic s) : S.Definable n s :=
  setOf_isSemialgebraic_subset (S.isSetAlgebra n) (definable_setOf_eval_eq_zero hadd hmul)
    (definable_setOf_eval_pos hadd hmul) hs

end TauCeti.OMinimalStructure
