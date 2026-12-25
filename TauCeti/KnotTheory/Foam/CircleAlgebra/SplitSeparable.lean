/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Idempotents
import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder

set_option doc.verso true

/-!
# The split separable circle algebra

The circle algebra of a polynomial $`P` over a commutative ring $`R` is $`R[x]/(P)`, that is
{name}`AdjoinRoot` of $`P`. When $`P` is split separable with roots
$`\operatorname{roots} : \operatorname{Fin}(N) \to R`, that is
$`P = \prod_i (X - C(\operatorname{roots}(i)))` and the differences
$`\operatorname{roots}(i) - \operatorname{roots}(j)` of distinct roots are units, evaluation at the
roots is an $`R`-algebra isomorphism $`R[x]/(P) \simeq R^N`. This is the Chinese remainder theorem
for the pairwise coprime linear factors, {name}`AdjoinRoot.equivPiOfPairwiseIsUnitSub`. The
preimages of the standard idempotents of $`R^N` are a complete system of orthogonal idempotents
$`e_i` of $`R[x]/(P)`, and $`x \cdot e_i = \operatorname{roots}(i) \cdot e_i`.

## Main definitions

* {forward}`TauCeti.IsSplitSeparable`: $`P` is split separable with roots
  $`\operatorname{roots} : \operatorname{Fin}(N) \to R`.
* {forward}`TauCeti.IsSplitSeparable.evalAlgHom`: evaluation at the roots, an $`R`-algebra
  homomorphism $`R[x]/(P) \to R^N`.
* {forward}`TauCeti.IsSplitSeparable.equivPi`: evaluation at the roots, as an $`R`-algebra
  isomorphism.
* {forward}`TauCeti.IsSplitSeparable.idempotent`: the idempotent of $`R[x]/(P)` at the root
  $`\operatorname{roots}(i)`.

## Main statements

* {forward}`TauCeti.IsSplitSeparable.evalAlgHom_bijective`: evaluation at the roots is bijective.
* {forward}`TauCeti.IsSplitSeparable.toAlgHom_equivPi`: the isomorphism is the evaluation at the
  roots.
* {forward}`TauCeti.IsSplitSeparable.completeOrthogonalIdempotents_idempotent`: the idempotents at
  the roots are a complete system of orthogonal idempotents.
* {forward}`TauCeti.IsSplitSeparable.root_mul_idempotent`:
  $`x \cdot e_i = \operatorname{roots}(i) \cdot e_i`.

## References

The decomposition of the circle algebras of all labels, with symmetric Lagrange idempotents, is
in the following sources; this file treats the circle algebra $`R[x]/(P)`.

* L.-H. Robert, E. Wagner, _A closed formula for the evaluation of $`\mathfrak{sl}_N`-foams_,
  Quantum Topol. 11 (2020), 411-487, cited in the numbering of arXiv:1702.04140v3: Definition 4.5.
* M. Ehrig, D. Tubbenhauer, P. Wedrich, _Functoriality of colored link homologies_, Proc. Lond.
  Math. Soc. 117 (2018), 996-1040, cited in the numbering of arXiv:1703.06691v2: Lemma 2.28.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable (N : ℕ) {R : Type*} [CommRing R]

/-- {lean}`P` is split separable with roots {lean}`roots : Fin N → R`: it is the product of the
$`X - C(\operatorname{roots}(i))`, and differences of distinct roots are units. -/
structure IsSplitSeparable (P : R[X]) (roots : Fin N → R) : Prop where
  eq_prod : P = ∏ i, (X - C (roots i))
  isUnit_sub : ∀ i j, i ≠ j → IsUnit (roots i - roots j)

variable {N} {P : R[X]} {roots : Fin N → R}

namespace IsSplitSeparable

/-- A split separable polynomial vanishes at the tuple of its roots in $`R^N`. -/
theorem aeval_eq_zero (h : IsSplitSeparable N P roots) : aeval roots P = 0 := by
  funext j
  simp [h.eq_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ j)]

/-- Evaluation at the roots, an $`R`-algebra homomorphism from $`R[x]/(P)` to $`R^N`, sending $`x`
to the tuple of roots. -/
def evalAlgHom (h : IsSplitSeparable N P roots) : AdjoinRoot P →ₐ[R] (Fin N → R) :=
  AdjoinRoot.liftAlgHom P (Algebra.ofId R (Fin N → R)) roots (by
    simpa [aeval_def] using h.aeval_eq_zero)

/-- Evaluation at the roots sends $`x` to the tuple of roots. -/
@[simp] theorem evalAlgHom_root (h : IsSplitSeparable N P roots) :
    h.evalAlgHom (AdjoinRoot.root P) = roots :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Evaluation at the roots of a split separable polynomial, as an {lean}`R`-algebra isomorphism
from $`R[x]/(P)` to $`R^N`. -/
def equivPi (h : IsSplitSeparable N P roots) : AdjoinRoot P ≃ₐ[R] (Fin N → R) :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub (fun i j hij ↦ h.isUnit_sub i j hij)
    (Associated.of_eq h.eq_prod)

/-- The isomorphism {name}`equivPi` sends the class of {lean}`q` to its values at the roots. -/
@[simp] theorem equivPi_mk (h : IsSplitSeparable N P roots) (q : R[X]) (i : Fin N) :
    h.equivPi (AdjoinRoot.mk P q) i = q.eval (roots i) :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub_mk _ _ q i

/-- The isomorphism {name}`equivPi` sends $`x` to the tuple of roots. -/
@[simp] theorem equivPi_root (h : IsSplitSeparable N P roots) :
    h.equivPi (AdjoinRoot.root P) = roots :=
  AdjoinRoot.equivPiOfPairwiseIsUnitSub_root _ _

/-- The isomorphism {name}`equivPi`, as an algebra map, is the evaluation at the roots. -/
theorem toAlgHom_equivPi (h : IsSplitSeparable N P roots) :
    (h.equivPi : AdjoinRoot P →ₐ[R] Fin N → R) = h.evalAlgHom :=
  AdjoinRoot.algHom_ext (by simp)

/-- The isomorphism {name}`equivPi` is the evaluation at the roots. -/
theorem coe_equivPi (h : IsSplitSeparable N P roots) : ⇑h.equivPi = h.evalAlgHom := by
  rw [← toAlgHom_equivPi, AlgEquiv.coe_toAlgHom]

/-- Evaluation at the roots sends the class of {lean}`q` to its values at the roots. -/
@[simp] theorem evalAlgHom_mk (h : IsSplitSeparable N P roots) (q : R[X]) (i : Fin N) :
    h.evalAlgHom (AdjoinRoot.mk P q) i = q.eval (roots i) := by
  rw [← coe_equivPi, equivPi_mk]

/-- *The split separable circle algebra*: evaluation at the roots is a bijection
$`R[x]/(P) \to R^N`. -/
theorem evalAlgHom_bijective (h : IsSplitSeparable N P roots) :
    Function.Bijective h.evalAlgHom := by
  rw [← coe_equivPi]
  exact h.equivPi.bijective

/-- The idempotent of $`R[x]/(P)` at the root {lean}`roots i`: the element that evaluates to $`1` at
{lean}`roots i` and to $`0` at the other roots. -/
def idempotent (h : IsSplitSeparable N P roots) (i : Fin N) : AdjoinRoot P :=
  h.equivPi.symm (Pi.single i 1)

/-- The idempotent at {lean}`roots i` evaluates to $`1` at {lean}`roots i` and to $`0` at the other
roots. -/
@[simp] theorem equivPi_idempotent (h : IsSplitSeparable N P roots) (i : Fin N) :
    h.equivPi (h.idempotent i) = Pi.single i 1 :=
  h.equivPi.apply_symm_apply _

/-- The idempotents at the roots are a complete system of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_idempotent (h : IsSplitSeparable N P roots) :
    CompleteOrthogonalIdempotents h.idempotent :=
  (CompleteOrthogonalIdempotents.single fun _ : Fin N ↦ R).map h.equivPi.symm.toRingHom

/-- Multiplication by $`x` acts on the idempotent at {lean}`roots i` as the scalar {lean}`roots i`.
-/
theorem root_mul_idempotent (h : IsSplitSeparable N P roots) (i : Fin N) :
    AdjoinRoot.root P * h.idempotent i = roots i • h.idempotent i := by
  rw [idempotent, AlgEquiv.mul_symm_single_one, equivPi_root, Algebra.smul_def]

end IsSplitSeparable

end TauCeti
