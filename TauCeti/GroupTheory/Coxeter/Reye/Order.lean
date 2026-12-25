/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Reye.ReductionImage
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.SymplecticGroup.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# The orders of the T246 reflection group modulo two

The T246 Coxeter group $`W` ({name}`TauCeti.reyeDiagram`) acts on $`H = R / 2R = F_2^{10}` with
kernel $`W(2)` ({name}`TauCeti.reyeReductionAction`) and on the eight-dimensional symplectic
quotient $`V = H / \operatorname{rad}(b)` with kernel $`\overline{W}(2)`
({name}`TauCeti.reyeSymplecticAction`). By
{module}`TauCeti.GroupTheory.Coxeter.Reye.ReductionImage`, $`W / \overline{W}(2)` is the symplectic
group $`\operatorname{Sp}(V)` of the induced alternating form and $`W / W(2)` is the group
$`O_{\operatorname{rad}}` of isometries of the half-norm $`q` fixing the polar radical pointwise, a
split extension of $`\operatorname{Sp}(V)` by the shears $`V^*`.

This file computes these orders. The order of the symplectic group of a nondegenerate alternating
form over a finite field ({name}`LinearMap.BilinForm.IsAlt.card_isometryGroup`) gives

```
|Sp₈(F₂)| = 2 ^ 16 · (2 ^ 2 - 1)(2 ^ 4 - 1)(2 ^ 6 - 1)(2 ^ 8 - 1)
          = 2 ^ 16 · 3 ^ 5 · 5 ^ 2 · 7 · 17 = 47 377 612 800,
```

and the $`2^8` shears multiply this by $`2^8`. Hence
$`[W : \overline{W}(2)] = 2^{16} \cdot 3^5 \cdot 5^2 \cdot 7 \cdot 17`,
$`[W : W(2)] = 2^{24} \cdot 3^5 \cdot 5^2 \cdot 7 \cdot 17` and $`[\overline{W}(2) : W(2)] = 2^8`.
The primes dividing either index are exactly $`2, 3, 5, 7, 17`. These are the characteristics
excluded by Cossec and Dolgachev's theorem on the automorphism group of a generic nodal Enriques
surface, which holds in characteristic zero and in characteristic $`p` prime to the order of
$`\operatorname{Sp}_8(F_2)`.

## Main results

* {forward}`TauCeti.card_isometryGroup_polarQuotientBilin_reyeQuadratic`:
  $`|\operatorname{Sp}(V)| = |\operatorname{Sp}_8(F_2)|`.
* {forward}`TauCeti.card_range_reyeShear`: the shears form a group of order $`2^8`.
* {forward}`TauCeti.card_reyeRadicalFixingSubgroup`:
  $`|O_{\operatorname{rad}}| = 2^8 |\operatorname{Sp}_8(F_2)|`.
* {forward}`TauCeti.index_ker_reyeSymplecticAction`,
  {forward}`TauCeti.index_ker_reyeReductionAction`,
  {forward}`TauCeti.relIndex_ker_reyeReductionAction_ker_reyeSymplecticAction`: the indices of
  $`\overline{W}(2)` and $`W(2)` in $`W`, and of $`W(2)` in $`\overline{W}(2)`.
* {forward}`TauCeti.primeFactors_index_ker_reyeSymplecticAction`,
  {forward}`TauCeti.primeFactors_index_ker_reyeReductionAction`: the primes dividing these indices
  are $`2, 3, 5, 7, 17`.

## References

* F. Cossec, I. Dolgachev, _On automorphisms of nodal Enriques surfaces_, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §1 and Theorem 1.
-/

public section

open QuadraticMap

namespace TauCeti

/-- *The order of $`\operatorname{Sp}_8(F_2)`*: the isometry group of the nondegenerate alternating
form induced by the polar form on the eight-dimensional symplectic quotient
$`H / \operatorname{rad}(b)` has order
$`2^{16} \cdot 3^5 \cdot 5^2 \cdot 7 \cdot 17 = 47 377 612 800`. -/
theorem card_isometryGroup_polarQuotientBilin_reyeQuadratic :
    Nat.card (polarQuotientBilin reyeQuadratic).isometryGroup =
      2 ^ 16 * 3 ^ 5 * 5 ^ 2 * 7 * 17 := by
  refine (isAlt_polarQuotientBilin_reyeQuadratic.card_isometryGroup
    (nondegenerate_polarQuotientBilin reyeQuadratic) (n := 4) finrank_reyeSymplecticQuotient).trans
    ?_
  simp [Finset.prod_range_succ]

/-- *The order of the shear group*: the shears $`x \mapsto x + \mathcal{l}([x]) u`, one for each
linear form $`\mathcal{l}` on the eight-dimensional symplectic quotient
$`H / \operatorname{rad}(b)`, form a group of order $`2^8`. -/
theorem card_range_reyeShear : Nat.card reyeShear.range = 2 ^ 8 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective reyeShear_injective).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Module.natCard_dual,
    Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_reyeSymplecticQuotient, Nat.card_zmod]

/-- *The order of $`O_{\operatorname{rad}}`*: the group of isometries of {name}`reyeQuadratic`
fixing the polar radical pointwise has order
$`2^8 |\operatorname{Sp}_8(F_2)| = 2^{24} \cdot 3^5 \cdot 5^2 \cdot 7 \cdot 17`, the $`2^8` shears
times the symplectic group of $`H / \operatorname{rad}(b)`. -/
theorem card_reyeRadicalFixingSubgroup :
    Nat.card reyeRadicalFixingSubgroup = 2 ^ 24 * 3 ^ 5 * 5 ^ 2 * 7 * 17 := by
  rw [← Subgroup.card_ker_mul_card_range reyeSymplecticReduction, ← range_reyeShear,
    card_range_reyeShear, MonoidHom.range_eq_top_of_surjective _ reyeSymplecticReduction_surjective,
    Subgroup.card_top, card_isometryGroup_polarQuotientBilin_reyeQuadratic]
  norm_num

/-- *$`[W : \overline{W}(2)] = |\operatorname{Sp}_8(F_2)|`*: the kernel of the action of the T246
Coxeter group on the symplectic quotient $`H / \operatorname{rad}(b)` has index
$`2^{16} \cdot 3^5 \cdot 5^2 \cdot 7 \cdot 17`. -/
theorem index_ker_reyeSymplecticAction :
    reyeSymplecticAction.ker.index = 2 ^ 16 * 3 ^ 5 * 5 ^ 2 * 7 * 17 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _ reyeSymplecticAction_surjective,
    Subgroup.card_top, card_isometryGroup_polarQuotientBilin_reyeQuadratic]

/-- *$`[W : W(2)] = 2^8 |\operatorname{Sp}_8(F_2)|`*: the kernel of the action of the T246 Coxeter
group on $`H = R / 2R` has index $`2^{24} \cdot 3^5 \cdot 5^2 \cdot 7 \cdot 17`. -/
theorem index_ker_reyeReductionAction :
    reyeReductionAction.ker.index = 2 ^ 24 * 3 ^ 5 * 5 ^ 2 * 7 * 17 := by
  rw [Subgroup.index_ker, range_reyeReductionAction, card_reyeRadicalFixingSubgroup]

/-- *$`[\overline{W}(2) : W(2)] = 2^8`*: the kernel of the action on $`H` has index $`2^8` in the
kernel of the action on $`H / \operatorname{rad}(b)`, the order of the group $`V^*` of shears. -/
theorem relIndex_ker_reyeReductionAction_ker_reyeSymplecticAction :
    reyeReductionAction.ker.relIndex reyeSymplecticAction.ker = 2 ^ 8 := by
  have h := Subgroup.relIndex_mul_index ker_reyeReductionAction_le_ker_reyeSymplecticAction
  rw [index_ker_reyeReductionAction, index_ker_reyeSymplecticAction] at h
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) (h.trans (by norm_num))

/-- The primes dividing $`2^k \cdot 3^5 \cdot 5^2 \cdot 7 \cdot 17`, for $`k \ne 0`. -/
private theorem primeFactors_two_pow_mul {k : ℕ} (hk : k ≠ 0) :
    (2 ^ k * 3 ^ 5 * 5 ^ 2 * 7 * 17).primeFactors = {2, 3, 5, 7, 17} := by
  have h17 : Nat.Prime 17 := by decide
  simp (disch := positivity) only [Nat.primeFactors_mul,
    Nat.primeFactors_prime_pow hk Nat.prime_two, Nat.primeFactors_prime_pow (k := 5) (by norm_num)
      Nat.prime_three, Nat.primeFactors_prime_pow (k := 2) (by norm_num) Nat.prime_five,
    Nat.prime_seven.primeFactors, h17.primeFactors]
  decide

/-- *The primes dividing $`|\operatorname{Sp}_8(F_2)|`* are $`2, 3, 5, 7, 17`: these are the primes
dividing the index of $`\overline{W}(2)` in the T246 Coxeter group. -/
theorem primeFactors_index_ker_reyeSymplecticAction :
    reyeSymplecticAction.ker.index.primeFactors = {2, 3, 5, 7, 17} := by
  rw [index_ker_reyeSymplecticAction, primeFactors_two_pow_mul (by norm_num)]

/-- The primes dividing the index of $`W(2)` in the T246 Coxeter group are $`2, 3, 5, 7, 17`, the
same as for $`\overline{W}(2)`. -/
theorem primeFactors_index_ker_reyeReductionAction :
    reyeReductionAction.ker.index.primeFactors = {2, 3, 5, 7, 17} := by
  rw [index_ker_reyeReductionAction, primeFactors_two_pow_mul (by norm_num)]

end TauCeti
