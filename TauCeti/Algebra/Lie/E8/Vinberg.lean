/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Finrank

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Finiteness.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The dimension of the Vinberg $`\mathbb{Z}/3`-model of split $`E_8`

Vinberg's $`\mathbb{Z}/3`-graded construction of the split exceptional Lie algebra $`E_8` puts

$`\mathfrak{e}_8 = \mathfrak{sl}_9 \oplus \bigwedge^3(K^9) \oplus \bigwedge^3(K^9)^*`,

with the degree-zero piece acting on the two exterior summands and the graded bracket pairing them
back into $`\mathfrak{sl}_9`. This file checks the dimension arithmetic that the construction has to
satisfy: the three summands have dimensions $`80`, $`84` and $`84`, so the carrier is
$`248`-dimensional, the dimension of $`E_8`.

The three inputs are {name}`TauCeti.finrank_sl` for $`\mathfrak{sl}_9`, Mathlib's
{name}`exteriorPower.finrank_eq` (which gives $`\binom{\dim K^9}{3} = 84`) for $`\bigwedge^3(K^9)`,
and {name}`Module.finrank_linearMap_self` for the dual summand. The $`84` is a numeric instance of
{name}`exteriorPower.finrank_eq` rather than a piece of general exterior-power theory, so it lives
here beside the count that consumes it. The direct sum of three summands is spelled as an iterated
product, the form {name}`Module.finrank_prod` computes with. All three summands are finite free, so
no field is needed anywhere: a nontrivial commutative ring does.

*What is not proved here.* Only the underlying $`K`-module is treated: the graded bracket, the
Jacobi identity for it, Killing-simplicity of type $`E_8`, and the comparison with Mathlib's
Serre-construction {name (scope := "Mathlib.Algebra.Lie.SerreConstruction")}`LieAlgebra.e₈` are all
separate statements and none of them is proved here. A $`248`-dimensional module is of course not by
itself $`E_8`; the point of the count is that it is the arithmetic obstruction the construction must
clear.

## Main results

* {forward}`TauCeti.finrank_exteriorPower_three_nine`: $`\bigwedge^3(K^9)` is $`84`-dimensional.
* {forward}`TauCeti.finrank_sl_fin_nine`: $`\mathfrak{sl}_9` is $`80`-dimensional.
* {forward}`TauCeti.finrank_prod_sl_exteriorPower_dual`:
  $`\mathfrak{sl}_9 \oplus \bigwedge^3(K^9) \oplus \bigwedge^3(K^9)^*` is $`248`-dimensional.

## References

* È. B. Vinberg, _The Weyl group of a graded Lie algebra_, Izv. Akad. Nauk SSSR 40 (1976).
* J. C. Baez, _The octonions_, Bull. Amer. Math. Soc. 39 (2002), §4.6, for the $`\mathbb{Z}/3`-model
  of $`E_8`.
-/

public section

namespace TauCeti

open Module LieAlgebra

/-- *$`\bigwedge^3(K^9)` is $`84`-dimensional*, $`84` being {lean}`(9 : ℕ).choose 3`: the exterior
cube of a free module of rank $`9`. This is the summand of the Vinberg $`\mathbb{Z}/3`-model of
split $`E_8` that appears twice, once as itself and once as its dual. -/
theorem finrank_exteriorPower_three_nine (K : Type*) [CommRing K] [Nontrivial K] :
    finrank K (⋀[K]^3 (Fin 9 → K)) = 84 := by
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  decide

/-- *$`\mathfrak{sl}_9` is $`80`-dimensional*, the degree-zero summand of the Vinberg
$`\mathbb{Z}/3`-model of split $`E_8`. Like the exterior cube above, this needs no more than a
commutative ring in which {name}`finrank` counts basis vectors. -/
theorem finrank_sl_fin_nine (K : Type*) [CommRing K] [StrongRankCondition K] :
    finrank K (SpecialLinear.sl (Fin 9) K) = 80 := by
  rw [finrank_sl, Fintype.card_fin]
  decide

/-- *The Vinberg $`\mathbb{Z}/3`-model of split $`E_8` is $`248`-dimensional*:
$`\operatorname{finrank}(\mathfrak{sl}_9 \oplus \bigwedge^3(K^9) \oplus \bigwedge^3(K^9)^*) = 80 + 84 + 84 = 248`.

Only the {lean}`K`-module is at issue; the graded Lie bracket that makes the sum $`E_8` is not built
here. Like the two summand counts this needs no more than a nontrivial commutative ring: the dual
summand is finite free of the same rank as $`\bigwedge^3(K^9)` by
{name}`Module.finrank_linearMap_self`. -/
theorem finrank_prod_sl_exteriorPower_dual (K : Type*) [CommRing K] [Nontrivial K] :
    finrank K (SpecialLinear.sl (Fin 9) K ×
        ⋀[K]^3 (Fin 9 → K) × Dual K (⋀[K]^3 (Fin 9 → K))) = 248 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_linearMap_self,
    finrank_sl_fin_nine, finrank_exteriorPower_three_nine]

end TauCeti
