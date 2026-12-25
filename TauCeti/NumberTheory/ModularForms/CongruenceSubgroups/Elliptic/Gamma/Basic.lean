/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic points of $`\Gamma(N)`

The principal congruence subgroup $`\Gamma(N)` is normal in $`\operatorname{SL}(2, \mathbb{Z})`, so
a conjugate of $`S` or of $`T^{-1} S` lies in $`\Gamma(N)` only if $`S`, resp. $`T^{-1} S`, does.
Both have lower-left entry $`1`, which is divisible by $`N` only at level $`1`
({name}`CongruenceSubgroup.dvd_apply_one_zero_of_conj_mem_Gamma`). Hence $`\Gamma(N)` has no
elliptic points for $`N \ne 1`, while $`\Gamma(1)` is all of $`\operatorname{SL}(2, \mathbb{Z})`,
with one elliptic point of each order. These are the counts $`\varepsilon_2` and $`\varepsilon_3` of
the dimension formulas for $`\Gamma(N)`.

## Main results

* {forward (full := TauCeti.card_orderTwoElliptic_Gamma)}`card_orderTwoElliptic_Gamma`,
  {forward (full := TauCeti.card_orderThreeElliptic_Gamma)}`card_orderThreeElliptic_Gamma`: the
  counts $`\varepsilon_2(\Gamma(N))` and $`\varepsilon_3(\Gamma(N))` are $`1` at level $`1` and $`0`
  at every other level.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, §3.9.
-/

public section

open Matrix.SpecialLinearGroup MulAction UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ}

/-- *The count $`\varepsilon_2(\Gamma(N))`*: $`\Gamma(N)` has one elliptic point of order two at
level $`1`, and none at any other level. -/
theorem card_orderTwoElliptic_Gamma :
    Nat.card {q : orbitRel.Quotient ((Gamma N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = if N = 1 then 1 else 0 := by
  split_ifs with hN
  · subst hN
    rw [Gamma_one_top, ← Gamma0_one_top, card_orderTwoElliptic_Gamma0, Nat.card_eq_fintype_card]
    decide
  · -- the lower-left entry of `S = !![0, -1; 1, 0]` is `1`
    refine (Gamma N).card_orderTwoElliptic_map_eq_zero fun _ h ↦ hN (Nat.dvd_one.mp ?_)
    exact_mod_cast (by simpa [coe_S] using dvd_apply_one_zero_of_conj_mem_Gamma h : (N : ℤ) ∣ 1)

/-- *The count $`\varepsilon_3(\Gamma(N))`*: $`\Gamma(N)` has one elliptic point of order three at
level $`1`, and none at any other level. -/
theorem card_orderThreeElliptic_Gamma :
    Nat.card {q : orbitRel.Quotient ((Gamma N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = if N = 1 then 1 else 0 := by
  split_ifs with hN
  · subst hN
    rw [Gamma_one_top, ← Gamma0_one_top, card_orderThreeElliptic_Gamma0, Nat.card_eq_fintype_card]
    decide
  · -- the lower-left entry of `T⁻¹ S = !![-1, -1; 1, 0]` is `1`
    refine (Gamma N).card_orderThreeElliptic_map_eq_zero fun _ h ↦ hN (Nat.dvd_one.mp ?_)
    exact_mod_cast (by simpa [coe_mul, coe_T_inv, coe_S, Matrix.mul_fin_two] using
      dvd_apply_one_zero_of_conj_mem_Gamma h : (N : ℤ) ∣ 1)

end TauCeti
