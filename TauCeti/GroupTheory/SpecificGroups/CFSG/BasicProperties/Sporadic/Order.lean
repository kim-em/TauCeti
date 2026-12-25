/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The orders of the sporadic groups

This file records the orders of the twenty-six sporadic simple groups as a function
{forward}`TauCeti.sporadicOrder` on the names {name}`TauCeti.SporadicName`. The order of a sporadic
group is the number against which an order theorem for a group attached to its name is stated: the
group defined by a transcribed presentation, or a permutation or matrix model of it. The table makes
no assertion about any such group. It is the value that the theorems
{forward_lean (ns := TauCeti)}`Nat.card G = sporadicOrder s` compare with, so that an error in a
presentation, in a model or in a recognition map shows up as a wrong order.

Each entry is given twice: as a decimal number
({forward (full := TauCeti.sporadicOrder_M11)}`sporadicOrder_M11`, …,
{forward (full := TauCeti.sporadicOrder_M)}`sporadicOrder_M`, which are {tactic}`simp` lemmas) and
as a product of prime powers
({forward (full := TauCeti.sporadicOrder_M11_eq_prod_pow)}`sporadicOrder_M11_eq_prod_pow`, …,
{forward (full := TauCeti.sporadicOrder_M_eq_prod_pow)}`sporadicOrder_M_eq_prod_pow`). Lean checks
that the two agree, which guards the transcription of the long entries, and the factored form is the
one from which the Sylow subgroup orders and the prime divisors of an order are read off.

## The table

```
M₁₁    7920
       = 2⁴·3²·5·11
M₁₂    95040
       = 2⁶·3³·5·11
M₂₂    443520
       = 2⁷·3²·5·7·11
M₂₃    10200960
       = 2⁷·3²·5·7·11·23
M₂₄    244823040
       = 2¹⁰·3³·5·7·11·23
J₁     175560
       = 2³·3·5·7·11·19
J₂     604800
       = 2⁷·3³·5²·7
J₃     50232960
       = 2⁷·3⁵·5·17·19
J₄     86775571046077562880
       = 2²¹·3³·5·7·11³·23·29·31·37·43
HS     44352000
       = 2⁹·3²·5³·7·11
McL    898128000
       = 2⁷·3⁶·5³·7·11
He     4030387200
       = 2¹⁰·3³·5²·7³·17
Ru     145926144000
       = 2¹⁴·3³·5³·7·13·29
Suz    448345497600
       = 2¹³·3⁷·5²·7·11·13
O'N    460815505920
       = 2⁹·3⁴·5·7³·11·19·31
Co₁    4157776806543360000
       = 2²¹·3⁹·5⁴·7²·11·13·23
Co₂    42305421312000
       = 2¹⁸·3⁶·5³·7·11·23
Co₃    495766656000
       = 2¹⁰·3⁷·5³·7·11·23
Fi₂₂   64561751654400
       = 2¹⁷·3⁹·5²·7·11·13
Fi₂₃   4089470473293004800
       = 2¹⁸·3¹³·5²·7·11·13·17·23
Fi₂₄'  1255205709190661721292800
       = 2²¹·3¹⁶·5²·7³·11·13·17·23·29
HN     273030912000000
       = 2¹⁴·3⁶·5⁶·7·11·19
Ly     51765179004000000
       = 2⁸·3⁷·5⁶·7·11·31·37·67
Th     90745943887872000
       = 2¹⁵·3¹⁰·5³·7²·13·19·31
B      4154781481226426191177580544000000
       = 2⁴¹·3¹³·5⁶·7²·11·13·17·19·23·31·47
M      808017424794512875886459904961710757005754368000000000
       = 2⁴⁶·3²⁰·5⁹·7⁶·11²·13³·17·19·23·29·31·41·47·59·71
```

The entry for $`\mathrm{Fi}_{24}'` is the order of the simple group, the derived subgroup of index
two in the full Fischer group $`\mathrm{Fi}_{24}`. The prime $`41` divides the order of the Monster
and not the order of the Baby Monster.

## Main definitions

* {forward}`TauCeti.sporadicOrder`: the order of the sporadic group with a given name.

## Main results

* {forward}`TauCeti.sporadicOrder_M11`, …, {forward}`TauCeti.sporadicOrder_M`: the twenty-six
  entries.
* {forward}`TauCeti.sporadicOrder_M11_eq_prod_pow`, …,
  {forward}`TauCeti.sporadicOrder_M_eq_prod_pow`: their prime factorizations.
* {forward}`TauCeti.sporadicOrder_pos`: every entry is positive.

## References

* J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker and R. A. Wilson, *Atlas of Finite
  Groups*, Oxford University Press (1985).
* R. A. Wilson, R. A. Parker, J. N. Bray et al., _ATLAS of Finite Group Representations_,
  version 3, sporadic groups, {url}`https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/`.
-/

public section

namespace TauCeti

/-- The order of the sporadic simple group with the given name, as listed in the ATLAS. The entry
for {name}`SporadicName.Fi24Prime` is the order of the simple group $`\mathrm{Fi}_{24}'`, not of the
full Fischer group $`\mathrm{Fi}_{24}`. -/
def sporadicOrder : SporadicName → ℕ
  | .M11 => 7920
  | .M12 => 95040
  | .M22 => 443520
  | .M23 => 10200960
  | .M24 => 244823040
  | .J1 => 175560
  | .J2 => 604800
  | .J3 => 50232960
  | .J4 => 86775571046077562880
  | .HS => 44352000
  | .McL => 898128000
  | .He => 4030387200
  | .Ru => 145926144000
  | .Suz => 448345497600
  | .ONan => 460815505920
  | .Co1 => 4157776806543360000
  | .Co2 => 42305421312000
  | .Co3 => 495766656000
  | .Fi22 => 64561751654400
  | .Fi23 => 4089470473293004800
  | .Fi24Prime => 1255205709190661721292800
  | .HN => 273030912000000
  | .Ly => 51765179004000000
  | .Th => 90745943887872000
  | .B => 4154781481226426191177580544000000
  | .M => 808017424794512875886459904961710757005754368000000000

/-! ### The entries -/

/-- The order of the Mathieu group $`M_{11}` is $`7920`. -/
@[simp]
theorem sporadicOrder_M11 : sporadicOrder .M11 = 7920 := (rfl)

/-- The order of the Mathieu group $`M_{12}` is $`95040`. -/
@[simp]
theorem sporadicOrder_M12 : sporadicOrder .M12 = 95040 := (rfl)

/-- The order of the Mathieu group $`M_{22}` is $`443520`. -/
@[simp]
theorem sporadicOrder_M22 : sporadicOrder .M22 = 443520 := (rfl)

/-- The order of the Mathieu group $`M_{23}` is $`10200960`. -/
@[simp]
theorem sporadicOrder_M23 : sporadicOrder .M23 = 10200960 := (rfl)

/-- The order of the Mathieu group $`M_{24}` is $`244823040`. -/
@[simp]
theorem sporadicOrder_M24 : sporadicOrder .M24 = 244823040 := (rfl)

/-- The order of the first Janko group $`J_1` is $`175560`. -/
@[simp]
theorem sporadicOrder_J1 : sporadicOrder .J1 = 175560 := (rfl)

/-- The order of the second Janko group $`J_2` is $`604800`. -/
@[simp]
theorem sporadicOrder_J2 : sporadicOrder .J2 = 604800 := (rfl)

/-- The order of the third Janko group $`J_3` is $`50232960`. -/
@[simp]
theorem sporadicOrder_J3 : sporadicOrder .J3 = 50232960 := (rfl)

/-- The order of the fourth Janko group $`J_4` is $`86775571046077562880`. -/
@[simp]
theorem sporadicOrder_J4 : sporadicOrder .J4 = 86775571046077562880 := (rfl)

/-- The order of the Higman–Sims group {name (full := TauCeti.SporadicName.HS)}`HS` is $`44352000`.
-/
@[simp]
theorem sporadicOrder_HS : sporadicOrder .HS = 44352000 := (rfl)

/-- The order of the McLaughlin group {name (full := TauCeti.SporadicName.McL)}`McL` is
$`898128000`. -/
@[simp]
theorem sporadicOrder_McL : sporadicOrder .McL = 898128000 := (rfl)

/-- The order of the Held group {name (full := TauCeti.SporadicName.He)}`He` is $`4030387200`. -/
@[simp]
theorem sporadicOrder_He : sporadicOrder .He = 4030387200 := (rfl)

/-- The order of the Rudvalis group {name (full := TauCeti.SporadicName.Ru)}`Ru` is $`145926144000`.
-/
@[simp]
theorem sporadicOrder_Ru : sporadicOrder .Ru = 145926144000 := (rfl)

/-- The order of the Suzuki sporadic group {name (full := TauCeti.SporadicName.Suz)}`Suz` is
$`448345497600`. -/
@[simp]
theorem sporadicOrder_Suz : sporadicOrder .Suz = 448345497600 := (rfl)

/-- The order of the O'Nan group $`\mathrm{O'N}` is $`460815505920`. -/
@[simp]
theorem sporadicOrder_ONan : sporadicOrder .ONan = 460815505920 := (rfl)

/-- The order of the first Conway group $`\mathrm{Co}_1` is $`4157776806543360000`. -/
@[simp]
theorem sporadicOrder_Co1 : sporadicOrder .Co1 = 4157776806543360000 := (rfl)

/-- The order of the second Conway group $`\mathrm{Co}_2` is $`42305421312000`. -/
@[simp]
theorem sporadicOrder_Co2 : sporadicOrder .Co2 = 42305421312000 := (rfl)

/-- The order of the third Conway group $`\mathrm{Co}_3` is $`495766656000`. -/
@[simp]
theorem sporadicOrder_Co3 : sporadicOrder .Co3 = 495766656000 := (rfl)

/-- The order of the Fischer group $`\mathrm{Fi}_{22}` is $`64561751654400`. -/
@[simp]
theorem sporadicOrder_Fi22 : sporadicOrder .Fi22 = 64561751654400 := (rfl)

/-- The order of the Fischer group $`\mathrm{Fi}_{23}` is $`4089470473293004800`. -/
@[simp]
theorem sporadicOrder_Fi23 : sporadicOrder .Fi23 = 4089470473293004800 := (rfl)

/-- The order of the Fischer group $`\mathrm{Fi}_{24}'` is $`1255205709190661721292800`. -/
@[simp]
theorem sporadicOrder_Fi24Prime : sporadicOrder .Fi24Prime = 1255205709190661721292800 := (rfl)

/-- The order of the Harada–Norton group {name (full := TauCeti.SporadicName.HN)}`HN` is
$`273030912000000`. -/
@[simp]
theorem sporadicOrder_HN : sporadicOrder .HN = 273030912000000 := (rfl)

/-- The order of the Lyons group {name (full := TauCeti.SporadicName.Ly)}`Ly` is
$`51765179004000000`. -/
@[simp]
theorem sporadicOrder_Ly : sporadicOrder .Ly = 51765179004000000 := (rfl)

/-- The order of the Thompson group {name (full := TauCeti.SporadicName.Th)}`Th` is
$`90745943887872000`. -/
@[simp]
theorem sporadicOrder_Th : sporadicOrder .Th = 90745943887872000 := (rfl)

/-- The order of the Baby Monster $`B` is $`4154781481226426191177580544000000`. -/
@[simp]
theorem sporadicOrder_B : sporadicOrder .B = 4154781481226426191177580544000000 := (rfl)

/-- The order of the Monster $`M` is $`808017424794512875886459904961710757005754368000000000`. -/
@[simp]
theorem sporadicOrder_M :
    sporadicOrder .M = 808017424794512875886459904961710757005754368000000000 := (rfl)

/-- The order of every sporadic group is positive. -/
theorem sporadicOrder_pos (s : SporadicName) : 0 < sporadicOrder s := by
  cases s <;> simp

/-! ### The prime factorizations -/

/-- The order of the Mathieu group $`M_{11}` is $`2^4\cdot3^2\cdot5\cdot11`. -/
theorem sporadicOrder_M11_eq_prod_pow : sporadicOrder .M11 = 2 ^ 4 * 3 ^ 2 * 5 * 11 := by
  simp

/-- The order of the Mathieu group $`M_{12}` is $`2^6\cdot3^3\cdot5\cdot11`. -/
theorem sporadicOrder_M12_eq_prod_pow : sporadicOrder .M12 = 2 ^ 6 * 3 ^ 3 * 5 * 11 := by
  simp

/-- The order of the Mathieu group $`M_{22}` is $`2^7\cdot3^2\cdot5\cdot7\cdot11`. -/
theorem sporadicOrder_M22_eq_prod_pow : sporadicOrder .M22 = 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 := by
  simp

/-- The order of the Mathieu group $`M_{23}` is $`2^7\cdot3^2\cdot5\cdot7\cdot11\cdot23`. -/
theorem sporadicOrder_M23_eq_prod_pow : sporadicOrder .M23 = 2 ^ 7 * 3 ^ 2 * 5 * 7 * 11 * 23 := by
  simp

/-- The order of the Mathieu group $`M_{24}` is $`2^{10}\cdot3^3\cdot5\cdot7\cdot11\cdot23`. -/
theorem sporadicOrder_M24_eq_prod_pow : sporadicOrder .M24 = 2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23 := by
  simp

/-- The order of the first Janko group $`J_1` is $`2^3\cdot3\cdot5\cdot7\cdot11\cdot19`. -/
theorem sporadicOrder_J1_eq_prod_pow : sporadicOrder .J1 = 2 ^ 3 * 3 * 5 * 7 * 11 * 19 := by
  simp

/-- The order of the second Janko group $`J_2` is $`2^7\cdot3^3\cdot5^2\cdot7`. -/
theorem sporadicOrder_J2_eq_prod_pow : sporadicOrder .J2 = 2 ^ 7 * 3 ^ 3 * 5 ^ 2 * 7 := by
  simp

/-- The order of the third Janko group $`J_3` is $`2^7\cdot3^5\cdot5\cdot17\cdot19`. -/
theorem sporadicOrder_J3_eq_prod_pow : sporadicOrder .J3 = 2 ^ 7 * 3 ^ 5 * 5 * 17 * 19 := by
  simp

/-- The order of the fourth Janko group $`J_4` is
$`2^{21}\cdot3^3\cdot5\cdot7\cdot11^3\cdot23\cdot29\cdot31\cdot37\cdot43`. -/
theorem sporadicOrder_J4_eq_prod_pow :
    sporadicOrder .J4 = 2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43 := by
  simp

/-- The order of the Higman–Sims group {name (full := TauCeti.SporadicName.HS)}`HS` is
$`2^9\cdot3^2\cdot5^3\cdot7\cdot11`. -/
theorem sporadicOrder_HS_eq_prod_pow : sporadicOrder .HS = 2 ^ 9 * 3 ^ 2 * 5 ^ 3 * 7 * 11 := by
  simp

/-- The order of the McLaughlin group {name (full := TauCeti.SporadicName.McL)}`McL` is
$`2^7\cdot3^6\cdot5^3\cdot7\cdot11`. -/
theorem sporadicOrder_McL_eq_prod_pow : sporadicOrder .McL = 2 ^ 7 * 3 ^ 6 * 5 ^ 3 * 7 * 11 := by
  simp

/-- The order of the Held group {name (full := TauCeti.SporadicName.He)}`He` is
$`2^{10}\cdot3^3\cdot5^2\cdot7^3\cdot17`. -/
theorem sporadicOrder_He_eq_prod_pow : sporadicOrder .He = 2 ^ 10 * 3 ^ 3 * 5 ^ 2 * 7 ^ 3 * 17 := by
  simp

/-- The order of the Rudvalis group {name (full := TauCeti.SporadicName.Ru)}`Ru` is
$`2^{14}\cdot3^3\cdot5^3\cdot7\cdot13\cdot29`. -/
theorem sporadicOrder_Ru_eq_prod_pow :
    sporadicOrder .Ru = 2 ^ 14 * 3 ^ 3 * 5 ^ 3 * 7 * 13 * 29 := by
  simp

/-- The order of the Suzuki sporadic group {name (full := TauCeti.SporadicName.Suz)}`Suz` is
$`2^{13}\cdot3^7\cdot5^2\cdot7\cdot11\cdot13`.
-/
theorem sporadicOrder_Suz_eq_prod_pow :
    sporadicOrder .Suz = 2 ^ 13 * 3 ^ 7 * 5 ^ 2 * 7 * 11 * 13 := by
  simp

/-- The order of the O'Nan group $`\mathrm{O'N}` is
$`2^9\cdot3^4\cdot5\cdot7^3\cdot11\cdot19\cdot31`. -/
theorem sporadicOrder_ONan_eq_prod_pow :
    sporadicOrder .ONan = 2 ^ 9 * 3 ^ 4 * 5 * 7 ^ 3 * 11 * 19 * 31 := by
  simp

/-- The order of the first Conway group $`\mathrm{Co}_1` is
$`2^{21}\cdot3^9\cdot5^4\cdot7^2\cdot11\cdot13\cdot23`. -/
theorem sporadicOrder_Co1_eq_prod_pow :
    sporadicOrder .Co1 = 2 ^ 21 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 23 := by
  simp

/-- The order of the second Conway group $`\mathrm{Co}_2` is
$`2^{18}\cdot3^6\cdot5^3\cdot7\cdot11\cdot23`. -/
theorem sporadicOrder_Co2_eq_prod_pow :
    sporadicOrder .Co2 = 2 ^ 18 * 3 ^ 6 * 5 ^ 3 * 7 * 11 * 23 := by
  simp

/-- The order of the third Conway group $`\mathrm{Co}_3` is
$`2^{10}\cdot3^7\cdot5^3\cdot7\cdot11\cdot23`. -/
theorem sporadicOrder_Co3_eq_prod_pow :
    sporadicOrder .Co3 = 2 ^ 10 * 3 ^ 7 * 5 ^ 3 * 7 * 11 * 23 := by
  simp

/-- The order of the Fischer group $`\mathrm{Fi}_{22}` is
$`2^{17}\cdot3^9\cdot5^2\cdot7\cdot11\cdot13`. -/
theorem sporadicOrder_Fi22_eq_prod_pow :
    sporadicOrder .Fi22 = 2 ^ 17 * 3 ^ 9 * 5 ^ 2 * 7 * 11 * 13 := by
  simp

/-- The order of the Fischer group $`\mathrm{Fi}_{23}` is
$`2^{18}\cdot3^{13}\cdot5^2\cdot7\cdot11\cdot13\cdot17\cdot23`. -/
theorem sporadicOrder_Fi23_eq_prod_pow :
    sporadicOrder .Fi23 = 2 ^ 18 * 3 ^ 13 * 5 ^ 2 * 7 * 11 * 13 * 17 * 23 := by
  simp

/-- The order of the Fischer group $`\mathrm{Fi}_{24}'` is
$`2^{21}\cdot3^{16}\cdot5^2\cdot7^3\cdot11\cdot13\cdot17\cdot23\cdot29`. -/
theorem sporadicOrder_Fi24Prime_eq_prod_pow :
    sporadicOrder .Fi24Prime = 2 ^ 21 * 3 ^ 16 * 5 ^ 2 * 7 ^ 3 * 11 * 13 * 17 * 23 * 29 := by
  simp

/-- The order of the Harada–Norton group {name (full := TauCeti.SporadicName.HN)}`HN` is
$`2^{14}\cdot3^6\cdot5^6\cdot7\cdot11\cdot19`. -/
theorem sporadicOrder_HN_eq_prod_pow :
    sporadicOrder .HN = 2 ^ 14 * 3 ^ 6 * 5 ^ 6 * 7 * 11 * 19 := by
  simp

/-- The order of the Lyons group {name (full := TauCeti.SporadicName.Ly)}`Ly` is
$`2^8\cdot3^7\cdot5^6\cdot7\cdot11\cdot31\cdot37\cdot67`.
-/
theorem sporadicOrder_Ly_eq_prod_pow :
    sporadicOrder .Ly = 2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67 := by
  simp

/-- The order of the Thompson group {name (full := TauCeti.SporadicName.Th)}`Th` is
$`2^{15}\cdot3^{10}\cdot5^3\cdot7^2\cdot13\cdot19\cdot31`. -/
theorem sporadicOrder_Th_eq_prod_pow :
    sporadicOrder .Th = 2 ^ 15 * 3 ^ 10 * 5 ^ 3 * 7 ^ 2 * 13 * 19 * 31 := by
  simp

/-- The order of the Baby Monster $`B` is
$`2^{41}\cdot3^{13}\cdot5^6\cdot7^2\cdot11\cdot13\cdot17\cdot19\cdot23\cdot31\cdot47`. -/
theorem sporadicOrder_B_eq_prod_pow :
    sporadicOrder .B = 2 ^ 41 * 3 ^ 13 * 5 ^ 6 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47 := by
  simp

/-- The order of the Monster $`M` is
$`2^{46}\cdot3^{20}\cdot5^9\cdot7^6\cdot11^2\cdot13^3\cdot17\cdot19\cdot23\cdot29\cdot31\cdot41\cdot47\cdot59\cdot71`.
-/
theorem sporadicOrder_M_eq_prod_pow :
    sporadicOrder .M = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 *
      41 * 47 * 59 * 71 := by
  simp

end TauCeti
