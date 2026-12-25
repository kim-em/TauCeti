/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number
public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Positive
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Positive
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# The height of the highest root is one less than the Coxeter number

Let $`P` be an irreducible reduced crystallographic finite root system with base $`b`, highest root
$`\theta` ({name}`RootPairing.Base.highestRoot`) and Coxeter number $`h`, the common order of the
Coxeter elements, which is also $`|\Phi| / r` for $`r` the number of simple roots. This file proves

$`ht(\theta) + 1 = h`.

The height of the highest root depends only on the Cartan matrix of $`b`: a relabelling of the
simple roots matching two Cartan matrices matches the root coefficient vectors, hence the heights
({name}`RootPairing.Base.height_highestRoot_eq_of_cartanMatrixEq`). So two bases of the same Cartan
type, over possibly different coefficient rings, have highest roots of the same height
({name}`TauCeti.HasCartanType.height_highestRoot_eq`). By the Cartan–Killing classification
({name}`TauCeti.hasCartanType_classifiedDynkinType`) it therefore suffices to compute the
height of the highest root in one model of each valid Dynkin type, the pinned simply connected
root data:

```table
| type | $`A_n` | $`B_n` | $`C_n` | $`D_n` | $`E_6` | $`E_7` | $`E_8` | $`F_4` | $`G_2` |
|---|---|---|---|---|---|---|---|---|---|
| $`ht(\theta)` | $`n` | $`2n - 1` | $`2n - 1` | $`2n - 3` | $`11` | $`17` | $`29` | $`11` | $`5` |
| $`h` | $`n + 1` | $`2n` | $`2n` | $`2n - 2` | $`12` | $`18` | $`30` | $`12` | $`6` |
```

In each column $`ht(\theta) + 1 = h`, which is {name}`TauCeti.DynkinType.coxeterNumber`; the order
of any Coxeter element and the quotient $`|\Phi| / r` are that number by
{name}`RootPairing.Base.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType` and
{name}`RootPairing.Base.coxeterNumber_classifiedDynkinType_eq_natCard_div_card_support`.

## Main results

* {forward}`TauCeti.HasCartanType.height_highestRoot_add_one`: for a base of valid Cartan type $`t`,
  $`\operatorname{ht}(\theta) + 1 = \operatorname{coxeterNumber}(t)`.
* {forward}`RootPairing.Base.height_highestRoot_add_one_eq_orderOf_wordProd`: *the highest root has
  height $`h - 1`*, $`h` the order of any Coxeter element.
* {forward}`RootPairing.Base.height_highestRoot_add_one_eq_natCard_div_card_support`: the same with
  $`h = |\Phi| / r`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §1.11, Proposition 31, and
  Plates I–IX.
* R. Steinberg, _Finite reflection groups_, Trans. Amer. Math. Soc. 91 (1959), Theorem 1.4.
-/

public section

namespace TauCeti

open DynkinType

section HasCartanType

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced]

/-- *For a base of valid Cartan type {lean}`t`, the highest root has height $`h - 1`*, where
{lean}`h` is the Coxeter number {lean}`t.coxeterNumber`. -/
theorem HasCartanType.height_highestRoot_add_one {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) :
    b.height b.highestRoot + 1 = t.coxeterNumber := by
  cases t with
  | A n =>
    have : NeZero n := ⟨by have := valid_A.mp ht; omega⟩
    rw [h.height_highestRoot_eq (hasCartanType_typeASimplyConnectedRootDatum n),
      height_highestRoot_typeASimplyConnectedBase, coxeterNumber_A]
    push_cast
    ring
  | B n =>
    have : NeZero n := ⟨by have := valid_B.mp ht; omega⟩
    rw [h.height_highestRoot_eq (hasCartanType_typeBSimplyConnectedRootDatum n),
      height_highestRoot_typeBSimplyConnectedBase, coxeterNumber_B]
    push_cast
    ring
  | C n =>
    have : NeZero n := ⟨by have := valid_C.mp ht; omega⟩
    rw [h.height_highestRoot_eq (hasCartanType_typeCSimplyConnectedRootDatum n),
      height_highestRoot_typeCSimplyConnectedBase, coxeterNumber_C]
    push_cast
    ring
  | D n =>
    have hn : 4 ≤ n := valid_D.mp ht
    have : Nonempty (Fin (2 * n * (n - 1))) :=
      ⟨⟨0, Nat.mul_pos (by omega) (by omega)⟩⟩
    rw [h.height_highestRoot_eq (hasCartanType_typeDSimplyConnectedRootDatum n hn),
      height_highestRoot_typeDSimplyConnectedBase, coxeterNumber_D]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  | E6 =>
    rw [h.height_highestRoot_eq hasCartanType_e6SimplyConnectedRootDatum,
      height_highestRoot_e6SimplyConnectedBase, coxeterNumber_E6]
    norm_num
  | E7 =>
    rw [h.height_highestRoot_eq hasCartanType_e7SimplyConnectedRootDatum,
      height_highestRoot_e7SimplyConnectedBase, coxeterNumber_E7]
    norm_num
  | E8 =>
    rw [h.height_highestRoot_eq hasCartanType_e8SimplyConnectedRootDatum,
      height_highestRoot_e8SimplyConnectedBase, coxeterNumber_E8]
    norm_num
  | F4 =>
    rw [h.height_highestRoot_eq hasCartanType_f4SimplyConnectedRootDatum,
      height_highestRoot_f4SimplyConnectedBase, coxeterNumber_F4]
    norm_num
  | G2 =>
    rw [h.height_highestRoot_eq hasCartanType_g2SimplyConnectedRootDatum,
      height_highestRoot_g2SimplyConnectedBase, coxeterNumber_G2]
    norm_num

end HasCartanType

end TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [Nonempty ι] [CharZero R] [IsDomain R]
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- *The highest root has height $`h - 1`*, where $`h` is the order of any Coxeter element: for an
irreducible reduced crystallographic finite root system with base {lean}`b` and highest root
$`\theta`, and any ordering {lean}`l` of the simple reflections of {lean}`b`,
$`ht(\theta) + 1 = \operatorname{orderOf}(s_{l_1} \cdots s_{l_r})`. -/
theorem height_highestRoot_add_one_eq_orderOf_wordProd (b : P.Base) {l : List b.support}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    b.height b.highestRoot + 1 = (orderOf (TauCeti.wordProd P b l) : ℤ) := by
  rw [b.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType hnd hall]
  exact (TauCeti.hasCartanType_classifiedDynkinType b).height_highestRoot_add_one
    (TauCeti.valid_classifiedDynkinType b)

/-- *The highest root has height $`|\Phi| / r - 1`*: for an irreducible reduced crystallographic
finite root system with base {lean}`b`, $`ht(\theta) + 1 = |\Phi| / r`, where $`r` is the number of
simple roots. -/
theorem height_highestRoot_add_one_eq_natCard_div_card_support (b : P.Base) :
    b.height b.highestRoot + 1 = ((Nat.card ι / b.support.card : ℕ) : ℤ) := by
  rw [← b.coxeterNumber_classifiedDynkinType_eq_natCard_div_card_support]
  exact (TauCeti.hasCartanType_classifiedDynkinType b).height_highestRoot_add_one
    (TauCeti.valid_classifiedDynkinType b)

end RootPairing.Base
