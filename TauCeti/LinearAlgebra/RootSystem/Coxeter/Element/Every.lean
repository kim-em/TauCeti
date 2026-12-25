/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Cyclotomic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Charpoly
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Classical
import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Exceptional
import scripts.DocRoles

set_option doc.verso true

/-!
# Every Coxeter element of an exceptional type has order the Coxeter number

A _Coxeter element_ is a product of all the simple reflections, each once, in any order. The Dynkin
diagrams $`E_6`, $`E_7`, $`E_8`, $`F_4`, $`G_2` are trees, so their vertices admit a one-degenerate
order (checked by {name}`decide`), and {name}`List.eq_of_isOneDegenerateOrder` shows that the order
and the characteristic polynomial of the product do not depend on the ordering:

```table
| type | $`h` | characteristic polynomial |
|---|---|---|
| $`E_6` | 12 | $`\Phi_{12} \Phi_3` |
| $`E_7` | 18 | $`\Phi_{18} \Phi_2` |
| $`E_8` | 30 | $`\Phi_{30}` |
| $`F_4` | 12 | $`\Phi_{12}` |
| $`G_2` | 6 | $`\Phi_6` |
```

The statements are phrased with {name}`TauCeti.HasCartanType`, so they apply to any base that the
classification has matched to a type. TauCeti's $`G_2` Cartan matrix is the transpose of Mathlib's
{name}`CartanMatrix.G₂`. Combining the classical and exceptional one-degenerate orders also gives
the uniform characteristic-polynomial theorem
{forward}`TauCeti.Coxeter.charpoly_of_hasCartanType_of_actsBy` across every
{forward_lean (ns := TauCeti.Coxeter)}`DynkinType`.

## Main results

* {forward}`TauCeti.Coxeter.exists_isOneDegenerateOrder_cartanMatrix`: every
  {forward_lean (ns := TauCeti.Coxeter)}`DynkinType`'s standard Cartan matrix admits a
  one-degenerate ordering of its vertices.
* {forward}`TauCeti.Coxeter.orderOf_wordProd_of_isOneDegenerateOrder_of_hasCartanType` and
  {forward}`TauCeti.Coxeter.charpoly_of_isOneDegenerateOrder_of_hasCartanType_of_actsBy`: for a base
  of Cartan type $`t` with a one-degenerate order, every Coxeter element has the order and the
  characteristic polynomial of the Coxeter element of the standard Cartan matrix of $`t`.
* {forward}`TauCeti.Coxeter.charpoly_of_hasCartanType_of_actsBy` and
  {forward}`TauCeti.Coxeter.orderOf_wordProd_of_hasCartanType`: for every Cartan type $`t`
  (classical or exceptional), every Coxeter element has the same characteristic polynomial on the
  simple roots and the same order as
  {forward_lean (ns := TauCeti.Coxeter)}`Matrix.coxeterElement (t : DynkinType).cartanMatrix`.
* {forward}`TauCeti.Coxeter.orderOf_wordProd_of_hasCartanType_E8` (and $`E_7`, $`E_6`, $`F_4`,
  $`G_2`): *every* Coxeter element of a base of type $`E_8` has order 30 (and 18, 12, 12, 6).
* {forward}`TauCeti.Coxeter.charpoly_of_hasCartanType_E8_of_actsBy` (and $`E_7`, $`E_6`, $`F_4`,
  $`G_2`): the matrix of every such Coxeter element on the simple roots has the characteristic
  polynomial in the table.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. V, §6.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, Cambridge University Press (1990),
  §§ 3.16–3.20.
-/

public section

open Matrix RootPairing TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] [IsDomain R] [CharZero R]

namespace RootPairing.Base

omit [IsDomain R] [CharZero R] in
/-- A one-degenerate order of a standard Cartan matrix transports to a base of that type: any
Coxeter element and the one in the numbering order are orderings of a common one-degenerate
order. -/
private theorem exists_isOneDegenerateOrder_of_cartanMatrix_eq {n : ℕ} (b : P.Base)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (e : b.support ≃ Fin n) (hA : ∀ i j, b.cartanMatrix i j = A (e i) (e j)) (S₀ : List (Fin n))
    (hel₀ : List.IsOneDegenerateOrder (fun i j : Fin n => A i j ≠ 0) S₀)
    (hperm₀ : S₀.Perm (List.finRange n))
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ S : List b.support, S.Nodup ∧
      List.IsOneDegenerateOrder (fun x y => b.cartanMatrix x y ≠ 0) S ∧ l.Perm S ∧
      ((List.finRange n).map e.symm).Perm S := by
  have hfun : (fun x y => A (e x) (e y) ≠ 0) = fun x y => b.cartanMatrix x y ≠ 0 := by
    funext x y; rw [hA]
  have hS : ((List.finRange n).map e.symm).Perm (S₀.map e.symm) := (hperm₀.map e.symm).symm
  have hndτ : ((List.finRange n).map e.symm).Nodup :=
    (List.nodup_finRange n).map e.symm.injective
  have hlτ : l.Perm ((List.finRange n).map e.symm) :=
    (List.perm_ext_iff_of_nodup hnd hndτ).2 fun i =>
      iff_of_true (hall i) (List.mem_map.2 ⟨e i, List.mem_finRange _, e.symm_apply_apply i⟩)
  exact ⟨_, hS.nodup_iff.1 hndτ, hfun ▸ hel₀.map_equiv e, hlτ.trans hS, hS⟩

end RootPairing.Base

namespace TauCeti.Coxeter

/-! ### The one-degenerate orders of the exceptional diagrams list every vertex -/

/-- The one-degenerate order of $`E_8` lists every vertex once. -/
private theorem perm_finRange_E8 :
    ([0, 2, 3, 1, 4, 5, 6, 7] : List (Fin 8)).Perm (List.finRange 8) := by
  decide

/-- The one-degenerate order of $`E_7` lists every vertex once. -/
private theorem perm_finRange_E7 :
    ([0, 2, 3, 1, 4, 5, 6] : List (Fin 7)).Perm (List.finRange 7) := by
  decide

/-- The one-degenerate order of $`E_6` lists every vertex once. -/
private theorem perm_finRange_E6 :
    ([0, 2, 3, 1, 4, 5] : List (Fin 6)).Perm (List.finRange 6) := by
  decide

/-- The one-degenerate order of $`F_4` lists every vertex once. -/
private theorem perm_finRange_F4 :
    ([0, 1, 2, 3] : List (Fin 4)).Perm (List.finRange 4) := by
  decide

/-- The one-degenerate order of $`G_2` lists every vertex once. -/
private theorem perm_finRange_G2 :
    ([0, 1] : List (Fin 2)).Perm (List.finRange 2) := by
  decide

/-- Every {name}`DynkinType`'s standard Cartan matrix has a one-degenerate ordering listing every
vertex once. -/
theorem exists_isOneDegenerateOrder_cartanMatrix (t : DynkinType) :
    ∃ S₀ : List (Fin t.rank),
      List.IsOneDegenerateOrder (fun i j => t.cartanMatrix i j ≠ 0) S₀ ∧
      S₀.Perm (List.finRange t.rank) := by
  cases t with
  | A n =>
    exact ⟨List.finRange n, DynkinType.cartanMatrix_A n ▸ isOneDegenerateOrder_A n,
      List.Perm.refl _⟩
  | B n =>
    exact ⟨List.finRange n, DynkinType.cartanMatrix_B n ▸ isOneDegenerateOrder_B n,
      List.Perm.refl _⟩
  | C n =>
    exact ⟨List.finRange n, DynkinType.cartanMatrix_C n ▸ isOneDegenerateOrder_C n,
      List.Perm.refl _⟩
  | D n =>
    exact ⟨(List.finRange n).reverse, DynkinType.cartanMatrix_D n ▸ isOneDegenerateOrder_D n,
      List.reverse_perm _⟩
  | E6 =>
    exact ⟨_, DynkinType.cartanMatrix_E6 ▸ isOneDegenerateOrder_E6, perm_finRange_E6⟩
  | E7 =>
    exact ⟨_, DynkinType.cartanMatrix_E7 ▸ isOneDegenerateOrder_E7, perm_finRange_E7⟩
  | E8 =>
    exact ⟨_, DynkinType.cartanMatrix_E8 ▸ isOneDegenerateOrder_E8, perm_finRange_E8⟩
  | F4 =>
    exact ⟨_, DynkinType.cartanMatrix_F4 ▸ isOneDegenerateOrder_F4, perm_finRange_F4⟩
  | G2 =>
    exact ⟨_, DynkinType.cartanMatrix_G2 ▸ isOneDegenerateOrder_G2, perm_finRange_G2⟩

/-! ### Independence of the ordering -/

/-- The characteristic polynomial of any Coxeter element of a base of Cartan type {lean}`t`, with
standard Cartan matrix {lean}`A`, is that of {lean}`coxeterElement A` when the diagram of {lean}`t`
has a one-degenerate order. -/
theorem charpoly_of_isOneDegenerateOrder_of_hasCartanType_of_actsBy [DecidableEq ι] {t : DynkinType}
    {A : Matrix (Fin t.rank) (Fin t.rank) ℤ} (ht : t.cartanMatrix = A) {S₀ : List (Fin t.rank)}
    (hel₀ : List.IsOneDegenerateOrder (fun i j => A i j ≠ 0) S₀)
    (hperm₀ : S₀.Perm (List.finRange t.rank)) {b : P.Base} (h : HasCartanType P b t)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) : W.charpoly = (coxeterElement A).charpoly := by
  subst ht
  obtain ⟨e, hA⟩ := (hasCartanType_iff b t).1 h
  obtain ⟨S, hndS, hel, hlS, hτS⟩ :=
    Base.exists_isOneDegenerateOrder_of_cartanMatrix_eq b _ e hA S₀ hel₀ hperm₀ hnd hall
  rw [hW.unique (b.actsBy_wordProd l),
    b.charpoly_prod_reflMatrix_eq_of_isOneDegenerateOrder hndS hel hlS hτS,
    b.prod_reflMatrix_eq _ e hA,
    coe_reindexAlgEquiv, charpoly_reindex]

/-- *Every Coxeter element of a base of Cartan type {lean}`t`* has the same characteristic
polynomial on the simple roots as {lean}`Matrix.coxeterElement t.cartanMatrix`. -/
theorem charpoly_of_hasCartanType_of_actsBy [DecidableEq ι] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = (coxeterElement t.cartanMatrix).charpoly := by
  obtain ⟨S₀, hel₀, hperm₀⟩ := exists_isOneDegenerateOrder_cartanMatrix t
  exact charpoly_of_isOneDegenerateOrder_of_hasCartanType_of_actsBy rfl hel₀ hperm₀ h hnd hall hW

/-- Any Coxeter element of a base of Cartan type {lean}`t`, with standard Cartan matrix {lean}`A`,
has the order of {lean}`coxeterElement A` when the diagram of {lean}`t` has a one-degenerate order.
-/
theorem orderOf_wordProd_of_isOneDegenerateOrder_of_hasCartanType [Finite ι] {t : DynkinType}
    {A : Matrix (Fin t.rank) (Fin t.rank) ℤ} (ht : t.cartanMatrix = A) {S₀ : List (Fin t.rank)}
    (hel₀ : List.IsOneDegenerateOrder (fun i j => A i j ≠ 0) S₀)
    (hperm₀ : S₀.Perm (List.finRange t.rank)) {b : P.Base} (h : HasCartanType P b t)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = orderOf (coxeterElement A) := by
  subst ht
  obtain ⟨e, hA⟩ := (hasCartanType_iff b t).1 h
  obtain ⟨S, hndS, hel, hlS, hτS⟩ :=
    Base.exists_isOneDegenerateOrder_of_cartanMatrix_eq b _ e hA S₀ hel₀ hperm₀ hnd hall
  rw [b.orderOf_wordProd_eq_of_isOneDegenerateOrder hndS hel hlS hτS,
    b.orderOf_wordProd_of_cartanMatrix_eq _ e hA]

/-- *Every Coxeter element of a base of Cartan type {lean}`t`* has the same order as
{lean}`Matrix.coxeterElement t.cartanMatrix`. -/
theorem orderOf_wordProd_of_hasCartanType [Finite ι] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = orderOf (coxeterElement t.cartanMatrix) := by
  obtain ⟨S₀, hel₀, hperm₀⟩ := exists_isOneDegenerateOrder_cartanMatrix t
  exact orderOf_wordProd_of_isOneDegenerateOrder_of_hasCartanType rfl hel₀ hperm₀ h hnd hall

/-! ### The exceptional types -/

variable {b : P.Base} {l : List b.support}

/-- *Every Coxeter element of a base of type $`E_6` has order 12.* -/
theorem orderOf_wordProd_of_hasCartanType_E6 [Finite ι] (h : HasCartanType P b .E6) (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) : orderOf (wordProd P b l) = 12 := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_E6]
  exact orderOf_coxE6

/-- *Every Coxeter element of a base of type $`E_7` has order 18.* -/
theorem orderOf_wordProd_of_hasCartanType_E7 [Finite ι] (h : HasCartanType P b .E7) (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) : orderOf (wordProd P b l) = 18 := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_E7]
  exact orderOf_coxE7

/-- *Every Coxeter element of a base of type $`E_8` has order 30.* -/
theorem orderOf_wordProd_of_hasCartanType_E8 [Finite ι] (h : HasCartanType P b .E8) (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) : orderOf (wordProd P b l) = 30 := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_E8]
  exact orderOf_coxE8

/-- *Every Coxeter element of a base of type $`F_4` has order 12.* -/
theorem orderOf_wordProd_of_hasCartanType_F4 [Finite ι] (h : HasCartanType P b .F4) (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) : orderOf (wordProd P b l) = 12 := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_F4]
  exact orderOf_coxF4

/-- *Every Coxeter element of a base of type $`G_2` has order 6.* -/
theorem orderOf_wordProd_of_hasCartanType_G2 [Finite ι] (h : HasCartanType P b .G2) (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) : orderOf (wordProd P b l) = 6 := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_G2]
  exact orderOf_coxG2

/-- *Every Coxeter element of a base of type $`E_6`* has characteristic polynomial
$`\Phi_{12} \Phi_3` on the simple roots. -/
theorem charpoly_of_hasCartanType_E6_of_actsBy [DecidableEq ι] (h : HasCartanType P b .E6)
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = Polynomial.cyclotomic 12 ℤ * Polynomial.cyclotomic 3 ℤ := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_E6]
  exact charpoly_coxE6

/-- *Every Coxeter element of a base of type $`E_7`* has characteristic polynomial
$`\Phi_{18} \Phi_2` on the simple roots. -/
theorem charpoly_of_hasCartanType_E7_of_actsBy [DecidableEq ι] (h : HasCartanType P b .E7)
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = Polynomial.cyclotomic 18 ℤ * Polynomial.cyclotomic 2 ℤ := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_E7]
  exact charpoly_coxE7

/-- *Every Coxeter element of a base of type $`E_8`* has characteristic polynomial $`\Phi_{30}` on
the simple roots. -/
theorem charpoly_of_hasCartanType_E8_of_actsBy [DecidableEq ι] (h : HasCartanType P b .E8)
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = Polynomial.cyclotomic 30 ℤ := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_E8]
  exact charpoly_coxE8

/-- *Every Coxeter element of a base of type $`F_4`* has characteristic polynomial $`\Phi_{12}` on
the simple roots. -/
theorem charpoly_of_hasCartanType_F4_of_actsBy [DecidableEq ι] (h : HasCartanType P b .F4)
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = Polynomial.cyclotomic 12 ℤ := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_F4]
  exact charpoly_coxF4

/-- *Every Coxeter element of a base of type $`G_2`* has characteristic polynomial $`\Phi_6` on the
simple roots. -/
theorem charpoly_of_hasCartanType_G2_of_actsBy [DecidableEq ι] (h : HasCartanType P b .G2)
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = Polynomial.cyclotomic 6 ℤ := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_G2]
  exact charpoly_coxG2

end TauCeti.Coxeter

end
