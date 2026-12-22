/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import TauCeti.Data.ZMod.NegOnePow
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor signs for cyclically graded complexes

Complexes graded by {forward_lean}`ZMod n`, with differential $`d : C_p \longrightarrow C_{p-1}`
({name}`ComplexShape.down`) or $`d : C_p \longrightarrow C_{p+1}` ({name}`ComplexShape.up`), have a
tensor product with the Koszul differential
$`d(x \otimes y) = d(x) \otimes y + (-1)^{|x|} x \otimes d(y)` when $`n` is even, and the sign
$`(-1)^{|x|}` is then well defined. This file supplies the corresponding
{name}`ComplexShape.TensorSigns` datum, which Mathlib provides only for {lean}`ComplexShape.down ℕ`
and {lean}`ComplexShape.up ℤ`. Through Mathlib's {name}`TotalComplexShape` instance it gives the
tensor product of cyclically graded complexes, Mathlib's monoidal structure
{name (scope := "Mathlib.Algebra.Homology.Monoidal")}`HomologicalComplex.monoidalCategory` and the
Künneth map
{name (scope := "TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic")}`HomologicalComplex.homologyKunneth`
on these shapes; over a field the Künneth map is then an isomorphism
({name (scope := "TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic")}`HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi`).
Periodic Floer complexes, graded by {lean}`ZMod 8` or {lean}`ZMod 4` once an absolute lift of their
relative grading is chosen, are the motivating examples.

The sign is forced. For every tensor sign datum on {forward_lean}`ComplexShape.down (ZMod n)` or
{forward_lean}`ComplexShape.up (ZMod n)`, the sign of the class of an integer $`k` is $`(-1)^k`,
since the sign is $`1` in degree $`0` and changes along each differential. Hence there is at most
one such datum, and none when $`n` is odd: the class of $`n` is $`0`, whose sign is $`1`, while
$`(-1)^n = -1`. For even $`n` the sign $`(-1)^p` is well defined on
{forward_lean (ns := ComplexShape)}`(p : ZMod n)`, and it is a tensor sign datum. So such a datum
exists exactly when $`2 \mid n`.

The {name}`TotalComplexShapeSymmetry` instances carry the Koszul sign $`(-1)^{p \cdot q}` in
bidegree $`(p, q)`, again well defined for even $`n`, and are compatible with their own transposes
({name}`TotalComplexShapeSymmetrySymmetry`). They give Mathlib's isomorphisms
{name (scope := "Mathlib.Algebra.Homology.TotalComplexSymmetry")}`HomologicalComplex₂.totalFlipIso`
between the total complex of a bicomplex and that of its flip; on the bicomplex of a tensor product
this is $`x \otimes y \mapsto (-1)^{|x| \cdot |y|} y \otimes x`. These are the cyclic analogues of
Mathlib's instance for {lean}`ComplexShape.up ℤ` and of
{name (scope := "TauCeti.Algebra.Homology.ComplexShape.Signs")}`HomologicalComplex₂.totalComplexShapeSymmetryDownNat`.

A double complex whose columns, indexed by $`\mathbb{Z}`, are $`n`-periodic complexes has an
$`n`-periodic total complex, for any $`n`: the instance
{forward}`ComplexShape.totalComplexShapeUpIntUpZMod` places the bidegree $`(p, q)` in degree
$`p + q` of {forward_lean}`ZMod n`, with sign $`(-1)^p` on the vertical differential. Since the sign
depends only on the integer $`p`, no parity condition on $`n` is needed.

## Main definitions and results

* {forward}`ComplexShape.tensorSignsDownZMod`, {forward}`ComplexShape.tensorSignsUpZMod`: the tensor
  signs on the cyclic shapes, for $`n` even, with sign {name}`ZMod.negOnePow` of $`p` at $`p`
  ({forward}`ComplexShape.ε_down_zmod_eq_negOnePow`,
  {forward}`ComplexShape.ε_up_zmod_eq_negOnePow`).
* {forward}`ComplexShape.ε_down_zmod_intCast`, {forward}`ComplexShape.ε_up_zmod_intCast`: every
  tensor sign datum on a cyclic shape has sign {forward_lean}`Int.negOnePow k` at the class of
  $`k : \mathbb{Z}`.
* {forward}`ComplexShape.two_dvd_of_tensorSigns_down_zmod`,
  {forward}`ComplexShape.two_dvd_of_tensorSigns_up_zmod`: no tensor sign datum exists on a cyclic
  shape of odd order.
* {forward}`ComplexShape.nonempty_tensorSigns_down_zmod_iff`,
  {forward}`ComplexShape.nonempty_tensorSigns_up_zmod_iff` and the {name}`Subsingleton` instances: a
  tensor sign datum exists exactly when $`2 \mid n`, and it is unique.
* {forward}`ComplexShape.totalComplexShapeSymmetryDownZMod`,
  {forward}`ComplexShape.totalComplexShapeSymmetryUpZMod`: the Koszul symmetry signs, computed by
  {forward}`ComplexShape.σ_down_zmod_eq_negOnePow`, {forward}`ComplexShape.σ_up_zmod_eq_negOnePow`
  and, at integer classes, {forward}`ComplexShape.σ_down_zmod_intCast` and
  {forward}`ComplexShape.σ_up_zmod_intCast`.
* {forward}`ComplexShape.totalComplexShapeUpIntUpZMod`: the total complex shape of a double complex
  of $`n`-periodic complexes, computed by {forward}`ComplexShape.π_up_int_up_zmod`,
  {forward}`ComplexShape.ε₁_up_int_up_zmod` and {forward}`ComplexShape.ε₂_up_int_up_zmod`.
-/

public section

namespace ComplexShape

variable {n : ℕ}

section Down

variable [TensorSigns (down (ZMod n))]

/-- The sign of a tensor sign datum on {lean}`ComplexShape.down (ZMod n)` at the class of an integer
{lean}`k` is $`(-1)^k`. -/
@[simp]
theorem ε_down_zmod_intCast (k : ℤ) : (down (ZMod n)).ε k = k.negOnePow :=
  ZMod.apply_intCast_eq_negOnePow _ (ε_zero _) (fun _ ↦ neg_eq_iff_eq_neg.mp (ε_succ _ rfl).symm) k

/-- The sign of a tensor sign datum on {lean}`ComplexShape.down (ZMod n)` at the class of a natural
number {lean}`k` is $`(-1)^k`. -/
@[simp]
theorem ε_down_zmod_natCast (k : ℕ) : (down (ZMod n)).ε k = (-1) ^ k := by
  rw [← Int.cast_natCast, ε_down_zmod_intCast, Int.negOnePow_def, zpow_natCast]

/-- The sign of a tensor sign datum on {lean}`ComplexShape.down (ZMod n)` at a numeral {lean}`k` is
$`(-1)^k`. -/
@[simp]
theorem ε_down_zmod_ofNat (k : ℕ) [k.AtLeastTwo] :
    (down (ZMod n)).ε (no_index (OfNat.ofNat k) : ZMod n) = (-1) ^ (OfNat.ofNat k : ℕ) := by
  have h := ε_down_zmod_natCast (n := n) (OfNat.ofNat k)
  rwa [Nat.cast_ofNat] at h

/-- The sign of a tensor sign datum on {lean}`ComplexShape.down (ZMod n)` at $`1` is $`-1`. -/
@[simp]
theorem ε_down_zmod_one : (down (ZMod n)).ε 1 = -1 := by
  simpa using ε_down_zmod_natCast (n := n) 1

/-- The sign of a tensor sign datum on {lean}`ComplexShape.down (ZMod n)` at {lean}`p` is $`(-1)^k`
for the integer representative $`k` of {lean}`p`. -/
theorem ε_down_zmod (p : ZMod n) : (down (ZMod n)).ε p = (p.cast : ℤ).negOnePow := by
  have h := ε_down_zmod_intCast (n := n) (p.cast : ℤ)
  rwa [ZMod.intCast_zmod_cast] at h

end Down

/-- *There are no tensor signs in odd order.* A tensor sign datum on
{lean}`ComplexShape.down (ZMod n)` forces {lean}`n` to be even. -/
theorem two_dvd_of_tensorSigns_down_zmod [TensorSigns (down (ZMod n))] : 2 ∣ n := by
  have h : (down (ZMod n)).ε (n : ℕ) = (-1) ^ n := ε_down_zmod_natCast n
  rw [ZMod.natCast_self, ε_zero, eq_comm, neg_one_pow_eq_one_iff_even (by decide)] at h
  exact h.two_dvd

/-- A tensor sign datum on {lean}`ComplexShape.down (ZMod n)` is unique. -/
instance : Subsingleton (TensorSigns (down (ZMod n))) where
  allEq s t := by
    have h (p : ZMod n) : s.ε' p = t.ε' p :=
      (@ε_down_zmod n s p).trans (@ε_down_zmod n t p).symm
    cases s; cases t
    congr
    exact MonoidHom.ext h

section Up

variable [TensorSigns (up (ZMod n))]

/-- The sign of a tensor sign datum on {lean}`ComplexShape.up (ZMod n)` at the class of an integer
{lean}`k` is $`(-1)^k`. -/
@[simp]
theorem ε_up_zmod_intCast (k : ℤ) : (up (ZMod n)).ε k = k.negOnePow :=
  ZMod.apply_intCast_eq_negOnePow _ (ε_zero _) (fun _ ↦ ε_succ _ rfl) k

/-- The sign of a tensor sign datum on {lean}`ComplexShape.up (ZMod n)` at the class of a natural
number {lean}`k` is $`(-1)^k`. -/
@[simp]
theorem ε_up_zmod_natCast (k : ℕ) : (up (ZMod n)).ε k = (-1) ^ k := by
  rw [← Int.cast_natCast, ε_up_zmod_intCast, Int.negOnePow_def, zpow_natCast]

/-- The sign of a tensor sign datum on {lean}`ComplexShape.up (ZMod n)` at a numeral {lean}`k` is
$`(-1)^k`. -/
@[simp]
theorem ε_up_zmod_ofNat (k : ℕ) [k.AtLeastTwo] :
    (up (ZMod n)).ε (no_index (OfNat.ofNat k) : ZMod n) = (-1) ^ (OfNat.ofNat k : ℕ) := by
  have h := ε_up_zmod_natCast (n := n) (OfNat.ofNat k)
  rwa [Nat.cast_ofNat] at h

/-- The sign of a tensor sign datum on {lean}`ComplexShape.up (ZMod n)` at $`1` is $`-1`. -/
@[simp]
theorem ε_up_zmod_one : (up (ZMod n)).ε 1 = -1 := by
  simpa using ε_up_zmod_natCast (n := n) 1

/-- The sign of a tensor sign datum on {lean}`ComplexShape.up (ZMod n)` at {lean}`p` is $`(-1)^k`
for the integer representative $`k` of {lean}`p`. -/
theorem ε_up_zmod (p : ZMod n) : (up (ZMod n)).ε p = (p.cast : ℤ).negOnePow := by
  have h := ε_up_zmod_intCast (n := n) (p.cast : ℤ)
  rwa [ZMod.intCast_zmod_cast] at h

end Up

/-- *There are no tensor signs in odd order.* A tensor sign datum on
{lean}`ComplexShape.up (ZMod n)` forces {lean}`n` to be even. -/
theorem two_dvd_of_tensorSigns_up_zmod [TensorSigns (up (ZMod n))] : 2 ∣ n := by
  have h : (up (ZMod n)).ε (n : ℕ) = (-1) ^ n := ε_up_zmod_natCast n
  rw [ZMod.natCast_self, ε_zero, eq_comm, neg_one_pow_eq_one_iff_even (by decide)] at h
  exact h.two_dvd

/-- A tensor sign datum on {lean}`ComplexShape.up (ZMod n)` is unique. -/
instance : Subsingleton (TensorSigns (up (ZMod n))) where
  allEq s t := by
    have h (p : ZMod n) : s.ε' p = t.ε' p :=
      (@ε_up_zmod n s p).trans (@ε_up_zmod n t p).symm
    cases s; cases t
    congr
    exact MonoidHom.ext h

section Even

variable [Fact (2 ∣ n)]

/-- The tensor signs on {lean}`ComplexShape.down (ZMod n)` for even {lean}`n`: the sign of $`p` is
{name}`ZMod.negOnePow` $`p = (-1)^p` ({forward}`ComplexShape.ε_down_zmod_eq_negOnePow`). -/
instance tensorSignsDownZMod : TensorSigns (down (ZMod n)) where
  ε' := MonoidHom.mk' (fun p ↦ p.toAdd.negOnePow) fun p q ↦ ZMod.negOnePow_add p.toAdd q.toAdd
  rel_add p q r (hpq : q + 1 = p) := by rw [down_Rel, ← hpq, add_right_comm]
  add_rel p q r (hpq : q + 1 = p) := by rw [down_Rel, ← hpq, add_assoc]
  ε'_succ := by
    rintro _ q rfl
    -- `ε'` applied to `q` is `ZMod.negOnePow q`, by the definition of `MonoidHom.mk'`.
    change q.negOnePow = -(q + 1).negOnePow
    rw [ZMod.negOnePow_add_one, neg_neg]

/-- The tensor signs on {lean}`ComplexShape.up (ZMod n)` for even {lean}`n`: the sign of $`p` is
{name}`ZMod.negOnePow` $`p = (-1)^p` ({forward}`ComplexShape.ε_up_zmod_eq_negOnePow`). -/
instance tensorSignsUpZMod : TensorSigns (up (ZMod n)) where
  ε' := MonoidHom.mk' (fun p ↦ p.toAdd.negOnePow) fun p q ↦ ZMod.negOnePow_add p.toAdd q.toAdd
  rel_add p q r (hpq : p + 1 = q) := by rw [up_Rel, ← hpq, add_right_comm]
  add_rel p q r (hpq : p + 1 = q) := by rw [up_Rel, ← hpq, add_assoc]
  ε'_succ := by
    rintro p _ rfl
    -- `ε'` applied to `p` is `ZMod.negOnePow p`, by the definition of `MonoidHom.mk'`.
    change (p + 1).negOnePow = -p.negOnePow
    rw [ZMod.negOnePow_add_one]

/-- For even {lean}`n`, the sign of the tensor sign datum on {lean}`ComplexShape.down (ZMod n)` at
{lean}`p` is {lean}`ZMod.negOnePow p`. -/
@[simp]
theorem ε_down_zmod_eq_negOnePow (p : ZMod n) : (down (ZMod n)).ε p = p.negOnePow := by
  rw [ε_down_zmod, ZMod.negOnePow_eq]

/-- For even {lean}`n`, the sign of the tensor sign datum on {lean}`ComplexShape.up (ZMod n)` at
{lean}`p` is {lean}`ZMod.negOnePow p`. -/
@[simp]
theorem ε_up_zmod_eq_negOnePow (p : ZMod n) : (up (ZMod n)).ε p = p.negOnePow := by
  rw [ε_up_zmod, ZMod.negOnePow_eq]

/-- The Koszul symmetry of the total complex of a bicomplex graded by {lean}`ZMod n` with {lean}`n`
even, with differentials of {lean}`ComplexShape.down (ZMod n)`: the sign in bidegree $`(p, q)` is
{name}`ZMod.negOnePow` $`(p \cdot q) = (-1)^{p \cdot q}`
({forward}`ComplexShape.σ_down_zmod_intCast`). -/
@[simps -isSimp]
instance totalComplexShapeSymmetryDownZMod :
    TotalComplexShapeSymmetry (down (ZMod n)) (down (ZMod n)) (down (ZMod n)) where
  symm p q := add_comm q p
  σ p q := (p * q).negOnePow
  σ_ε₁ := by
    rintro _ p rfl q
    dsimp
    rw [ε_down_zmod_eq_negOnePow, mul_one, add_mul, one_mul, add_comm, ZMod.negOnePow_add]
  σ_ε₂ := by
    rintro p _ q rfl
    dsimp
    rw [ε_down_zmod_eq_negOnePow, one_mul, mul_add, mul_one, ZMod.negOnePow_add, mul_assoc,
      Int.units_mul_self, mul_one]

/-- The Koszul symmetry of the total complex of a bicomplex graded by {lean}`ZMod n` with {lean}`n`
even, with differentials of {lean}`ComplexShape.up (ZMod n)`: the sign in bidegree $`(p, q)` is
{name}`ZMod.negOnePow` $`(p \cdot q) = (-1)^{p \cdot q}`
({forward}`ComplexShape.σ_up_zmod_intCast`). -/
@[simps -isSimp]
instance totalComplexShapeSymmetryUpZMod :
    TotalComplexShapeSymmetry (up (ZMod n)) (up (ZMod n)) (up (ZMod n)) where
  symm p q := add_comm q p
  σ p q := (p * q).negOnePow
  σ_ε₁ := by
    rintro p _ rfl q
    dsimp
    rw [ε_up_zmod_eq_negOnePow, mul_one, add_mul, one_mul, ZMod.negOnePow_add, mul_left_comm,
      Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    dsimp
    rw [ε_up_zmod_eq_negOnePow, one_mul, mul_add, mul_one, ZMod.negOnePow_add]

/-- For even {lean}`n`, the Koszul symmetry sign on {lean}`ComplexShape.down (ZMod n)` in bidegree
$`(p, q)` is {lean}`ZMod.negOnePow (p * q)`. The cast lemmas such as
{forward}`ComplexShape.σ_down_zmod_intCast` have higher {tactic}`simp` priority, so that
{tactic}`simp` reaches {forward_lean}`Int.negOnePow (k * l)` rather than stopping at the sign of the
product of the casts. -/
@[simp]
theorem σ_down_zmod_eq_negOnePow (p q : ZMod n) :
    σ (down (ZMod n)) (down (ZMod n)) (down (ZMod n)) p q = (p * q).negOnePow := by
  rw [σ, totalComplexShapeSymmetryDownZMod_σ]

/-- For even {lean}`n`, the Koszul symmetry sign on {lean}`ComplexShape.up (ZMod n)` in bidegree
$`(p, q)` is {lean}`ZMod.negOnePow (p * q)`. The cast lemmas such as
{forward}`ComplexShape.σ_up_zmod_intCast` have higher {tactic}`simp` priority, so that
{tactic}`simp` reaches {forward_lean}`Int.negOnePow (k * l)` rather than stopping at the sign of the
product of the casts. -/
@[simp]
theorem σ_up_zmod_eq_negOnePow (p q : ZMod n) :
    σ (up (ZMod n)) (up (ZMod n)) (up (ZMod n)) p q = (p * q).negOnePow := by
  rw [σ, totalComplexShapeSymmetryUpZMod_σ]

/-- The Koszul symmetry signs on {lean}`ComplexShape.down (ZMod n)` are symmetric in the two
factors. -/
instance : TotalComplexShapeSymmetrySymmetry (down (ZMod n)) (down (ZMod n)) (down (ZMod n)) where
  σ_symm p q := by rw [σ_down_zmod_eq_negOnePow, σ_down_zmod_eq_negOnePow, mul_comm]

/-- The Koszul symmetry signs on {lean}`ComplexShape.up (ZMod n)` are symmetric in the two factors.
-/
instance : TotalComplexShapeSymmetrySymmetry (up (ZMod n)) (up (ZMod n)) (up (ZMod n)) where
  σ_symm p q := by rw [σ_up_zmod_eq_negOnePow, σ_up_zmod_eq_negOnePow, mul_comm]

/-- The Koszul symmetry sign on {lean}`ComplexShape.down (ZMod n)` at the classes of integers
{lean}`k` and {lean}`l` is $`(-1)^{k \cdot l}`. -/
@[simp high]
theorem σ_down_zmod_intCast (k l : ℤ) :
    σ (down (ZMod n)) (down (ZMod n)) (down (ZMod n)) k l = (k * l).negOnePow := by
  rw [σ_down_zmod_eq_negOnePow, ← Int.cast_mul, ZMod.negOnePow_intCast]

/-- The Koszul symmetry sign on {lean}`ComplexShape.down (ZMod n)` at the classes of natural numbers
{lean}`k` and {lean}`l` is $`(-1)^{k \cdot l}`. -/
@[simp high]
theorem σ_down_zmod_natCast (k l : ℕ) :
    σ (down (ZMod n)) (down (ZMod n)) (down (ZMod n)) k l = (-1) ^ (k * l) := by
  rw [σ_down_zmod_eq_negOnePow, ← Nat.cast_mul, ZMod.negOnePow_natCast]

/-- The Koszul symmetry sign on {lean}`ComplexShape.down (ZMod n)` at numerals {lean}`k` and
{lean}`l` is $`(-1)^{k \cdot l}`. -/
@[simp high]
theorem σ_down_zmod_ofNat (k l : ℕ) [k.AtLeastTwo] [l.AtLeastTwo] :
    σ (down (ZMod n)) (down (ZMod n)) (down (ZMod n)) (no_index (OfNat.ofNat k) : ZMod n)
      (no_index (OfNat.ofNat l) : ZMod n) = (-1) ^ ((OfNat.ofNat k : ℕ) * (OfNat.ofNat l : ℕ)) := by
  have h := σ_down_zmod_natCast (n := n) (OfNat.ofNat k) (OfNat.ofNat l)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

/-- The Koszul symmetry sign on {lean}`ComplexShape.down (ZMod n)` at $`(p, q)` is
$`(-1)^{k \cdot l}` for the integer representatives $`k` and $`l` of {lean}`p` and {lean}`q`. -/
theorem σ_down_zmod (p q : ZMod n) :
    σ (down (ZMod n)) (down (ZMod n)) (down (ZMod n)) p q =
      ((p.cast : ℤ) * (q.cast : ℤ)).negOnePow := by
  have h := σ_down_zmod_intCast (n := n) (p.cast : ℤ) (q.cast : ℤ)
  rwa [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h

/-- The Koszul symmetry sign on {lean}`ComplexShape.up (ZMod n)` at the classes of integers
{lean}`k` and {lean}`l` is $`(-1)^{k \cdot l}`. -/
@[simp high]
theorem σ_up_zmod_intCast (k l : ℤ) :
    σ (up (ZMod n)) (up (ZMod n)) (up (ZMod n)) k l = (k * l).negOnePow := by
  rw [σ_up_zmod_eq_negOnePow, ← Int.cast_mul, ZMod.negOnePow_intCast]

/-- The Koszul symmetry sign on {lean}`ComplexShape.up (ZMod n)` at the classes of natural numbers
{lean}`k` and {lean}`l` is $`(-1)^{k \cdot l}`. -/
@[simp high]
theorem σ_up_zmod_natCast (k l : ℕ) :
    σ (up (ZMod n)) (up (ZMod n)) (up (ZMod n)) k l = (-1) ^ (k * l) := by
  rw [σ_up_zmod_eq_negOnePow, ← Nat.cast_mul, ZMod.negOnePow_natCast]

/-- The Koszul symmetry sign on {lean}`ComplexShape.up (ZMod n)` at numerals {lean}`k` and {lean}`l`
is $`(-1)^{k \cdot l}`. -/
@[simp high]
theorem σ_up_zmod_ofNat (k l : ℕ) [k.AtLeastTwo] [l.AtLeastTwo] :
    σ (up (ZMod n)) (up (ZMod n)) (up (ZMod n)) (no_index (OfNat.ofNat k) : ZMod n)
      (no_index (OfNat.ofNat l) : ZMod n) = (-1) ^ ((OfNat.ofNat k : ℕ) * (OfNat.ofNat l : ℕ)) := by
  have h := σ_up_zmod_natCast (n := n) (OfNat.ofNat k) (OfNat.ofNat l)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

/-- The Koszul symmetry sign on {lean}`ComplexShape.up (ZMod n)` at $`(p, q)` is $`(-1)^{k \cdot l}`
for the integer representatives $`k` and $`l` of {lean}`p` and {lean}`q`. -/
theorem σ_up_zmod (p q : ZMod n) :
    σ (up (ZMod n)) (up (ZMod n)) (up (ZMod n)) p q =
      ((p.cast : ℤ) * (q.cast : ℤ)).negOnePow := by
  have h := σ_up_zmod_intCast (n := n) (p.cast : ℤ) (q.cast : ℤ)
  rwa [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h

end Even

/-- *Tensor signs on a cyclic shape exist exactly in even order.* -/
theorem nonempty_tensorSigns_down_zmod_iff : Nonempty (TensorSigns (down (ZMod n))) ↔ 2 ∣ n :=
  ⟨fun ⟨_⟩ ↦ two_dvd_of_tensorSigns_down_zmod, fun h ↦ have : Fact (2 ∣ n) := ⟨h⟩; ⟨inferInstance⟩⟩

/-- *Tensor signs on a cyclic shape exist exactly in even order.* -/
theorem nonempty_tensorSigns_up_zmod_iff : Nonempty (TensorSigns (up (ZMod n))) ↔ 2 ∣ n :=
  ⟨fun ⟨_⟩ ↦ two_dvd_of_tensorSigns_up_zmod, fun h ↦ have : Fact (2 ∣ n) := ⟨h⟩; ⟨inferInstance⟩⟩

section Mixed

/-- The total complex shape of a double complex whose columns $`K_p`, for $`p : \mathbb{Z}`, are
{lean}`n`-periodic complexes: the term in bidegree $`(p, q)` lies in degree $`p + q` of
{lean}`ZMod n`, the horizontal differential has sign $`1` and the vertical differential on the
column $`p` has sign $`(-1)^p`, as for Mathlib's total complex shape of {lean}`ComplexShape.up ℤ`.
No parity condition on {lean}`n` is needed, since the sign depends only on the integer $`p`. -/
instance totalComplexShapeUpIntUpZMod :
    TotalComplexShape (up ℤ) (up (ZMod n)) (up (ZMod n)) where
  π x := (x.1 : ZMod n) + x.2
  ε₁ _ := 1
  ε₂ x := x.1.negOnePow
  rel₁ := by
    rintro p _ rfl q
    simp only [up_Rel, Int.cast_add, Int.cast_one]
    exact add_right_comm _ _ _
  rel₂ := by
    rintro p q _ rfl
    exact add_assoc (p : ZMod n) q 1
  ε₂_ε₁ := by
    rintro p _ q _ rfl rfl
    simp [Int.negOnePow_succ]

/-- In the total complex shape of a double complex of {lean}`n`-periodic complexes, the bidegree
$`(p, q)` lies in degree $`p + q`. -/
@[simp]
theorem π_up_int_up_zmod (p : ℤ) (q : ZMod n) :
    π (up ℤ) (up (ZMod n)) (up (ZMod n)) (p, q) = p + q :=
  rfl

/-- In the total complex shape of a double complex of {lean}`n`-periodic complexes, the horizontal
differential has sign $`1`. -/
@[simp]
theorem ε₁_up_int_up_zmod (x : ℤ × ZMod n) : ε₁ (up ℤ) (up (ZMod n)) (up (ZMod n)) x = 1 :=
  rfl

/-- In the total complex shape of a double complex of {lean}`n`-periodic complexes, the vertical
differential on the column {lean}`p` has sign $`(-1)^p`. -/
@[simp]
theorem ε₂_up_int_up_zmod (p : ℤ) (q : ZMod n) :
    ε₂ (up ℤ) (up (ZMod n)) (up (ZMod n)) (p, q) = p.negOnePow :=
  rfl

end Mixed

end ComplexShape
