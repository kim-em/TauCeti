/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Bilinear
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Toral forms and the toral bicharacter of a Cartan datum

For a Cartan datum with simple roots $`\alpha_i`, coroots $`h_i` and symmetrizer $`d_i`, the pairing
of the two Borel halves of the quantized enveloping algebra pairs the toral generators by a
bicharacter $`\beta` on the coweight lattice $`Y` with
$`\beta(d_ih_i, y) = q^{\langle\alpha_i, y\rangle}` in both orders. It comes from a symmetric
rational form $`b` on $`Y` with $`b(d_ih_i, y) = \langle\alpha_i, y\rangle`: after clearing
denominators by $`N > 0` and adjoining $`t` with $`t^N = q`, $`\beta(y, z) = t^{N b(y, z)}`.

A {forward (full := TauCeti.CartanDatum.ToralForm)}`CartanDatum.ToralForm` records the integer form
$`B = N b` and a positive scale $`N > 0`: a symmetric $`\mathbb{Z}`-bilinear form on $`Y` with
$`B(d_ih_i, y) = N\langle\alpha_i, y\rangle`. Such a form is consistent on the span of the $`d_ih_i`
because $`\langle\alpha_i, d_jh_j\rangle = d_ja_{ji} = d_ia_{ij} = \langle\alpha_j, d_ih_i\rangle`;
away from that span it is a choice, and it may be degenerate. For a unit $`t` of a commutative
monoid, {forward (full := TauCeti.CartanDatum.ToralForm.bichar)}`ToralForm.bichar` is the
bicharacter $`\beta(y, z) = t^B(y, z)` ({name}`AddChar.zpowBichar`). It is symmetric, takes the
values $`u^{\langle\alpha_i, y\rangle}` at $`(d_ih_i, y)` and at $`(y, d_ih_i)` when $`t^N = u`,
and, when $`t` has infinite order, $`\beta(y, \cdot)` is trivial exactly when $`y` lies in the
radical of $`B`.

## Main definitions

* {forward}`TauCeti.CartanDatum.ToralForm`: a symmetric integer form on $`Y` extending $`N` times
  $`(d_ih_i, y) \mapsto \langle\alpha_i, y\rangle`.
* {forward}`TauCeti.CartanDatum.ToralForm.bichar`: the bicharacter $`\beta(y, z) = t^B(y, z)`.

## Main results

* {forward}`TauCeti.CartanDatum.ToralForm.bichar_simpleTorus_left`,
  {forward}`TauCeti.CartanDatum.ToralForm.bichar_simpleTorus_right`:
  $`\beta(d_ih_i, y) = \beta(y, d_ih_i) = u^{\langle\alpha_i, y\rangle}`.
* {forward}`TauCeti.CartanDatum.ToralForm.bichar_degreeTorus_left`: the same on
  $`\kappa(\nu) = \Sigma \nu_i d_ih_i`.
* {forward}`TauCeti.CartanDatum.ToralForm.forall_bichar_eq_one_iff`: the radical of the bicharacter
  is the radical of $`B`.

The existence of a toral form for a datum whose coweight lattice is free of finite rank is not
part of this file.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), §4.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A *toral form* of a Cartan datum: a symmetric integer form $`B` on the coweight lattice and a
positive scale $`N > 0` with $`B(d_ih_i, y) = N\langle\alpha_i, y\rangle`. Equivalently, $`B` is
$`N` times a symmetric rational form $`b` with $`b(d_ih_i, y) = \langle\alpha_i, y\rangle`. -/
structure ToralForm where
  /-- The integer form $`B = N b`. -/
  form : LinearMap.BilinForm ℤ Y
  /-- The positive scale $`N` clearing the denominators of $`b`. -/
  scale : ℕ
  /-- The scale is positive. -/
  scale_pos : 0 < scale
  /-- The form is symmetric. -/
  isSymm : form.IsSymm
  /-- On the simple toral directions the form is $`N` times the root pairing. -/
  form_simpleTorus (i : ι) (y : Y) : form (D.simpleTorus i) y = scale * D.pairing (D.root i) y

namespace ToralForm

attribute [simp] form_simpleTorus

variable {D} (T : D.ToralForm)

/-- The form in the second argument at a simple toral direction. -/
@[simp]
theorem form_simpleTorus_right (i : ι) (y : Y) :
    T.form y (D.simpleTorus i) = T.scale * D.pairing (D.root i) y := by
  rw [← T.isSymm.eq, T.form_simpleTorus]

/-- The form at $`\kappa(\nu) = \Sigma \nu_i d_ih_i` is $`N` times the pairing with
$`\Sigma \nu_i \alpha_i`. -/
theorem form_degreeTorus (ν : ι →₀ ℕ) (y : Y) :
    T.form (D.degreeTorus ν) y =
      T.scale * D.pairing (Finsupp.linearCombination ℤ D.root
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y := by
  induction ν using Finsupp.induction_linear with
  | zero => simp [D.degreeTorus_zero]
  | add μ ν hμ hν =>
    simp only [D.degreeTorus_add, map_add, LinearMap.add_apply, hμ, hν, mul_add]
  | single i n =>
    rw [D.degreeTorus_single, map_nsmul, LinearMap.smul_apply, T.form_simpleTorus]
    simp [Finsupp.linearCombination_single, mul_left_comm]

variable {M : Type*} [CommMonoid M]

/-- The *toral bicharacter* $`\beta(y, z) = t^B(y, z)` of a toral form, for a unit {lean}`t`: the
bicharacter {name}`AddChar.zpowBichar` of the form. -/
def bichar (t : Mˣ) : AddChar Y (AddChar Y M) :=
  AddChar.zpowBichar (LinearMap.toAddMonoidHom'.comp T.form.toAddMonoidHom) t

/-- The toral bicharacter is {lean}`t` raised to the form. -/
@[simp]
theorem bichar_apply (t : Mˣ) (y z : Y) : T.bichar t y z = ↑(t ^ T.form y z) := by
  simp [bichar]

/-- The toral bicharacter is symmetric. -/
theorem bichar_comm (t : Mˣ) (y z : Y) : T.bichar t y z = T.bichar t z y :=
  AddChar.zpowBichar_comm t (fun _ _ => T.isSymm.eq _ _) y z

/-- $`\beta(d_ih_i, y) = u^{\langle\alpha_i, y\rangle}` when $`t^N = u`. -/
theorem bichar_simpleTorus_left {t u : Mˣ} (ht : t ^ T.scale = u) (i : ι) (y : Y) :
    T.bichar t (D.simpleTorus i) y = ↑(u ^ D.pairing (D.root i) y) := by
  rw [bichar_apply, T.form_simpleTorus, zpow_mul, zpow_natCast, ht]

/-- $`\beta(y, d_ih_i) = u^{\langle\alpha_i, y\rangle}` when $`t^N = u`. -/
theorem bichar_simpleTorus_right {t u : Mˣ} (ht : t ^ T.scale = u) (i : ι) (y : Y) :
    T.bichar t y (D.simpleTorus i) = ↑(u ^ D.pairing (D.root i) y) := by
  rw [bichar_comm, T.bichar_simpleTorus_left ht]

/-- $`\beta(\kappa(\nu), y) = u^{\langle\Sigma \nu_i \alpha_i, y\rangle}` when $`t^N = u`. -/
theorem bichar_degreeTorus_left {t u : Mˣ} (ht : t ^ T.scale = u) (ν : ι →₀ ℕ) (y : Y) :
    T.bichar t (D.degreeTorus ν) y =
      ↑(u ^ D.pairing (Finsupp.linearCombination ℤ D.root
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)) y) := by
  rw [bichar_apply, T.form_degreeTorus, zpow_mul, zpow_natCast, ht]

/-- *The radical of the toral bicharacter.* For {lean}`t` of infinite order, $`\beta(y, z) = 1` for
every $`z` exactly when {lean}`y` lies in the radical of the form. -/
theorem forall_bichar_eq_one_iff {t : Mˣ} (ht : ¬IsOfFinOrder t) (y : Y) :
    (∀ z, T.bichar t y z = 1) ↔ y ∈ LinearMap.ker T.form := by
  rw [bichar, AddChar.forall_zpowBichar_eq_one_iff _ ht, LinearMap.mem_ker]
  simp [AddMonoidHom.ext_iff, LinearMap.ext_iff]

end ToralForm

end CartanDatum

end TauCeti
