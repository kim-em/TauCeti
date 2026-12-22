/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ScalarTorus
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalars in the Mumford–Tate group

Let $`V = \mathbb{Q}^n` and let $`h : S \to \operatorname{GL}(V)_{\mathbb{R}}` be a homomorphism
from the Deligne torus. If $`V` is pure of weight $`m \ne 0`, its weight cocharacter
$`w_h = h \circ w` is $`t \mapsto t^m \cdot 1`, defined over $`\mathbb{Q}`. This file shows that if
$`t \mapsto t^m \cdot 1` factors through $`h`, the Mumford–Tate group contains the scalar subgroup
of $`\operatorname{GL}(V)`, which is its center, a copy of $`\mathbb{G}_m` when $`0 < n`. The
factorization is a hypothesis of the theorem here; for a Hodge structure pure of weight $`m` it
holds with $`g` the weight morphism $`w : \mathbb{G}_m \to S`.

The proof is on coordinate rings. The cocharacter $`t \mapsto t^m \cdot 1` is the weight cocharacter
{forward_lean}`TauCeti.GeneralLinear.weightCocharacter (R := ℚ) (N := n) (fun _ ↦ m)`, and it
lands in $`\operatorname{MT}(h)`
({name}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_toIdeal_le_ker`), so the Mumford–Tate ideal lies
in the kernel of its comorphism. For $`m \ne 0` that kernel is the center ideal
({name}`TauCeti.GeneralLinear.ker_weightCocharacter_const`). Scheme-theoretically, the image of
$`t \mapsto t^m \cdot 1` is the whole scalar subgroup.

The hypothesis $`m \ne 0` is needed: for the trivial Hodge structure on $`\mathbb{Q}`, of weight
zero, the Mumford–Tate group is trivial
({name}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_eq_augmentation_iff`), while the scalar subgroup
of $`\operatorname{GL}_1` is all of $`\operatorname{GL}_1`.

## Main declarations

* {forward}`TauCeti.DeligneTorus.mumfordTateHopfIdeal_le_centerDefiningIdeal`: if
  $`t \mapsto t^m \cdot 1`, $`m \ne 0`, factors through $`h` after extending scalars to
  $`\mathbb{R}`, then $`\operatorname{MT}(h)` contains the scalars, the center of
  $`\operatorname{GL}_n`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, Aside after 2.16, p. 31.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat
open scoped LaurentPolynomial

namespace TauCeti.DeligneTorus

/-- *The Mumford–Tate group contains the scalars when the weight is nonzero.* Let
$`h : S \to \operatorname{GL}_{n,\mathbb{R}}` and $`m \ne 0`, and suppose that the cocharacter
$`t \mapsto t^m \cdot 1` of $`\operatorname{GL}_n` over $`\mathbb{Q}` (the weight cocharacter
{lean}`TauCeti.GeneralLinear.weightCocharacter (R := ℚ) (N := n) (fun _ ↦ m)`) factors through
{lean}`h` after extending scalars to $`\mathbb{R}`, as
$`\mathbb{G}_{m,\mathbb{R}} \to S \to \operatorname{GL}_{n,\mathbb{R}}`. For a rational Hodge
structure pure of weight {lean}`m`, this is the weight cocharacter $`w_h = h \circ w`; the
factorization is a hypothesis here. Then the Mumford–Tate group contains the scalar subgroup of
$`\operatorname{GL}_n`, its center, a copy of $`\mathbb{G}_m` when $`0 < n`. -/
theorem mumfordTateHopfIdeal_le_centerDefiningIdeal {n : ℕ}
    {h : baseChange (K := ℝ) (GeneralLinear.coordinateHopfAlgebra ℚ n) ⟶
      _root_.CommHopfAlgCat.of ℝ S} {m : ℤ} (hm : m ≠ 0)
    (g : _root_.CommHopfAlgCat.of ℝ S ⟶
      baseChange (K := ℝ) (_root_.CommHopfAlgCat.of ℚ ℚ[T;T⁻¹]))
    (hg : h ≫ g = baseChangeMap (K := ℝ) (_root_.CommHopfAlgCat.ofHom
      (GeneralLinear.weightCocharacter (R := ℚ) (N := n) (fun _ ↦ m)))) :
    mumfordTateHopfIdeal h ≤ centerDefiningIdeal (GeneralLinear.coordinateHopfAlgebra ℚ n) := by
  intro x hx
  have hker := BialgHom.mem_ker_toAlgHom_toRingHom.mp
    (mumfordTateHopfIdeal_toIdeal_le_ker _ g hg (HopfIdeal.mem_toIdeal.mpr hx))
  rw [_root_.CommHopfAlgCat.hom_ofHom] at hker
  rw [← GeneralLinear.ker_weightCocharacter_const n ℚ hm]
  exact (HopfIdeal.mem_ker _).mpr hker

end TauCeti.DeligneTorus
