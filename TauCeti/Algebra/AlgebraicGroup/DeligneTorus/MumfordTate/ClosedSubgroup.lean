/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Classification
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mumford–Tate group as a closed subgroup scheme

Let $`G` be an affine group over $`\mathbb{Q}` with coordinate Hopf algebra $`H`, and let
$`h : S \to G_{\mathbb{R}}` be a homomorphism from the Deligne torus. The Mumford–Tate ideal of $`h`
cuts out a closed subgroup scheme $`\operatorname{MT}(h)` of $`G = \operatorname{Spec} H`
({forward}`TauCeti.DeligneTorus.mumfordTateClosedSubgroup`). Closed subgroup schemes of
$`\operatorname{Spec} H` correspond to Hopf ideals of $`H`, reversing inclusions
({name}`TauCeti.CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup`), so the minimality of the
Mumford–Tate ideal becomes minimality of $`\operatorname{MT}(h)`: it is contained in a closed
subgroup scheme $`P` of $`G` exactly when the Hopf ideal of $`P` consists of rational functions
vanishing on $`h(S)`, that is, exactly when $`h` factors through the real extension of $`P`.

## Main declarations

* {forward_lean}`TauCeti.DeligneTorus.mumfordTateClosedSubgroup h`: the Mumford–Tate group as a
  closed subgroup scheme of $`\operatorname{Spec} H`.
* {forward}`TauCeti.DeligneTorus.mumfordTateClosedSubgroup_le_quotientClosedSubgroup_iff`:
  $`\operatorname{MT}(h)` lies in the closed subgroup cut out by a Hopf ideal $`I` exactly when $`I`
  lies in the rational coordinate kernel $`K_h`.
* {forward}`TauCeti.DeligneTorus.mumfordTateClosedSubgroup_le_iff`: *minimality*;
  $`\operatorname{MT}(h)` lies in a closed subgroup scheme $`P` exactly when $`h` factors through
  the real extension of $`P`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, Theorem 2.14, proof of (a), p. 30, and
  the aside after Definition 2.16, p. 31.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat

namespace TauCeti.DeligneTorus

variable {H : _root_.CommHopfAlgCat.{0} ℚ}

/-- *The Mumford–Tate group as a closed subgroup scheme* of $`G = \operatorname{Spec} H`: the closed
subgroup scheme cut out by the Mumford–Tate ideal of {lean}`h`. It is the smallest closed subgroup
scheme of $`G` through whose real extension {lean}`h` factors
({forward}`TauCeti.DeligneTorus.mumfordTateClosedSubgroup_le_iff`).
-/
noncomputable def mumfordTateClosedSubgroup
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    ClosedSubgroupScheme
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).obj (Opposite.op H)) :=
  quotientClosedSubgroup H (mumfordTateHopfIdeal h)

/-- $`\operatorname{MT}(h)` is the closed subgroup scheme cut out by the Mumford–Tate ideal. -/
theorem mumfordTateClosedSubgroup_def
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    mumfordTateClosedSubgroup h = quotientClosedSubgroup H (mumfordTateHopfIdeal h) :=
  (rfl)

/-- The Hopf ideal recovered from $`\operatorname{MT}(h)` by the classification of closed subgroup
schemes is the Mumford–Tate ideal. -/
@[simp↓]
theorem hopfIdealOrderIsoClosedSubgroup_symm_apply_mumfordTateClosedSubgroup
    (h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S) :
    (hopfIdealOrderIsoClosedSubgroup H).symm (mumfordTateClosedSubgroup h) =
      OrderDual.toDual (mumfordTateHopfIdeal h) := by
  rw [mumfordTateClosedSubgroup_def,
    hopfIdealOrderIsoClosedSubgroup_symm_apply_quotientClosedSubgroup]

/-- $`\operatorname{MT}(h)` lies in the closed subgroup scheme cut out by a Hopf ideal {lean}`I`
exactly when every function in {lean}`I` vanishes on $`h(S)`. -/
@[simp]
theorem mumfordTateClosedSubgroup_le_quotientClosedSubgroup_iff
    {h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S} {I : HopfIdeal ℚ H} :
    mumfordTateClosedSubgroup h ≤ quotientClosedSubgroup H I ↔
      I.toIdeal ≤ rationalCoordinateKernel h := by
  rw [mumfordTateClosedSubgroup_def, quotientClosedSubgroup_le_iff,
    le_mumfordTateHopfIdeal_iff_toIdeal_le_rationalCoordinateKernel]

/-- *Minimality of the Mumford–Tate group scheme.* $`\operatorname{MT}(h)` is contained in a closed
subgroup scheme {lean}`P` of $`G` exactly when {lean}`h` factors through the real extension of
{lean}`P`: when {lean}`h` kills the real extension of the Hopf ideal of {lean}`P`. -/
theorem mumfordTateClosedSubgroup_le_iff
    {h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S}
    {P : ClosedSubgroupScheme
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).obj (Opposite.op H))} :
    mumfordTateClosedSubgroup h ≤ P ↔
      (baseChangeHopfIdeal (K := ℝ)
        (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup H).symm P))).toIdeal ≤
        RingHom.ker h.hom.toAlgHom.toRingHom := by
  conv_lhs => rw [← hopfIdealOrderIsoClosedSubgroup_apply_symm_apply H P]
  rw [mumfordTateClosedSubgroup_def, quotientClosedSubgroup_le_iff, le_mumfordTateHopfIdeal_iff]

/-- *Minimality of the Mumford–Tate group scheme, rational form.* $`\operatorname{MT}(h)` is
contained in a closed subgroup scheme {lean}`P` of $`G` exactly when the Hopf ideal of {lean}`P`
lies in the rational coordinate kernel $`K_h`. -/
theorem mumfordTateClosedSubgroup_le_iff_le_rationalCoordinateKernel
    {h : baseChange (K := ℝ) H ⟶ _root_.CommHopfAlgCat.of ℝ S}
    {P : ClosedSubgroupScheme
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).obj (Opposite.op H))} :
    mumfordTateClosedSubgroup h ≤ P ↔
      (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup H).symm P)).toIdeal ≤
        rationalCoordinateKernel h := by
  conv_lhs => rw [← hopfIdealOrderIsoClosedSubgroup_apply_symm_apply H P]
  exact mumfordTateClosedSubgroup_le_quotientClosedSubgroup_iff

end TauCeti.DeligneTorus
