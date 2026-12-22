/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Group.End
public import TauCeti.Algebra.AlgebraicGroup.Frobenius.GeneralLinear
public import TauCeti.Algebra.CharP.Frobenius.Basic
public import TauCeti.Algebra.Lie.F4.ShortRoot.PointsFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius of the short-root type-F4 carrier

{name}`TauCeti.F4ShortRoot.groupScheme` is the explicit short-root type-$`F_4` Chevalley carrier
over $`\mathbb{Z}`, the Kostant toral closure built from the $`26`-dimensional representation with
highest weight $`\varpi_4` and its admissible lattice, and {name}`TauCeti.F4ShortRoot.points`
applied to $`A` realizes its $`A`-valued points as a subgroup of $`\operatorname{GL}_{26}(A)`. Over
a commutative ring $`A` of exponential characteristic $`p`, entrywise $`p^k`-th powers are a
homomorphism of value rings, so the carrier's functoriality turns them into a group endomorphism of
its points.

This file names that endomorphism {forward}`TauCeti.F4ShortRoot.frobenius` and records its
characteristic equations:

```
F (g)ᵢⱼ = gᵢⱼ ^ (p ^ k),
F (xᵢ(u)) = xᵢ(u ^ (p ^ k)),
F (t(s)) = t(s ^ (p ^ k)).
```

The zeroth iterate is the identity, exponents add under composition and multiply under taking
powers in the endomorphism monoid, and the fixed points are the points of the same carrier over
the Frobenius-fixed subring of $`A`.

The $`F_4` diagram has no nontrivial symmetry, so the only twist a Steinberg endomorphism built on
this carrier can carry is the special isogeny of characteristic two, whose square is the ordinary
two-power Frobenius, the case $`p = 2` and $`k = 1` below; that isogeny is not constructed in this
file. Nothing here asserts reductivity, maximality of the weight torus, an identification of the
carrier's root datum, or any finiteness or simplicity statement.

## Main declarations

* {forward}`TauCeti.F4ShortRoot.frobenius`: the $`p^k`-power Frobenius on the carrier's points.
* {forward}`TauCeti.F4ShortRoot.coe_frobenius` and
  {forward (full := TauCeti.F4ShortRoot.coe_frobenius_apply)}`coe_frobenius_apply`: its matrix and
  entrywise actions.
* {forward}`TauCeti.F4ShortRoot.frobenius_rootSubgroupPoints`: its action on every numbered
  simple-root subgroup.
* {forward}`TauCeti.F4ShortRoot.frobenius_weightTorusPoints`: its action on the split weight torus.
* {forward}`TauCeti.F4ShortRoot.frobenius_zero`,
  {forward (full := TauCeti.F4ShortRoot.frobenius_add)}`frobenius_add` and
  {forward (full := TauCeti.F4ShortRoot.frobenius_pow)}`frobenius_pow`: its iteration laws.
* {forward}`TauCeti.F4ShortRoot.frobenius_eq_self_iff` and
  {forward}`TauCeti.F4ShortRoot.map_subtype_fixedSubgroup_frobenius_eq`: which points it fixes, and
  the identification of the fixed subgroup with the points over the Frobenius-fixed subring.

## References

* R. W. Carter, _Finite Groups of Lie Type: Conjugacy Classes and Complex Characters_, §1.17.
* R. W. Carter, _Simple Groups of Lie Type_, §§4.4 and 11.3.
* J. C. Jantzen, _Representations of Algebraic Groups_, II.1.
* The corresponding formal type-$`E_7` construction in
  {module -checked}`TauCeti.Algebra.Lie.E7.Minuscule.Frobenius`.
-/

public section

namespace TauCeti.F4ShortRoot

universe v

noncomputable section

variable (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-- *The $`p^k`-power Frobenius endomorphism of the short-root type-$`F_4` carrier*,
the functorial map on points induced by the iterated Frobenius endomorphism of the value ring.

For {lean}`p` prime, $`0 < k` and {lean}`A` an algebraic closure of {lean}`ZMod p`, this is the
$`q`-power Frobenius of the carrier's points for $`q = p^k`. -/
def frobenius : points A →* points A :=
  (pointsPresentation A).map (pointsPresentation A) (iterateFrobenius A p k)

/-- The Frobenius endomorphism of the short-root type-$`F_4` carrier acts by entrywise Frobenius.

This is not a {tactic}`simp` lemma because {forward}`coe_frobenius_apply` is the canonical
coefficient-level normal form. -/
theorem coe_frobenius (g : points A) :
    (frobenius p k A g : _root_.Matrix.GeneralLinearGroup (Fin 26) A) =
      _root_.Matrix.GeneralLinearGroup.map (iterateFrobenius A p k) g := by
  rw [frobenius, GeneralLinear.IntegralPointsPresentation.coe_map]

/-- Entrywise, the Frobenius endomorphism raises each matrix coefficient to its $`p^k`-th
power. -/
@[simp]
theorem coe_frobenius_apply (g : points A) (i j : Fin 26) :
    ((frobenius p k A g : _root_.Matrix.GeneralLinearGroup (Fin 26) A) :
        _root_.Matrix (Fin 26) (Fin 26) A) i j =
      ((g : _root_.Matrix.GeneralLinearGroup (Fin 26) A) :
        _root_.Matrix (Fin 26) (Fin 26) A) i j ^ p ^ k := by
  rw [coe_frobenius, _root_.Matrix.GeneralLinearGroup.map_apply, iterateFrobenius_def]

/-- *Frobenius raises the parameter of every numbered type-$`F_4` simple-root subgroup to its
$`p^k`-th power*, on both the raising and the lowering generators. -/
@[simp]
theorem frobenius_rootSubgroupPoints (i : Fin 4 ⊕ Fin 4) (u : Multiplicative A) :
    frobenius p k A (rootSubgroupPoints i A u) =
      rootSubgroupPoints i A
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ p ^ k)) := by
  rw [frobenius, map_rootSubgroupPoints]
  exact Subtype.ext (by rw [iterateFrobenius_def])

/-- *Frobenius raises every coordinate of the pinned split weight torus to its $`p^k`-th
power.* -/
@[simp]
theorem frobenius_weightTorusPoints (s : Fin 4 → Aˣ) :
    frobenius p k A (weightTorusPoints A s) = weightTorusPoints A (s ^ p ^ k) := by
  rw [frobenius, map_weightTorusPoints, map_iterateFrobenius_units_eq_pow]

/-- The zeroth Frobenius iterate is the identity on the short-root type-$`F_4` carrier's point
group. -/
@[simp]
theorem frobenius_zero : frobenius p 0 A = MonoidHom.id _ := by
  rw [frobenius, iterateFrobenius_zero, GeneralLinear.IntegralPointsPresentation.map_id]

/-- Frobenius iterates add under composition on the short-root type-$`F_4` carrier's point group. -/
theorem frobenius_add (m : ℕ) :
    frobenius p (k + m) A = (frobenius p k A).comp (frobenius p m A) := by
  rw [frobenius, frobenius, frobenius, iterateFrobenius_add,
    GeneralLinear.IntegralPointsPresentation.map_comp (Q := pointsPresentation A)]

/-- *Frobenius exponents multiply under taking powers*: the {lean}`m`-th power of the $`p^k`-power
Frobenius of the short-root type-$`F_4` carrier, in the endomorphism monoid of its points, is its
$`p^{k \cdot m}`-power Frobenius. -/
-- `Monoid.End` is definitionally a bundled `MonoidHom`; the `show` picks its composition monoid
-- structure before the power is elaborated.
theorem frobenius_pow (m : ℕ) :
    (show Monoid.End _ from frobenius p k A) ^ m = frobenius p (k * m) A :=
  Monoid.End.pow_eq_of_add_eq_comp (fun j => frobenius p j A) (frobenius_zero p A)
    (fun a b => frobenius_add p a A b) k m

/-- A short-root type-$`F_4` carrier point is fixed by Frobenius exactly when all of its matrix
entries lie in the Frobenius-fixed subring. -/
@[simp]
theorem frobenius_eq_self_iff (g : points A) :
    frobenius p k A g = g ↔
      ∀ i j, ((g : _root_.Matrix.GeneralLinearGroup (Fin 26) A) :
        _root_.Matrix (Fin 26) (Fin 26) A) i j ∈ frobeniusFixedSubring A p k := by
  rw [← SetLike.coe_eq_coe, coe_frobenius,
    _root_.Matrix.GeneralLinearGroup.map_iterateFrobenius_eq_self_iff]

/-- *The Frobenius-fixed points of the short-root type-$`F_4` carrier are its points
over the Frobenius-fixed subring.* No finiteness of either side is asserted. -/
theorem map_subtype_fixedSubgroup_frobenius_eq :
    (fixedSubgroup (frobenius p k A)).map (points A).subtype =
      (points ↥(frobeniusFixedSubring A p k)).map
        (_root_.Matrix.GeneralLinearGroup.map (frobeniusFixedSubring A p k).subtype) := by
  rw [TauCeti.map_subtype_fixedSubgroup_of_coe_eq (frobenius p k A) _
      (coe_frobenius p k A), points_def A, points_def ↥(frobeniusFixedSubring A p k),
    TauCeti.GeneralLinear.map_hopfIdealPointsSubgroup_frobeniusFixedSubring]

end

end TauCeti.F4ShortRoot
