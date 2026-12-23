/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.AlgebraicTopology.ConfigurationSpace.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import scripts.DocRoles

set_option doc.verso true

/-!
# Configuration spaces of the open unit disc

The configuration spaces of $`n` points of the open unit disc
$`D = \{w \in \mathbb{C} \mid \|w\| < 1\}` are
{forward_lean}`TauCeti.OrderedConfiguration (Fin n) (Metric.ball (0 : ℂ) 1)` and
{forward_lean}`TauCeti.UnorderedConfiguration (Fin n) (Metric.ball (0 : ℂ) 1)`. This file compares
them with the configuration spaces of the plane and fixes their basepoints.

Mathlib's {name}`Homeomorph.unitBall` is the homeomorphism $`z \mapsto z / \sqrt{1 + \|z\|^2}` of
$`\mathbb{C}` onto $`D`, with inverse $`w \mapsto w / \sqrt{1 - \|w\|^2}`. Moving every point of a
configuration by it gives the homeomorphism
{lean}`(Homeomorph.unitBall (E := ℂ)).orderedConfigurationCongr` of ordered configuration spaces,
which commutes with relabelling by {forward_lean}`Equiv.Perm (Fin n)`, and the homeomorphism
{lean}`(Homeomorph.unitBall (E := ℂ)).unorderedConfigurationCongr` of unordered configuration
spaces, which commutes with the order-forgetting projections. Their inverses are induced by
{lean}`(Homeomorph.unitBall (E := ℂ)).symm`. In particular the configuration spaces of the disc are
path connected, as those of the plane are.

The basepoint {forward_lean}`TauCeti.OrderedConfiguration.discBase n` is the image of the plane
basepoint $`(0, 1, \ldots, n - 1)`: the points $`k / \sqrt{1 + k^2}` of the horizontal diameter of
$`D`, which increase with $`k`. The unordered basepoint
{forward_lean}`TauCeti.UnorderedConfiguration.discBase n` is its image, and it is the image of the
unordered plane basepoint.

## Main declarations

* {forward}`TauCeti.OrderedConfiguration.instPathConnectedSpaceBall`: the ordered configuration
  space of the open unit disc is path connected.
* {forward}`TauCeti.OrderedConfiguration.discBase`,
  {forward}`TauCeti.UnorderedConfiguration.discBase`: the basepoints of the configuration spaces of
  the disc.
* {forward}`TauCeti.OrderedConfiguration.coe_discBase_apply`: the points of the basepoint are the
  real numbers $`k / \sqrt{1 + k^2}`.
* {forward}`TauCeti.OrderedConfiguration.strictMono_re_discBase`: they increase with their labels.
* {forward}`TauCeti.UnorderedConfiguration.unitBall_unorderedConfigurationCongr_planeBase`: the
  homeomorphism of unordered configuration spaces sends the plane basepoint to the disc basepoint.

## References

* J. S. Birman and T. E. Brendle, _Braids: a survey_, arXiv:math/0409205, §1.1, for the
  configuration spaces of the plane and of the disc.
-/

public section

open Metric

namespace TauCeti

variable {n : ℕ}

namespace OrderedConfiguration

/-- The ordered configuration space of the open unit disc is path connected, being homeomorphic to
that of the plane. -/
instance instPathConnectedSpaceBall {ι : Type*} [Countable ι] :
    PathConnectedSpace (OrderedConfiguration ι (ball (0 : ℂ) 1)) :=
  Homeomorph.unitBall.orderedConfigurationCongr.pathConnectedSpace

/-- The standard basepoint of the ordered configuration space of the open unit disc: the image of
the plane basepoint $`(0, 1, \ldots, n - 1)` under $`z \mapsto z / \sqrt{1 + \|z\|^2}`, that is, the
points $`k / \sqrt{1 + k^2}` of the horizontal diameter, in this order. -/
noncomputable def discBase (n : ℕ) : OrderedConfiguration (Fin n) (ball (0 : ℂ) 1) :=
  Homeomorph.unitBall.orderedConfigurationCongr (planeBase n)

@[simp]
theorem unitBall_orderedConfigurationCongr_planeBase :
    Homeomorph.unitBall.orderedConfigurationCongr (planeBase n) = discBase n :=
  (rfl)

/-- The {lean}`k`-th point of the disc basepoint is the real number $`k / \sqrt{1 + k^2}`. -/
@[simp]
theorem coe_discBase_apply (k : Fin n) :
    ((discBase n).val k : ℂ) = (((k : ℕ) : ℝ) / √(1 + ((k : ℕ) : ℝ) ^ 2) : ℝ) := by
  rw [← unitBall_orderedConfigurationCongr_planeBase,
    Homeomorph.orderedConfigurationCongr_apply_val, Homeomorph.unitBall_apply_coe]
  simp [OpenPartialHomeomorph.univUnitBall_apply, div_eq_inv_mul]

/-- The points of the disc basepoint lie on the horizontal diameter. -/
theorem im_discBase_apply (k : Fin n) : ((discBase n).val k : ℂ).im = 0 := by
  rw [coe_discBase_apply, Complex.ofReal_im]

/-- The points of the disc basepoint increase from left to right with their labels. -/
theorem strictMono_re_discBase : StrictMono fun k : Fin n ↦ ((discBase n).val k : ℂ).re := by
  simp only [coe_discBase_apply, Complex.ofReal_re, ← Real.sin_arctan]
  exact Real.sin_arctan_strictMono.comp (Nat.strictMono_cast.comp Fin.val_strictMono)

end OrderedConfiguration

namespace UnorderedConfiguration

/-- The standard basepoint of the unordered configuration space of the open unit disc: the set of
points $`k / \sqrt{1 + k^2}` of the horizontal diameter, for $`k < n`. -/
noncomputable def discBase (n : ℕ) : UnorderedConfiguration (Fin n) (ball (0 : ℂ) 1) :=
  mk (OrderedConfiguration.discBase n)

@[simp]
theorem mk_discBase (n : ℕ) : mk (OrderedConfiguration.discBase n) = discBase n :=
  (rfl)

/-- The homeomorphism of unordered configuration spaces induced by
$`z \mapsto z / \sqrt{1 + \|z\|^2}` sends the plane basepoint to the disc basepoint. -/
@[simp]
theorem unitBall_unorderedConfigurationCongr_planeBase :
    Homeomorph.unitBall.unorderedConfigurationCongr (planeBase n) = discBase n := by
  rw [← mk_planeBase, Homeomorph.unorderedConfigurationCongr_mk,
    OrderedConfiguration.unitBall_orderedConfigurationCongr_planeBase, mk_discBase]

end UnorderedConfiguration

end TauCeti
