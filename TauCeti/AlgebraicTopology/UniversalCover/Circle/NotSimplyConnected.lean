/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.NotSimplyConnected
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The circle is not simply connected

The circle computation
$`\pi_1(\operatorname{AddCircle}(p)) \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z})`
({name}`AddCircle.fundamentalGroupMulEquiv`) has an immediate qualitative payoff: since
{lean}`Multiplicative ℤ` is nontrivial and infinite, so is the fundamental group of the circle, and
therefore the circle is *not simply connected*. Being non-simply-connected, it is not contractible,
and it is not homotopy equivalent (in particular, not homeomorphic) to any simply connected space;
in particular the circle is not homotopy equivalent to the real line nor to any real normed space.

These are the standard topological consequences of $`\pi_1(S^1) \cong \mathbb{Z}`, extending the
circle computation to the classical fact that the circle and the line are topologically distinct.

The nontriviality and infinitude of the fundamental group are transported from
{lean}`Multiplicative ℤ` along the circle equivalence. Non-simple-connectivity then follows because
a simply connected space has a subsingleton fundamental group. The homotopy-equivalence
statements consume Mathlib's transfer of {name}`SimplyConnectedSpace` along a homotopy equivalence
({name}`ContinuousMap.HomotopyEquiv.simplyConnectedSpace`) and the contractibility of a real
topological vector space ({name}`RealTopologicalVectorSpace.contractibleSpace`). No Mathlib code is
vendored.

The same consequences for Mathlib's complex unit circle {name}`Circle` follow from
{name}`Circle.fundamentalGroupMulEquiv`.

## Main declarations

* {forward}`AddCircle.nontrivial_fundamentalGroup`, {forward}`AddCircle.infinite_fundamentalGroup`:
  the fundamental group of $`\operatorname{AddCircle}(p)` ($`p \ne 0`), at any basepoint, is
  nontrivial and infinite.
* {forward}`AddCircle.not_simplyConnectedSpace`: $`\operatorname{AddCircle}(p)` is not simply
  connected.
* {forward}`AddCircle.not_contractibleSpace`: $`\operatorname{AddCircle}(p)` is not contractible.
* {forward}`AddCircle.isEmpty_homotopyEquiv_of_simplyConnectedSpace`,
  {forward}`AddCircle.isEmpty_homotopyEquiv_real`: {forward_lean}`AddCircle p` is not homotopy
  equivalent to a simply connected space, nor to $`\mathbb{R}`.
* {forward}`UnitAddCircle.nontrivial_fundamentalGroup_zero`,
  {forward}`UnitAddCircle.infinite_fundamentalGroup_zero`,
  {forward}`UnitAddCircle.not_simplyConnectedSpace`, {forward}`UnitAddCircle.not_contractibleSpace`
  and {forward}`UnitAddCircle.isEmpty_homotopyEquiv_real`: the specialisations to the unit circle
  $`S^1 = \mathbb{R} / \mathbb{Z}`.
* {forward}`Circle.nontrivial_fundamentalGroup`, {forward}`Circle.infinite_fundamentalGroup`: the
  complex unit circle's fundamental group is nontrivial and infinite.
* {forward}`Circle.not_simplyConnectedSpace`, {forward}`Circle.not_contractibleSpace`: the complex
  unit circle is not simply connected or contractible.
* {forward}`Circle.isEmpty_homotopyEquiv_of_simplyConnectedSpace`,
  {forward}`Circle.isEmpty_homotopyEquiv_real`: the complex unit circle is not homotopy equivalent
  to a simply connected space, nor to $`\mathbb{R}`.
-/

public section

open scoped ContinuousMap

namespace AddCircle

variable (p : ℝ)

/-- The fundamental group of the circle {lean}`AddCircle p` ($`p \ne 0`), based at any point
{lean}`x`, is nontrivial. See {name}`fundamentalGroupMulEquiv` for the full winding-number
classification. -/
theorem nontrivial_fundamentalGroup (hp : p ≠ 0) (x : AddCircle p) :
    Nontrivial (FundamentalGroup (AddCircle p) x) := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (fundamentalGroupMulEquiv p hp ⟨e, rfl⟩).toEquiv.nontrivial

/-- The fundamental group of the circle {lean}`AddCircle p` ($`p \ne 0`), based at any point
{lean}`x`, is infinite. See {name}`fundamentalGroupMulEquiv` for the full winding-number
classification. -/
theorem infinite_fundamentalGroup (hp : p ≠ 0) (x : AddCircle p) :
    Infinite (FundamentalGroup (AddCircle p) x) := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact Infinite.of_injective _ (fundamentalGroupMulEquiv p hp ⟨e, rfl⟩).symm.injective

/-- The fundamental group of the circle {lean}`AddCircle p` ($`p \ne 0`), based at $`0`, is
nontrivial. -/
theorem nontrivial_fundamentalGroup_zero (hp : p ≠ 0) :
    Nontrivial (FundamentalGroup (AddCircle p) 0) :=
  nontrivial_fundamentalGroup p hp 0

/-- The fundamental group of the circle {lean}`AddCircle p` ($`p \ne 0`), based at $`0`, is
infinite. -/
theorem infinite_fundamentalGroup_zero (hp : p ≠ 0) :
    Infinite (FundamentalGroup (AddCircle p) 0) :=
  infinite_fundamentalGroup p hp 0

/-- The circle {lean}`AddCircle p` ($`p \ne 0`) is *not simply connected*: its fundamental group is
nontrivial, whereas a simply connected space has a subsingleton fundamental group. -/
theorem not_simplyConnectedSpace (hp : p ≠ 0) : ¬ SimplyConnectedSpace (AddCircle p) :=
  haveI := nontrivial_fundamentalGroup_zero p hp
  TauCeti.not_simplyConnectedSpace_of_nontrivial_fundamentalGroup (0 : AddCircle p)

/-- The circle {lean}`AddCircle p` ($`p \ne 0`) is *not contractible*: a contractible space is
simply connected, and the circle is not. -/
theorem not_contractibleSpace (hp : p ≠ 0) : ¬ ContractibleSpace (AddCircle p) :=
  TauCeti.not_contractibleSpace_of_not_simplyConnectedSpace (not_simplyConnectedSpace p hp)

/-- The circle {lean}`AddCircle p` ($`p \ne 0`) is not homotopy equivalent (in particular, not
homeomorphic) to any simply connected space: simple connectivity transfers along homotopy
equivalences, and the circle is not simply connected. -/
theorem isEmpty_homotopyEquiv_of_simplyConnectedSpace (hp : p ≠ 0)
    (Y : Type*) [TopologicalSpace Y] [SimplyConnectedSpace Y] :
    IsEmpty (AddCircle p ≃ₕ Y) :=
  TauCeti.isEmpty_homotopyEquiv_of_not_simplyConnectedSpace (not_simplyConnectedSpace p hp) Y

/-- The circle {lean}`AddCircle p` ($`p \ne 0`) is not homotopy equivalent (in particular, not
homeomorphic) to the real line: the circle is not simply connected but $`\mathbb{R}` is
contractible. -/
theorem isEmpty_homotopyEquiv_real (hp : p ≠ 0) : IsEmpty (AddCircle p ≃ₕ ℝ) :=
  TauCeti.isEmpty_homotopyEquiv_real_of_not_simplyConnectedSpace (not_simplyConnectedSpace p hp)

end AddCircle

namespace UnitAddCircle

/-- The fundamental group of the unit circle $`S^1 = \mathbb{R} / \mathbb{Z}`, based at $`0`, is
nontrivial. -/
theorem nontrivial_fundamentalGroup_zero : Nontrivial (FundamentalGroup UnitAddCircle 0) :=
  AddCircle.nontrivial_fundamentalGroup_zero 1 one_ne_zero

/-- The fundamental group of the unit circle $`S^1 = \mathbb{R} / \mathbb{Z}`, based at $`0`, is
infinite. -/
theorem infinite_fundamentalGroup_zero : Infinite (FundamentalGroup UnitAddCircle 0) :=
  AddCircle.infinite_fundamentalGroup_zero 1 one_ne_zero

/-- The unit circle $`S^1 = \mathbb{R} / \mathbb{Z}` is not simply connected. -/
theorem not_simplyConnectedSpace : ¬ SimplyConnectedSpace UnitAddCircle :=
  AddCircle.not_simplyConnectedSpace 1 one_ne_zero

/-- The unit circle $`S^1 = \mathbb{R} / \mathbb{Z}` is not contractible. -/
theorem not_contractibleSpace : ¬ ContractibleSpace UnitAddCircle :=
  AddCircle.not_contractibleSpace 1 one_ne_zero

/-- The unit circle $`S^1 = \mathbb{R} / \mathbb{Z}` is not homotopy equivalent (in particular, not
homeomorphic) to the real line. -/
theorem isEmpty_homotopyEquiv_real : IsEmpty (UnitAddCircle ≃ₕ ℝ) :=
  AddCircle.isEmpty_homotopyEquiv_real 1 one_ne_zero

end UnitAddCircle

namespace Circle

/-- The fundamental group of the complex unit circle {name}`Circle`, based at {lean}`x`, is
nontrivial. See {name}`fundamentalGroupMulEquiv` for the full identification with
{lean}`Multiplicative ℤ`. -/
theorem nontrivial_fundamentalGroup (x : Circle) : Nontrivial (FundamentalGroup Circle x) :=
  (fundamentalGroupMulEquiv x).toEquiv.nontrivial

/-- The fundamental group of the complex unit circle {name}`Circle`, based at {lean}`x`, is
infinite. See {name}`fundamentalGroupMulEquiv` for the full identification with
{lean}`Multiplicative ℤ`. -/
theorem infinite_fundamentalGroup (x : Circle) : Infinite (FundamentalGroup Circle x) :=
  Infinite.of_injective _ (fundamentalGroupMulEquiv x).symm.injective

/-- The complex unit circle {name}`Circle` is *not simply connected*: its fundamental group is
nontrivial, whereas a simply connected space has a subsingleton fundamental group. -/
theorem not_simplyConnectedSpace : ¬ SimplyConnectedSpace Circle :=
  haveI := nontrivial_fundamentalGroup 1
  TauCeti.not_simplyConnectedSpace_of_nontrivial_fundamentalGroup (1 : Circle)

/-- The complex unit circle {name}`Circle` is *not contractible*: a contractible space is simply
connected, and the circle is not. -/
theorem not_contractibleSpace : ¬ ContractibleSpace Circle :=
  TauCeti.not_contractibleSpace_of_not_simplyConnectedSpace not_simplyConnectedSpace

/-- The complex unit circle {name}`Circle` is not homotopy equivalent (in particular, not
homeomorphic) to any simply connected space: simple connectivity transfers along homotopy
equivalences, and the circle is not simply connected. -/
theorem isEmpty_homotopyEquiv_of_simplyConnectedSpace (Y : Type*) [TopologicalSpace Y]
    [SimplyConnectedSpace Y] : IsEmpty (Circle ≃ₕ Y) :=
  TauCeti.isEmpty_homotopyEquiv_of_not_simplyConnectedSpace not_simplyConnectedSpace Y

/-- The complex unit circle {name}`Circle` is not homotopy equivalent (in particular, not
homeomorphic) to the real line: the circle is not simply connected but $`\mathbb{R}` is
contractible. -/
theorem isEmpty_homotopyEquiv_real : IsEmpty (Circle ≃ₕ ℝ) :=
  TauCeti.isEmpty_homotopyEquiv_real_of_not_simplyConnectedSpace not_simplyConnectedSpace

end Circle
