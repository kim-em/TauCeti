/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.SymbolicDynamics.Basic
public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.ProductMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# The shift of the full shift: measurability and Bernoulli measure preservation

Mathlib's shift
{lean}`∀ {G A : Type} [Monoid G] (g : G) (x : G → A), SymbolicDynamics.FullShift.mulShift g x = fun h ↦ x (g * h)`
on configurations $`G \to A` is measurable for the product σ-algebra, it pulls the events depending
on the coordinates in $`\Delta` back to the events depending on the coordinates in
$`(g \cdot \cdot) '' \Delta`, and on a group it is a measurable automorphism with inverse
$`\operatorname{mulShift}(g^{-1})` ({forward}`SymbolicDynamics.FullShift.mulShiftEquiv`). The
additive versions are {forward}`SymbolicDynamics.FullShift.measurable_shift` and
{forward}`SymbolicDynamics.FullShift.shiftEquiv`. On a left-cancellative monoid the shift reindexes
coordinates injectively, so it preserves every Bernoulli measure $`p^{\otimes G}`
({forward}`SymbolicDynamics.FullShift.measurePreserving_mulShift`). For $`G = \mathbb{Z}`, the shift
{forward_lean (ns := SymbolicDynamics.FullShift.shiftEquiv)}`shift 1`,
$`x \mapsto (n \mapsto x (n + 1))`, is invertible with inverse the right shift
$`x \mapsto (n \mapsto x (n - 1))`
({forward}`SymbolicDynamics.FullShift.shiftEquiv_one_symm_apply`). For any measure on $`G \to A`,
the shift by $`g^{-1}` is ergodic whenever the shift by $`g` is ({forward}`Ergodic.mulShift_inv`,
additively {forward}`Ergodic.shift_neg`). Reading a two-sided configuration from a fixed coordinate
on ({name}`TauCeti.restrictNat`) is measurable and intertwines the two-sided shift with the
one-sided shift {name}`TauCeti.Probability.shift`, so it carries shift-invariant laws on
$`\mathbb{Z} \to A` to shift-invariant laws on $`\mathbb{N} \to A`.

## Main results

* {forward}`SymbolicDynamics.FullShift.measurable_mulShift`: the shift is measurable.
* {forward}`SymbolicDynamics.FullShift.comap_mulShift_cylinderEvents`: the pullback of
  $`\operatorname{cylinderEvents}(\Delta)` along the shift by $`g` is
  $`\operatorname{cylinderEvents}((g \cdot \cdot) '' \Delta)` (additively
  {forward}`SymbolicDynamics.FullShift.comap_shift_cylinderEvents`).
* {forward}`SymbolicDynamics.FullShift.mulShiftEquiv`: the shift of a group as a measurable
  automorphism.
* {forward}`SymbolicDynamics.FullShift.comap_mulShiftEquiv_iterate_cylinderEvents`,
  {forward}`SymbolicDynamics.FullShift.comap_mulShiftEquiv_symm_iterate_cylinderEvents`: the
  pullbacks of $`\operatorname{cylinderEvents}(\Delta)` along the iterates of
  {forward}`SymbolicDynamics.FullShift.mulShiftEquiv` $`g` and of its inverse (additively
  {forward}`SymbolicDynamics.FullShift.comap_shiftEquiv_iterate_cylinderEvents` and
  {forward}`SymbolicDynamics.FullShift.comap_shiftEquiv_symm_iterate_cylinderEvents`).
* {forward}`SymbolicDynamics.FullShift.measurePreserving_mulShift`: the shift preserves the
  Bernoulli measure $`p^{\otimes G}` (additively
  {forward}`SymbolicDynamics.FullShift.measurePreserving_shift`).
* {forward}`SymbolicDynamics.FullShift.measurePreserving_mulShiftEquiv`: on a group, the shift
  automorphism preserves $`p^{\otimes G}`, so it is an invertible measure-preserving system
  (additively {forward}`SymbolicDynamics.FullShift.measurePreserving_shiftEquiv`).
* {forward}`SymbolicDynamics.FullShift.shiftEquiv_one_symm_apply`: the inverse of the two-sided
  shift.
* {forward}`SymbolicDynamics.FullShift.eval_zero_shiftEquiv_zpow`: evaluation of integer powers at
  zero.
* {forward}`SymbolicDynamics.FullShift.iSup_comap_shiftEquiv_zpow_apply_zero`: the zeroth
  coordinates along the integer powers of the two-sided shift generate the product σ-algebra.
* {forward}`MeasureTheory.MeasurePreserving.mulShift_zpow`: a measure preserved by the shift by $`g`
  is preserved by the shift by every integer power of $`g` (additively
  {forward}`MeasureTheory.MeasurePreserving.shift_zsmul`).
* {forward}`Ergodic.mulShift_inv`: the inverse of an ergodic shift is ergodic
  (additively {forward}`Ergodic.shift_neg`).
* {forward}`TauCeti.measurePreserving_shift_map_restrictNat`: the restriction to $`\mathbb{N}` of a
  law invariant under the two-sided shift is invariant under the one-sided shift.
-/

public section

open MeasureTheory

namespace SymbolicDynamics.FullShift

variable {A G : Type*} [MeasurableSpace A]

/-- The shift is measurable. -/
@[to_additive (attr := fun_prop) /-- The shift is measurable. -/]
theorem measurable_mulShift [Monoid G] (g : G) : Measurable (mulShift (A := A) g) :=
  measurable_pi_iff.2 fun h ↦ measurable_pi_apply (g * h)

/-- The shift by {lean}`g` pulls the events depending on the coordinates in {lean}`Δ` back to the
events depending on the coordinates in $`(g \cdot \cdot) '' \Delta`. -/
@[to_additive (attr := simp) /-- The shift by {lean}`g` pulls the events depending on the
coordinates in {lean}`Δ` back to the events depending on the coordinates in
$`(g + \cdot) '' \Delta`. -/]
theorem comap_mulShift_cylinderEvents [Monoid G] (g : G) (Δ : Set G) :
    (cylinderEvents (X := fun _ : G ↦ A) Δ).comap (mulShift g) = cylinderEvents ((g * ·) '' Δ) := by
  have h : mulShift (A := A) g = fun x ↦ x ∘ (g * ·) := by
    funext x h
    rw [mulShift_apply, Function.comp_apply]
  rw [h, TauCeti.MeasureTheory.comap_comp_cylinderEvents]

/-- The shift of a group by {lean}`g` as a measurable automorphism of $`G \to A`, with inverse the
shift by $`g^{-1}`. -/
@[to_additive /-- The shift of an additive group by {lean}`g` as a measurable automorphism of
$`G \to A`, with inverse the shift by $`-g`. -/]
def mulShiftEquiv [Group G] (g : G) : (G → A) ≃ᵐ (G → A) where
  toFun := mulShift g
  invFun := mulShift g⁻¹
  left_inv x := by
    ext h
    simp
  right_inv x := by
    ext h
    simp
  measurable_toFun := measurable_mulShift g
  measurable_invFun := measurable_mulShift g⁻¹

/-- The automorphism {forward}`SymbolicDynamics.FullShift.mulShiftEquiv` $`g` is the shift by
{lean}`g`. -/
@[to_additive (attr := simp) /-- The automorphism $`\operatorname{shiftEquiv}(g)` is the shift by
{lean}`g`. -/]
theorem coe_mulShiftEquiv [Group G] (g : G) : ⇑(mulShiftEquiv (A := A) g) = mulShift g :=
  (rfl)

/-- The inverse of {forward}`SymbolicDynamics.FullShift.mulShiftEquiv` $`g` is the shift by
$`g^{-1}`. -/
@[to_additive (attr := simp) /-- The inverse of $`\operatorname{shiftEquiv}(g)` is the shift by
$`-g`. -/]
theorem coe_mulShiftEquiv_symm [Group G] (g : G) :
    ⇑(mulShiftEquiv (A := A) g).symm = mulShift g⁻¹ :=
  (rfl)

/-- The automorphism {forward}`SymbolicDynamics.FullShift.mulShiftEquiv` $`g` pulls the events
depending on the coordinates in {lean}`Δ` back to the events depending on the coordinates in
$`(g \cdot \cdot) '' \Delta`. -/
@[to_additive /-- The automorphism $`\operatorname{shiftEquiv}(g)` pulls the events depending on the
coordinates in {lean}`Δ` back to the events depending on the coordinates in
$`(g + \cdot) '' \Delta`. -/]
theorem comap_mulShiftEquiv_cylinderEvents [Group G] (g : G) (Δ : Set G) :
    (cylinderEvents (X := fun _ : G ↦ A) Δ).comap (mulShiftEquiv g).toEquiv =
      cylinderEvents ((g * ·) '' Δ) := by
  rw [MeasurableEquiv.coe_toEquiv, coe_mulShiftEquiv, comap_mulShift_cylinderEvents]

/-- The {lean}`n`th iterate of {forward}`SymbolicDynamics.FullShift.mulShiftEquiv` $`g` pulls the
events depending on the coordinates in {lean}`Δ` back to the events depending on the coordinates in
$`(g^n \cdot \cdot) '' \Delta`. -/
@[to_additive /-- The {lean}`n`th iterate of $`\operatorname{shiftEquiv}(g)` pulls the events
depending on the coordinates in {lean}`Δ` back to the events depending on the coordinates in
$`(n \cdot g + \cdot) '' \Delta`. -/]
theorem comap_mulShiftEquiv_iterate_cylinderEvents [Group G] (g : G) (n : ℕ) (Δ : Set G) :
    (cylinderEvents (X := fun _ : G ↦ A) Δ).comap (⇑(mulShiftEquiv g).toEquiv)^[n] =
      cylinderEvents ((g ^ n * ·) '' Δ) := by
  rw [MeasurableEquiv.coe_toEquiv, coe_mulShiftEquiv, mulShift_iterate,
    comap_mulShift_cylinderEvents]

/-- The {lean}`n`th iterate of the inverse of {forward}`SymbolicDynamics.FullShift.mulShiftEquiv`
$`g` pulls the events depending on the coordinates in {lean}`Δ` back to the events depending on the
coordinates in $`({g^{-1}}^n \cdot \cdot) '' \Delta`. -/
@[to_additive /-- The {lean}`n`th iterate of the inverse of $`\operatorname{shiftEquiv}(g)` pulls
the events depending on the coordinates in {lean}`Δ` back to the events depending on the coordinates
in $`(n \cdot -g + \cdot) '' \Delta`. -/]
theorem comap_mulShiftEquiv_symm_iterate_cylinderEvents [Group G] (g : G) (n : ℕ) (Δ : Set G) :
    (cylinderEvents (X := fun _ : G ↦ A) Δ).comap (⇑(mulShiftEquiv g).toEquiv.symm)^[n] =
      cylinderEvents ((g⁻¹ ^ n * ·) '' Δ) := by
  rw [MeasurableEquiv.coe_toEquiv_symm, coe_mulShiftEquiv_symm, mulShift_iterate,
    comap_mulShift_cylinderEvents]

/-- *Check.* The two-sided shift on $`\mathbb{Z} \to A` is invertible, and its inverse is the right
shift $`x \mapsto (n \mapsto x (n - 1))`. -/
theorem shiftEquiv_one_symm_apply (x : ℤ → A) (n : ℤ) :
    (shiftEquiv (A := A) (1 : ℤ)).symm x n = x (n - 1) := by
  simp [neg_add_eq_sub]

/-- Evaluating an integer power of the two-sided shift at zero gives the corresponding
coordinate. -/
-- Simplify at the application before expanding integer powers with concrete negative exponents.
@[simp↓]
theorem eval_zero_shiftEquiv_zpow (x : ℤ → A) (k : ℤ) :
    ((shiftEquiv (A := A) (1 : ℤ)).toEquiv ^ k) x 0 = x k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp [Equiv.Perm.coe_pow, shift_iterate]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def]
    simp [MeasurableEquiv.coe_toEquiv_symm, shift_iterate]

/-- The zeroth coordinates along the integer powers of the two-sided shift generate the product
σ-algebra on $`\mathbb{Z} \to A`: the zeroth coordinate after the $`k`th power is the $`k`th
coordinate. -/
theorem iSup_comap_shiftEquiv_zpow_apply_zero :
    ⨆ k : ℤ, MeasurableSpace.comap
      (fun x : ℤ → A ↦ ((shiftEquiv (A := A) (1 : ℤ)).toEquiv ^ k) x 0) ‹MeasurableSpace A› =
      MeasurableSpace.pi := by
  simp only [eval_zero_shiftEquiv_zpow, MeasurableSpace.pi]

/-- *The shift preserves the Bernoulli measure.* On a left-cancellative monoid {lean}`G`, the shift
by {lean}`g` reindexes along the injective map $`h \mapsto g \cdot h`, so it preserves the product
$`p^{\otimes G}`. -/
@[to_additive /-- *The shift preserves the Bernoulli measure.* On a left-cancellative additive
monoid {lean}`G`, the shift by {lean}`g` reindexes along the injective map $`h \mapsto g + h`, so it
preserves the product $`p^{\otimes G}`. -/]
theorem measurePreserving_mulShift [Monoid G] [IsLeftCancelMul G] (p : Measure A)
    [IsProbabilityMeasure p] (g : G) :
    MeasurePreserving (mulShift g) (Measure.infinitePi fun _ : G ↦ p)
      (Measure.infinitePi fun _ : G ↦ p) :=
  TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ ↦ p) (mul_right_injective g)

/-- *The shift automorphism preserves the Bernoulli measure.* On a group {lean}`G`, the measurable
automorphism {forward}`SymbolicDynamics.FullShift.mulShiftEquiv` $`g` preserves the product
$`p^{\otimes G}`. -/
@[to_additive /-- *The shift automorphism preserves the Bernoulli measure.* On an additive group
{lean}`G`, the measurable automorphism $`\operatorname{shiftEquiv}(g)` preserves the product
$`p^{\otimes G}`. -/]
theorem measurePreserving_mulShiftEquiv [Group G] (p : Measure A) [IsProbabilityMeasure p]
    (g : G) :
    MeasurePreserving (mulShiftEquiv (A := A) g) (Measure.infinitePi fun _ : G ↦ p)
      (Measure.infinitePi fun _ : G ↦ p) := by
  rw [coe_mulShiftEquiv]
  exact measurePreserving_mulShift p g

end SymbolicDynamics.FullShift

namespace MeasureTheory.MeasurePreserving

open SymbolicDynamics.FullShift

variable {A G : Type*} [MeasurableSpace A] [Group G] {μ : Measure (G → A)} {g : G}

/-- A measure preserved by the shift by {lean}`g` is preserved by the shift by every integer power
of {lean}`g`. -/
@[to_additive /-- A measure preserved by the shift by {lean}`g` is preserved by the shift by every
integer multiple of {lean}`g`. -/]
theorem mulShift_zpow (h : MeasurePreserving (mulShift g) μ μ) (k : ℤ) :
    MeasurePreserving (mulShift (g ^ k)) μ μ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using h.iterate n
  · have h' : MeasurePreserving (mulShiftEquiv (A := A) g) μ μ := by
      rwa [coe_mulShiftEquiv]
    simpa using h'.symm.iterate n

end MeasureTheory.MeasurePreserving

namespace Ergodic

open SymbolicDynamics.FullShift

variable {A G : Type*} [MeasurableSpace A] [Group G] {μ : Measure (G → A)} {g : G}

/-- If the shift by {lean}`g` is ergodic, so is the shift by $`g^{-1}`. -/
@[to_additive /-- If the shift by {lean}`g` is ergodic, so is the shift by $`-g`. -/]
theorem mulShift_inv (h : Ergodic (mulShift g) μ) : Ergodic (mulShift g⁻¹) μ := by
  have h' : Ergodic (mulShiftEquiv (A := A) g) μ := by
    rwa [coe_mulShiftEquiv]
  simpa using h'.symm

end Ergodic

namespace TauCeti

open SymbolicDynamics.FullShift

variable {A : Type*} [MeasurableSpace A]

/-- Reading a two-sided path from a fixed coordinate {lean}`c` on is measurable. -/
@[fun_prop]
theorem measurable_restrictNat (c : ℤ) : Measurable (restrictNat (α := A) c) :=
  measurable_pi_iff.2 fun n ↦ by simpa only [restrictNat_apply] using measurable_pi_apply _

/-- Reading a two-sided path from a fixed coordinate {lean}`c` on intertwines the two-sided and the
one-sided shift, so the restriction of a shift-invariant law is invariant under the one-sided
shift. -/
theorem measurePreserving_shift_map_restrictNat {ν : Measure (ℤ → A)}
    (hν : MeasurePreserving (shift (1 : ℤ)) ν ν) (c : ℤ) :
    MeasurePreserving (Probability.shift A) (ν.map (restrictNat c)) (ν.map (restrictNat c)) := by
  refine .of_semiconj ((measurable_restrictNat c).measurePreserving ν) hν (fun y ↦ ?_)
    Probability.measurable_shift
  rw [semiconj_restrictNat c y]
  funext n
  simp only [shift_apply, Probability.shift_apply, add_comm]

end TauCeti
