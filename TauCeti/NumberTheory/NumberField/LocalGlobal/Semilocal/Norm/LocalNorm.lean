/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements that are norms at a place

For an extension $`L/K` of number fields, an element $`x \in K^x` is a _local norm_ at a place of
$`K` when its image in the completion $`K_v` is a norm from the local étale algebra
$`K_v \otimes_{K} L`. Using the scalar extension, rather than one completion $`L_w` above $`v`,
keeps every place of $`L` above $`v`: by {name}`TauCeti.mem_range_normUnits_adicCompletion_iff` the
local norms are the products of norms from all the completions $`L_w` with $`w \mid v`. This file
defines

* {forward}`TauCeti.GlobalNumberFields.finiteLocalNormMap` and
  {forward}`TauCeti.GlobalNumberFields.infiniteLocalNormMap`, the norm maps of these local étale
  algebras on units;
* {forward}`TauCeti.GlobalNumberFields.IsFiniteLocalNorm`, the local norm condition at a finite
  place;
* {forward}`TauCeti.GlobalNumberFields.IsInfiniteLocalNorm`, the local norm condition at an infinite
  place, on Mathlib's completion
  {name (scope := "Mathlib.NumberTheory.NumberField.Completion.InfinitePlace")}`NumberField.InfinitePlace.Completion`
  of $`w`;
* {forward}`TauCeti.GlobalNumberFields.IsLocalNormEverywhere`, the conjunction of both conditions at
  every finite and every infinite place.

Complex places are not dropped from
{forward (full := TauCeti.GlobalNumberFields.IsLocalNormEverywhere)}`IsLocalNormEverywhere`; instead
their condition is proved to be automatic
({forward (full := TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_isComplex)}`isInfiniteLocalNorm_of_isComplex`),
since every complex number is an $`[L : K]`-th power.

## Main results

* {forward}`TauCeti.GlobalNumberFields.isFiniteLocalNorm_iff` and
  {forward}`TauCeti.GlobalNumberFields.isInfiniteLocalNorm_iff`: the local norm conditions as
  products of norms from the completions of $`L` above the place.
* {forward}`TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_pos`: an element positive at an
  infinite place $`w` (a condition only when $`w` is real) is a local norm at $`w`, and
  {forward}`TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_isTotallyPositive`: a totally positive
  element is a local norm at every infinite place.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter VII, §2.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §2.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open scoped TensorProduct AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The *norm map of the local étale algebra* $`K_w \otimes_{K} L` at the infinite place {lean}`w`,
on units, landing in Mathlib's completion $`K_w`. Using the scalar extension, rather than one
completion of {lean}`L` above {lean}`w`, retains every place of {lean}`L` above {lean}`w`. -/
abbrev infiniteLocalNormMap [_hKL : FiniteDimensional K L] (w : InfinitePlace K) :
    (w.Completion ⊗[K] L)ˣ →* w.Completionˣ :=
  Algebra.normUnits w.Completion

/-- $`x \in K^x` is a *local norm at the infinite place {lean}`w`* for a finite extension $`L/K`:
its image in Mathlib's completion $`K_w` is the norm of a unit of the local étale algebra
$`K_w \otimes_{K} L`. -/
def IsInfiniteLocalNorm [FiniteDimensional K L] (w : InfinitePlace K) (x : Kˣ) : Prop :=
  Units.map (algebraMap K w.Completion).toMonoidHom x ∈ (infiniteLocalNormMap K L w).range

variable [NumberField K]

/-- The *norm map of the local étale algebra* $`K_v \otimes_{K} L` at the finite place {lean}`v`, on
units. Using the scalar extension, rather than one completion of {lean}`L` above {lean}`v`, retains
every place of {lean}`L` above {lean}`v`. -/
abbrev finiteLocalNormMap [_hKL : FiniteDimensional K L] (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K ⊗[K] L)ˣ →* (v.adicCompletion K)ˣ :=
  Algebra.normUnits (v.adicCompletion K)

/-- $`x \in K^x` is a *local norm at the finite place {lean}`v`* for a finite extension $`L/K`: its
image in $`K_v` is the norm of a unit of the local étale algebra $`K_v \otimes_{K} L`, which
accounts for every place of {lean}`L` above {lean}`v`. -/
def IsFiniteLocalNorm [FiniteDimensional K L] (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    Prop :=
  Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈ (finiteLocalNormMap K L v).range

/-- $`x \in K^x` is a *local norm everywhere* for a finite extension $`L/K`: it is a local norm at
every finite place and at every infinite place of {lean}`K`, complex places included. -/
def IsLocalNormEverywhere [FiniteDimensional K L] (x : Kˣ) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), IsFiniteLocalNorm K L v x) ∧
    ∀ w : InfinitePlace K, IsInfiniteLocalNorm K L w x

section Def

variable {K L} [FiniteDimensional K L]

omit [NumberField K] in
/-- The defining characterization of {name}`IsInfiniteLocalNorm`: membership in the range of
{name}`infiniteLocalNormMap`. -/
theorem isInfiniteLocalNorm_def (w : InfinitePlace K) (x : Kˣ) :
    IsInfiniteLocalNorm K L w x ↔
      Units.map (algebraMap K w.Completion).toMonoidHom x ∈ (infiniteLocalNormMap K L w).range :=
  Iff.rfl

/-- The defining characterization of {name}`IsFiniteLocalNorm`: membership in the range of
{name}`finiteLocalNormMap`. -/
theorem isFiniteLocalNorm_def (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    IsFiniteLocalNorm K L v x ↔
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (finiteLocalNormMap K L v).range :=
  Iff.rfl

/-- The defining characterization of {name}`IsLocalNormEverywhere`: a local norm at every finite and
every infinite place. -/
theorem isLocalNormEverywhere_def (x : Kˣ) :
    IsLocalNormEverywhere K L x ↔
      (∀ v : HeightOneSpectrum (𝓞 K), IsFiniteLocalNorm K L v x) ∧
        ∀ w : InfinitePlace K, IsInfiniteLocalNorm K L w x :=
  Iff.rfl

end Def

section Group

/-! ### Closure under the group operations of $`K^x` -/

variable {K L} [FiniteDimensional K L]

omit [NumberField K] in
/-- $`1` is a local norm at every infinite place. -/
@[simp]
theorem isInfiniteLocalNorm_one (w : InfinitePlace K) : IsInfiniteLocalNorm K L w 1 := by
  simp [isInfiniteLocalNorm_def]

omit [NumberField K] in
/-- Local norms at an infinite place are closed under multiplication. -/
theorem IsInfiniteLocalNorm.mul {w : InfinitePlace K} {x y : Kˣ}
    (hx : IsInfiniteLocalNorm K L w x) (hy : IsInfiniteLocalNorm K L w y) :
    IsInfiniteLocalNorm K L w (x * y) := by
  rw [isInfiniteLocalNorm_def] at *
  simpa only [map_mul] using mul_mem hx hy

omit [NumberField K] in
/-- $`x^{-1}` is a local norm at an infinite place exactly when {lean}`x` is. -/
@[simp]
theorem isInfiniteLocalNorm_inv {w : InfinitePlace K} {x : Kˣ} :
    IsInfiniteLocalNorm K L w x⁻¹ ↔ IsInfiniteLocalNorm K L w x := by
  simp only [isInfiniteLocalNorm_def, map_inv, inv_mem_iff]

/-- $`1` is a local norm at every finite place. -/
@[simp]
theorem isFiniteLocalNorm_one (v : HeightOneSpectrum (𝓞 K)) : IsFiniteLocalNorm K L v 1 := by
  simp [isFiniteLocalNorm_def]

/-- Local norms at a finite place are closed under multiplication. -/
theorem IsFiniteLocalNorm.mul {v : HeightOneSpectrum (𝓞 K)} {x y : Kˣ}
    (hx : IsFiniteLocalNorm K L v x) (hy : IsFiniteLocalNorm K L v y) :
    IsFiniteLocalNorm K L v (x * y) := by
  rw [isFiniteLocalNorm_def] at *
  simpa only [map_mul] using mul_mem hx hy

/-- $`x^{-1}` is a local norm at a finite place exactly when {lean}`x` is. -/
@[simp]
theorem isFiniteLocalNorm_inv {v : HeightOneSpectrum (𝓞 K)} {x : Kˣ} :
    IsFiniteLocalNorm K L v x⁻¹ ↔ IsFiniteLocalNorm K L v x := by
  simp only [isFiniteLocalNorm_def, map_inv, inv_mem_iff]

/-- $`1` is a local norm everywhere. -/
@[simp]
theorem isLocalNormEverywhere_one : IsLocalNormEverywhere K L 1 := by
  simp [isLocalNormEverywhere_def]

/-- Local norms everywhere are closed under multiplication. -/
theorem IsLocalNormEverywhere.mul {x y : Kˣ} (hx : IsLocalNormEverywhere K L x)
    (hy : IsLocalNormEverywhere K L y) : IsLocalNormEverywhere K L (x * y) :=
  ⟨fun v ↦ (hx.1 v).mul (hy.1 v), fun w ↦ (hx.2 w).mul (hy.2 w)⟩

/-- $`x^{-1}` is a local norm everywhere exactly when {lean}`x` is. -/
@[simp]
theorem isLocalNormEverywhere_inv {x : Kˣ} :
    IsLocalNormEverywhere K L x⁻¹ ↔ IsLocalNormEverywhere K L x := by
  simp only [isLocalNormEverywhere_def, isFiniteLocalNorm_inv, isInfiniteLocalNorm_inv]

end Group

section Complex

variable {K L} [FiniteDimensional K L]

omit [NumberField K] in
/-- *The local norm condition at a complex place is automatic.* It is kept in
{name}`IsLocalNormEverywhere` rather than silently omitted, and this theorem discharges it. -/
theorem isInfiniteLocalNorm_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) (x : Kˣ) :
    IsInfiniteLocalNorm K L w x :=
  mem_range_normUnits_completion_of_isComplex L hw _

end Complex

section Positive

variable {K L} [FiniteDimensional K L]

omit [NumberField K] in
/-- *Positive elements are local norms at an infinite place.* For a finite extension $`L/K`, an
element $`x \in K^x` that is positive at the infinite place {lean}`w` when {lean}`w` is real is a
norm from $`K_w \otimes_{K} L`: it is an $`[L : K]`-th power in $`K_w`. At a complex place the
hypothesis is empty; compare {name}`isInfiniteLocalNorm_of_isComplex`. -/
theorem isInfiniteLocalNorm_of_pos {w : InfinitePlace K} {x : Kˣ}
    (hx : ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (x : K)) : IsInfiniteLocalNorm K L w x :=
  mem_range_normUnits_completion_of_pos L _ fun hw ↦ by simpa using hx hw

omit [NumberField K] in
/-- *Totally positive elements are local norms at every infinite place.* For a finite extension
$`L/K`, an element $`x \in K^x` that is positive at every real place is a norm from
$`K_w \otimes_{K} L` at every infinite place {lean}`w`. -/
theorem isInfiniteLocalNorm_of_isTotallyPositive {x : Kˣ} (hx : IsTotallyPositive (x : K))
    (w : InfinitePlace K) : IsInfiniteLocalNorm K L w x :=
  isInfiniteLocalNorm_of_pos (isTotallyPositive_iff.1 hx w)

end Positive

variable {K L} [NumberField L]

/-- {lean}`x` is a local norm at the finite place {lean}`v` exactly when its image in $`K_v` is a
product of norms from the completions of {lean}`L` at the places above {lean}`v`. -/
theorem isFiniteLocalNorm_iff (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    IsFiniteLocalNorm K L v x ↔
      ∃ u : (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
          (w.val.adicCompletion L)ˣ,
        (∏ᶠ w, Algebra.normUnits (v.adicCompletion K) (u w)) =
          Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x :=
  mem_range_normUnits_adicCompletion_iff K L v _

/-- {lean}`x` is a local norm at the infinite place {lean}`w` exactly when its image in $`K_w` is a
product of norms from the completions of {lean}`L` at the places above {lean}`w`. -/
theorem isInfiniteLocalNorm_iff (w : InfinitePlace K) (x : Kˣ) :
    IsInfiniteLocalNorm K L w x ↔
      ∃ u : (w' : {w' : InfinitePlace L // w'.LiesOver w}) → w'.val.Completionˣ,
        (∏ᶠ w', Algebra.normUnits w.Completion (u w')) =
          Units.map (algebraMap K w.Completion).toMonoidHom x :=
  mem_range_normUnits_completion_iff K L w _

end TauCeti.GlobalNumberFields
