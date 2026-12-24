/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic
public import TauCeti.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.StrictPositivityPath
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Continuity
import TauCeti.Topology.Algebra.Group.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Polar paths and path-connectedness of groups of units via the continuous functional calculus

In a complete normed $`\mathbb{R}`-algebra $`A` with a real continuous functional calculus and
compatible star order, {name}`IsStrictlyPositive.linePathToOne` provides an explicit straight-line
path from $`1` to {name}`IsUnit.unit` of {name}`IsStrictlyPositive.isUnit` for $`p` in $`A^x` for
any strictly positive $`p`. Combining the right polar decomposition
$`a = \operatorname{polarUnitary}(a) \sqrt{a^\star a}`
({name}`Units.polarUnitary_mul_sqrt_star_mul`) with any path $`\gamma` from $`1` to
{name}`Units.polarUnitary` of $`a` in $`\operatorname{unitary}(A)` yields the explicit polar-linear
path

$`t \mapsto \gamma(t) \left((1 - t) \cdot 1 + t \cdot \sqrt{a^\star a}\right)`

from $`1` to $`a` inside $`A^x` ({forward}`Units.polarPathToOne`). Consequently, whenever
$`\operatorname{unitary}(A)` is path-connected, $`A^x` and
$`\{a \in A \mid \operatorname{IsUnit}(a)\}` are path-connected as well
({forward}`Units.pathConnectedSpace_of_unitary`,
{forward}`Units.isPathConnected_isUnit_of_unitary`), without needing an isometric functional
calculus or operator logarithms.

When the real continuous functional calculus is isometric (for example in any unital C⋆-algebra),
$`\operatorname{polarUnitary} : A^x \to \operatorname{unitary}(A)` is a continuous retraction
({name}`Units.continuous_polarUnitary`), so $`A^x` is path-connected if and only if
$`\operatorname{unitary}(A)` is ({forward}`Units.pathConnectedSpace_iff_unitary`).

## Main declarations

* {forward}`Units.polarPathToOne`: the polar-linear path from $`1` to $`a : A^x` induced by a path
  from $`1` to {name}`Units.polarUnitary` of $`a` in $`\operatorname{unitary}(A)`.
* {forward}`Units.pathConnectedSpace_of_unitary`,
  {forward}`Units.isPathConnected_isUnit_of_unitary`: path-connectedness of
  $`\operatorname{unitary}(A)` implies path-connectedness of $`A^x` and
  $`\{a \in A \mid \operatorname{IsUnit}(a)\}`.
* {forward}`Units.joined_one_iff_joined_polarUnitary`,
  {forward}`Units.pathConnectedSpace_iff_unitary`: equivalence under an isometric real continuous
  functional calculus.

## References

* R. G. Douglas, _Banach Algebra Techniques in Operator Theory_, 2nd ed., Springer (1998),
  Proposition 4.29 and Corollary 4.30.
* K. R. Davidson, _C⋆-Algebras by Example_, Fields Institute Monographs 6, American Mathematical
  Society (1996), §I.5.
-/

public section

noncomputable section

open Set
open scoped unitInterval

section PolarPath

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [PartialOrder A] [StarOrderedRing A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A]

section ContinuousStar

variable [ContinuousStar A]

namespace Units

/-- Given a unit $`a : A^x` and a path {lean}`γ : Path 1 a.polarUnitary` in {lean}`unitary A`, the
polar-linear path
{lean}`fun t : I => (γ t : A) * ((1 - (t : ℝ)) • (1 : A) + (t : ℝ) • CFC.sqrt (star (a : A) * a))`
joins $`1` to {lean}`a` inside $`A^x`. -/
def polarPathToOne (a : Aˣ) (γ : Path 1 a.polarUnitary) : Path 1 a :=
  ((γ.map Unitary.continuous_toUnits).mul a.isStrictlyPositive_sqrt_star_mul.linePathToOne).cast
    (by simp) <| Units.ext <| by simp [polarUnitary_mul_sqrt_star_mul]

/-- Evaluating {lean}`a.polarPathToOne γ` at {lean}`t` gives
{lean}`(γ t : A) * ((1 - (t : ℝ)) • (1 : A) + (t : ℝ) • CFC.sqrt (star (a : A) * a))`. -/
@[simp]
theorem val_polarPathToOne_apply (a : Aˣ) (γ : Path 1 a.polarUnitary) (t : I) :
    (a.polarPathToOne γ t : A) =
      (γ t : A) * ((1 - (t : ℝ)) • (1 : A) + (t : ℝ) • CFC.sqrt (star (a : A) * a)) := by
  simp [polarPathToOne]

/-- A unit $`a : A^x` is joined to $`1` in $`A^x` whenever its polar unitary {lean}`a.polarUnitary`
is joined to $`1` in {lean}`unitary A`. -/
theorem joined_one_of_joined_polarUnitary {a : Aˣ} (h : Joined 1 a.polarUnitary) :
    Joined 1 a :=
  let ⟨γ⟩ := h
  ⟨a.polarPathToOne γ⟩

/-- Whenever {lean}`unitary A` is path-connected, the group of units $`A^x` is path-connected. -/
theorem pathConnectedSpace_of_unitary [PathConnectedSpace (unitary A)] :
    PathConnectedSpace Aˣ where
  nonempty := ⟨1⟩
  joined a b :=
    (joined_one_of_joined_polarUnitary (PathConnectedSpace.joined 1 a.polarUnitary)).symm.trans
      (joined_one_of_joined_polarUnitary (PathConnectedSpace.joined 1 b.polarUnitary))

/-- Whenever {lean}`unitary A` is path-connected, the set {lean}`{a : A | IsUnit a}` of invertible
elements in {lean}`A` is path-connected. -/
theorem isPathConnected_isUnit_of_unitary [PathConnectedSpace (unitary A)] :
    IsPathConnected {a : A | IsUnit a} :=
  have := pathConnectedSpace_of_unitary (A := A)
  (Units.isOpenEmbedding_val (R := A)).isEmbedding.isPathConnected_isUnit_iff.2 this

end Units

end ContinuousStar

end PolarPath

section Isometric

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [PartialOrder A] [StarOrderedRing A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A] [ContinuousStar A]

namespace Units

/-- Under an isometric real continuous functional calculus, a unit $`a : A^x` lies in the path
component of $`1` in $`A^x` if and only if {lean}`a.polarUnitary` lies in the path component of $`1`
in {lean}`unitary A`. -/
theorem joined_one_iff_joined_polarUnitary {a : Aˣ} :
    Joined 1 a ↔ Joined 1 a.polarUnitary := by
  refine ⟨fun ⟨γ⟩ ↦ ?_, joined_one_of_joined_polarUnitary⟩
  exact ⟨(γ.map continuous_polarUnitary).cast polarUnitary_one.symm rfl⟩

/-- Under an isometric real continuous functional calculus, the group of units $`A^x` is
path-connected if and only if the unitary group {lean}`unitary A` is path-connected. -/
theorem pathConnectedSpace_iff_unitary :
    PathConnectedSpace Aˣ ↔ PathConnectedSpace (unitary A) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ pathConnectedSpace_of_unitary⟩
  have hsurj : Function.Surjective (polarUnitary : Aˣ → unitary A) :=
    fun u ↦ ⟨Unitary.toUnits u, polarUnitary_toUnits u⟩
  exact hsurj.pathConnectedSpace continuous_polarUnitary

end Units

end Isometric
