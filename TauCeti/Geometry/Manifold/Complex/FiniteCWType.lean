/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Morse.CWModel.Puncture
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compact and finitely punctured complex manifolds have finite CW type

A compact complex manifold $`M` of complex dimension $`n` is, with the same charts, a compact smooth
boundaryless real manifold of real dimension $`2n`. By the Morse-theoretic CW model of compact
manifolds ({name}`TauCeti.FiniteCWType.of_isManifold`) it therefore has finite CW type, so its
finite-CW Euler characteristic {name}`TauCeti.eulerChar` $`M` is defined. Deleting any finite subset
$`S \subseteq M` likewise leaves an open complex manifold $`M \setminus S` of finite CW type
({name}`Set.Finite.finiteCWType_compl_of_isManifold`) with $`\chi(M \setminus S) = \chi(M) - \#S`.
Both results apply in particular to compact Riemann surfaces and their finite punctures.

Since a complex vector space of dimension $`n` is a real normed space of dimension $`2n`,
{name}`TauCeti.eulerChar_eq_sum_range_finrank_singularHomology` gives
$`\operatorname{eulerChar}(M) = \sum_{i=0}^{2n} (-1)^i \dim H_i(M; k)` over any division ring $`k`,
and {name}`TauCeti.eulerChar_eq_one_sub_finrank_add_finrank` gives
$`\operatorname{eulerChar}(M) = 1 - b_1 + b_2` for a compact connected Riemann surface (see the
check on the Riemann sphere below).

These statements do not assert $`b_2 = 1` or that $`b_1` is even. The first needs the fundamental
class of the complex orientation; the second holds on every closed oriented surface, by Poincaré
duality
({name (scope := "TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients")}`TauCeti.HomologicalOrientation.even_finrank_singularHomology_of_odd`).

With the underlying real manifold structure {name}`IsManifold.restrictScalars`,
$`\operatorname{eulerChar}(M)` is the signed count of the critical points of any Morse function on
$`M`, by {name}`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar` (see the
example at the end of this file).

## Main results

* {forward}`TauCeti.ComplexManifold.finiteCWType`: a compact Hausdorff manifold modelled on a
  boundaryless complex model, of class $`C^n` for some $`n \ne 0`, has finite CW type.
* {forward}`TauCeti.ComplexManifold.instFiniteCWType`: the corresponding low-priority instance for
  compact Riemann surfaces, charted on $`\mathbb{C}`.
* {forward}`TauCeti.ComplexManifold.finiteCWType_compl`: the complement of a finite subset in a
  compact Hausdorff complex manifold of class $`C^n` ($`n \ne 0`) has finite CW type.
* {forward}`TauCeti.ComplexManifold.instFiniteCWTypeCompl`: the corresponding low-priority instance
  for finitely punctured compact Riemann surfaces.
* {forward}`TauCeti.ComplexManifold.eulerChar_compl_of_finite`,
  {forward}`TauCeti.ComplexManifold.eulerChar_compl`: $`\chi(M \setminus S) = \chi(M) - \#S` for a
  finite subset $`S` of a compact complex manifold (respectively compact Riemann surface).

## Checks

* For the Riemann sphere the Euler characteristic of this file is $`2`, as computed by
  {name}`TauCeti.eulerChar_onePoint`, and deleting a finite set $`S` gives $`2 - \#S`.
* Hence $`b_2 = b_1 + 1` for the Riemann sphere, over every division ring.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5.
* A. Hatcher, _Algebraic Topology_, Theorem 2.44 and Proposition 3.29.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff

universe u

namespace TauCeti

namespace ComplexManifold

section FiniteCWType

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]

variable (I : ModelWithCorners ℂ E H) [I.Boundaryless] (M) [ChartedSpace H M] in
/-- *Compact complex manifolds have finite CW type.* A compact Hausdorff manifold modelled on a
boundaryless complex model {lean}`I`, of class $`C^n` for some $`n \ne 0`, is homotopy equivalent to
a finite CW complex. With the same charts it is a compact smooth boundaryless real manifold,
modelled on {lean}`I.restrictScalars ℝ`, so this is {name}`TauCeti.FiniteCWType.of_isManifold`. -/
theorem finiteCWType {n : ℕ∞ω} (hn : n ≠ 0) [h : IsManifold I n M] : FiniteCWType M := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact FiniteCWType.of_discreteTopology M
  · have : FiniteDimensional ℂ E := FiniteDimensional.of_locallyCompact_manifold M I
    have : IsManifold (I.restrictScalars ℝ) ∞ M :=
      I.isManifold_restrictScalars ℝ (h.of_ne_zero ∞ hn)
    exact FiniteCWType.of_isManifold (I := I.restrictScalars ℝ) M

/-- *Compact Riemann surfaces have finite CW type.* A compact Hausdorff complex manifold charted on
$`\mathbb{C}` has finite CW type. This is a low-priority instance, the case
$`I = \mathcal{I}(\mathbb{C})` of {name}`TauCeti.ComplexManifold.finiteCWType`. Since
{name}`TauCeti.FiniteCWType` is a proposition, it agrees with every other instance, for example on
the Riemann sphere. -/
instance (priority := 100) instFiniteCWType [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] :
    FiniteCWType M :=
  finiteCWType M 𝓘(ℂ) one_ne_zero

variable (I : ModelWithCorners ℂ E H) [I.Boundaryless] [ChartedSpace H M] in
/-- *Complements of finite sets in compact complex manifolds have finite CW type.* Let {lean}`M` be
a compact Hausdorff manifold modelled on a boundaryless complex model {lean}`I`, of class $`C^n` for
some $`n \ne 0`, and let $`S \subseteq M` be finite. Then $`M \setminus S` has finite CW type. -/
theorem finiteCWType_compl {S : Set M} (hS : S.Finite) {n : ℕ∞ω} (hn : n ≠ 0)
    [h : IsManifold I n M] : FiniteCWType ↥Sᶜ := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact FiniteCWType.of_discreteTopology ↥Sᶜ
  · have : FiniteDimensional ℂ E := FiniteDimensional.of_locallyCompact_manifold M I
    have : IsManifold (I.restrictScalars ℝ) ∞ M :=
      I.isManifold_restrictScalars ℝ (h.of_ne_zero ∞ hn)
    exact hS.finiteCWType_compl_of_isManifold (I.restrictScalars ℝ)

/-- *Finitely punctured compact Riemann surfaces have finite CW type.* Deleting a finite subset
{lean}`S` from a compact Hausdorff complex manifold charted on $`\mathbb{C}` leaves an open Riemann
surface of finite CW type. -/
instance (priority := 100) instFiniteCWTypeCompl [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    {S : Set M} [Finite S] : FiniteCWType ↥Sᶜ :=
  finiteCWType_compl 𝓘(ℂ) S.toFinite one_ne_zero

variable (I : ModelWithCorners ℂ E H) [I.Boundaryless] [ChartedSpace H M] in
/-- *Euler characteristic of a finitely punctured compact complex manifold.* Deleting a finite
subset {lean}`S` from a compact Hausdorff complex manifold {lean}`M` of class $`C^n` ($`n \ne 0`)
subtracts $`\#S` from its Euler characteristic, because {lean}`M` has even real dimension
$`2 \cdot \dim_{\mathbb{C}} E`. -/
theorem eulerChar_compl_of_finite {S : Set M} (hS : S.Finite) {n : ℕ∞ω} (hn : n ≠ 0)
    [h : IsManifold I n M] :
    @eulerChar ↥Sᶜ _ (finiteCWType_compl I hS hn) =
      @eulerChar M _ (finiteCWType M I hn) - S.ncard := by
  rcases isEmpty_or_nonempty M with _ | _
  · have := finiteCWType M I hn
    have := finiteCWType_compl I hS hn
    simp [eulerChar_of_discreteTopology, S.eq_empty_of_isEmpty]
  · have : FiniteDimensional ℂ E := FiniteDimensional.of_locallyCompact_manifold M I
    have : IsManifold (I.restrictScalars ℝ) ∞ M :=
      I.isManifold_restrictScalars ℝ (h.of_ne_zero ∞ hn)
    rw [hS.eulerChar_compl_of_isManifold (I.restrictScalars ℝ), finrank_real_of_complex E,
      pow_mul, neg_one_sq, one_pow, one_mul]

/-- *Euler characteristic of a finitely punctured compact Riemann surface.* Deleting a finite subset
{lean}`S` from a compact Riemann surface {lean}`M` gives $`\chi(M \setminus S) = \chi(M) - \#S`. -/
theorem eulerChar_compl [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] (S : Set M) [Finite S] :
    eulerChar ↥Sᶜ = eulerChar M - S.ncard :=
  eulerChar_compl_of_finite 𝓘(ℂ) S.toFinite one_ne_zero

end FiniteCWType

/-! ### Checks -/

section Checks

/-- *Check: the Riemann sphere.* The finite CW type of `OnePoint ℂ` as a compact complex
manifold gives Euler characteristic `2`, the value of `TauCeti.eulerChar_onePoint`. -/
example :
    @eulerChar (OnePoint ℂ) _ (finiteCWType (OnePoint ℂ) 𝓘(ℂ) (n := ω) (by simp)) = 2 := by
  rw [eulerChar_onePoint, Complex.finrank_real_complex]
  norm_num

/-- *Check: finitely punctured Riemann sphere.* Deleting a finite set `S` from `OnePoint ℂ`
leaves a Riemann surface of Euler characteristic `2 - #S`. -/
example (S : Set (OnePoint ℂ)) [Finite S] :
    eulerChar ↥Sᶜ = 2 - (S.ncard : ℤ) := by
  rw [eulerChar_compl, eulerChar_onePoint, Complex.finrank_real_complex]
  norm_num

/-- *Check: Betti numbers of the Riemann sphere.* By
`TauCeti.eulerChar_eq_one_sub_finrank_add_finrank` and `TauCeti.eulerChar_onePoint`, the Riemann
sphere has `b₂ = b₁ + 1` over every division ring. -/
example (k : Type) [DivisionRing k] :
    finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of (OnePoint ℂ))) =
      finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of (OnePoint ℂ))) + 1 := by
  have := eulerChar_eq_one_sub_finrank_add_finrank (OnePoint ℂ) k (E := ℂ)
    Complex.finrank_real_complex
  rw [eulerChar_onePoint, Complex.finrank_real_complex] at this
  omega

/-- On a compact Riemann surface the Euler characteristic is the signed count of the critical
points of any Morse function on the underlying real surface. -/
example {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ∞ M] {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, ℂ) f) :
    ∑ i ∈ Finset.range (finrank ℝ ℂ + 1), (-1 : ℤ) ^ i * (criticalCount 𝓘(ℝ, ℂ) f i).toNat =
      eulerChar M :=
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar

end Checks

end ComplexManifold

end TauCeti
