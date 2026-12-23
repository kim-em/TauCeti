/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Singular.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler characteristic of a manifold as a sum of Betti numbers

The Euler--Poincaré formula expresses the Euler characteristic of a space $`M` of finite CW type as
the alternating sum of the dimensions of its singular homology over any division ring $`k`. If $`M`
is a Hausdorff space charted on a real normed space of dimension $`n`, its homology vanishes above
degree $`n` ({name}`TauCeti.isZero_singularHomology_of_lt`), so
$`\operatorname{eulerChar}(M) = \sum_{i=0}^{n} (-1)^i \dim H_i(M; k)`. If moreover $`M` is a
connected surface then $`H_0(M; k) = k`, and this reads
$`\operatorname{eulerChar}(M) = 1 - b_1 + b_2`.

Finite CW type is an instance argument; for a compact smooth manifold it is supplied by
{name (scope := "TauCeti.Geometry.Manifold.Morse.CWModel")}`TauCeti.FiniteCWType.of_isManifold`.
These statements do not assert anything about the top Betti number, which needs compactness and an
orientation (see
{name (scope := "TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.OrientedSurface")}`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_finrank_singularHomology_one`).

## Main results

* {forward}`TauCeti.eulerChar_eq_sum_range_finrank_singularHomology`: the Euler characteristic of a
  manifold of finite CW type is the alternating sum of its Betti numbers up to its dimension.
* {forward}`TauCeti.eulerChar_eq_one_sub_finrank_add_finrank`: a connected surface of finite CW type
  has $`\operatorname{eulerChar}(M) = 1 - b_1 + b_2`.

## References

* A. Hatcher, _Algebraic Topology_, Theorem 2.44 and Proposition 3.29.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [FiniteCWType M] (k : Type u) [DivisionRing k]

/-- *The Euler characteristic of a manifold as an alternating sum of Betti numbers.* For a Hausdorff
space {lean}`M` of finite CW type charted on a real normed space of dimension $`n`, and any division
ring {lean}`k`, $`\operatorname{eulerChar}(M) = \sum_{i=0}^{n} (-1)^i \dim H_i(M; k)`. -/
theorem eulerChar_eq_sum_range_finrank_singularHomology :
    eulerChar M = ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i *
      finrank k (((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj
        (TopCat.of M)) := by
  rw [eulerChar_eq_finsum_finrank_singularHomology M k,
    ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range (N := finrank ℝ E + 1) fun i hi ↦
      isZero_singularHomology_of_lt (M := M) (E := E) _ rfl (by omega)]

/-- *The Euler characteristic of a connected surface of finite CW type is $`1 - b_1 + b_2`.* For a
connected Hausdorff space {lean}`M` of finite CW type charted on a real normed space of dimension
$`2`, and any division ring {lean}`k`,
$`\operatorname{eulerChar}(M) = 1 - \dim H_1(M; k) + \dim H_2(M; k)`. The zeroth Betti number is
$`1` because {lean}`M` is path connected. -/
theorem eulerChar_eq_one_sub_finrank_add_finrank [ConnectedSpace M] (hE : finrank ℝ E = 2) :
    eulerChar M = 1 -
      (finrank k (((singularHomologyFunctor (ModuleCat.{u} k) 1).obj (ModuleCat.of k k)).obj
        (TopCat.of M)) : ℤ) +
      finrank k (((singularHomologyFunctor (ModuleCat.{u} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of M)) := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have h₀ := finrank_singularHomology₀_eq_one (k := k) (TopCat.of M)
  rw [eulerChar_eq_sum_range_finrank_singularHomology (E := E) M k, hE]
  simp [Finset.sum_range_succ, h₀]
  ring

end TauCeti
