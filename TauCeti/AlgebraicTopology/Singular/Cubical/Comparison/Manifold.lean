/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import scripts.DocRoles

set_option doc.verso true

/-!
# Cubical homology of a manifold vanishes above its dimension

Let $`M` be a Hausdorff space modelled on a real normed space of finite dimension $`n`, that is, a
topological $`n`-manifold without boundary. Its normalized cubical homology vanishes in every degree
$`k > n` ({forward}`TauCeti.isZero_normalizedCubicalChainComplex_homology_of_lt`), with coefficients
in any ring. This is the cubical form of {name}`TauCeti.isZero_singularHomology_of_lt`, transported
through the comparison of cubical and simplicial singular homology
({name}`TauCeti.singularCubicalHomologyIso`).

Neither compactness nor connectedness is assumed, and the model space may lie in any universe. In
dimension zero this recovers the vanishing of the positive-degree cubical homology of a discrete
space.

## Main results

* {forward}`TauCeti.isZero_normalizedCubicalChainComplex_homology_of_lt`: $`H^{\square}_k(M; R) = 0`
  for an $`n`-manifold $`M` and $`k > n`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Lemma 3.27(b) and Proposition 3.33.
-/

public section

open CategoryTheory Limits Module

universe u

namespace TauCeti

/-- *The cubical homology of a manifold vanishes above the dimension.* For a Hausdorff space
{lean}`M` modelled on a real normed space of dimension {lean}`n`, the normalized cubical homology
$`H^{\square}_k(M; R)` vanishes for $`k > n`, with coefficients in any ring {lean}`R`. -/
theorem isZero_normalizedCubicalChainComplex_homology_of_lt (R : Type u) [Ring R] {M : Type u}
    [TopologicalSpace M] [T2Space M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n k : ℕ} (hn : finrank ℝ E = n) (hk : n < k) :
    IsZero (((normalizedCubicalChainComplex R).obj (TopCat.of M)).homology k) :=
  (isZero_singularHomology_of_lt (ModuleCat.of R R) hn hk).of_iso
    (singularCubicalHomologyIso R (TopCat.of M) k).symm

end TauCeti
