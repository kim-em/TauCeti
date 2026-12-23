/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Morse.CWModel
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler characteristic of a closed oriented smooth surface

Let $`M` be a compact connected Hausdorff smooth surface without boundary, modelled on a real
two-dimensional inner product space $`E`, with a smooth orientation $`o`. Then $`M` has finite CW
type ({name}`TauCeti.FiniteCWType.of_isManifold`, from a Morse function on $`M`), so its finite-CW
Euler characteristic {name}`TauCeti.eulerChar` $`M` is defined, and $`o` determines a homological
orientation ({name}`TauCeti.Manifold.Orientation.toHomologicalOrientation`). The Euler--Poincaré
computation for homologically oriented surfaces
({name}`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_finrank_singularHomology_one`) then
gives $`\chi(M) = 2 - b_1(M; \mathbb{Q})`, and in particular $`\chi(M) \le 2`. Since
$`b_1(M; \mathbb{Q})` is even by Poincaré duality, $`\chi(M) = 2 - 2 \cdot \operatorname{genus}(M)`
for the topological genus {name}`TauCeti.RiemannSurface.genus`
({name}`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`).

The finite CW type instance enters the statements through
{name (full := TauCeti.FiniteCWType.of_isManifold)}`FiniteCWType.of_isManifold`. Since
{name}`TauCeti.FiniteCWType` is a proposition, the statements apply verbatim to
$`\operatorname{eulerChar}(M)` formed with any other instance.

## Main results

* {forward}`TauCeti.Manifold.Orientation.eulerChar_eq_two_sub_finrank_singularHomology_one`: a
  closed connected oriented smooth surface has $`\chi = 2 - b_1`, with rational coefficients.
* {forward}`TauCeti.Manifold.Orientation.eulerChar_le_two`: a closed connected oriented smooth
  surface has $`\chi \le 2`.
* {forward}`TauCeti.Manifold.Orientation.eulerChar_eq_two_sub_two_mul_genus`: a closed connected
  oriented smooth surface has $`\chi = 2 - 2 \cdot \operatorname{genus}`.

## References

* A. Hatcher, _Algebraic Topology_, Sections 2.2 and 3.3.
* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti.Manifold.Orientation

variable {M E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin 2))
  (hn : finrank ℝ E = 2)

include o hn

/-- *The Euler characteristic of a closed oriented smooth surface is $`2 - b_1`.* For a compact
connected Hausdorff smooth surface {lean}`M` without boundary with a smooth orientation {lean}`o`,
the finite-CW Euler characteristic, defined through the finite CW type of
{name}`TauCeti.FiniteCWType.of_isManifold`, is $`2` minus the rank of the first rational singular
homology. -/
theorem eulerChar_eq_two_sub_finrank_singularHomology_one :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    eulerChar M = 2 - (finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of M)) : ℤ) :=
  haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  (o.toHomologicalOrientation (n := 1) hn).eulerChar_eq_two_sub_finrank_singularHomology_one hn

/-- A closed connected oriented smooth surface has Euler characteristic at most two. -/
theorem eulerChar_le_two :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    eulerChar M ≤ 2 :=
  haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  (o.toHomologicalOrientation (n := 1) hn).eulerChar_le_two hn

/-- *The Euler number of a closed oriented smooth surface.* A compact connected Hausdorff smooth
surface {lean}`M` without boundary with a smooth orientation has
$`\chi(M) = 2 - 2 \cdot \operatorname{genus}(M)`, for the finite-CW Euler characteristic of
{name}`TauCeti.FiniteCWType.of_isManifold` and the topological genus
{name}`TauCeti.RiemannSurface.genus`. -/
theorem eulerChar_eq_two_sub_two_mul_genus :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    eulerChar M = 2 - 2 * RiemannSurface.genus M :=
  haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  (o.toHomologicalOrientation (n := 1) hn).eulerChar_eq_two_sub_two_mul_genus hn

end TauCeti.Manifold.Orientation
