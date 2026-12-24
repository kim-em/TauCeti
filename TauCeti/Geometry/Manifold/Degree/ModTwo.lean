/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.ModTwoDegree
public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Geometry.Manifold.RegularValue.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# The mod 2 degree of a smooth map is the parity of the number of preimages

Let $`f : M \to N` be a $`C^1` map between closed manifolds of the same dimension $`n`, with $`N`
connected, neither of them assumed orientable. With coefficients in {lean}`ZMod 2`, or more
generally in a Dedekind-finite ring $`K` whose only unit is $`1`, both manifolds have unique
fundamental classes $`\mu` and $`\nu`
({name}`TauCeti.existsUnique_isFundamentalClass_of_subsingleton_units`), and
$`f_* \mu = \deg_2(f) \cdot \nu` for the mod $`2` degree $`\deg_2(f)`. For every regular value $`y`
of $`f`,

$`f_* \mu = \#f^{-1}(y) \cdot \nu`

({forward}`TauCeti.IsRegularValue.singularHomologyMap_eq_ncard_smul`): the mod $`2` degree is the
parity of the number of preimages of a regular value. So $`f_* \mu` vanishes in
$`H_n(N; \mathbb{Z}/2)` exactly when that number is even
({forward}`TauCeti.IsRegularValue.singularHomologyMap_eq_zero_iff_even_ncard`), and it has the same
parity at all regular values ({forward}`TauCeti.IsRegularValue.natCast_ncard_preimage_eq`). This is
the homological form of Milnor's mod $`2` degree.

At a regular point the derivative of $`f` is invertible, so by the inverse function theorem $`f` is
a local homeomorphism there, and the fibre over a regular value of a map from a compact manifold is
finite. The count is then {name}`TauCeti.singularHomologyMap_eq_ncard_smul`. Local homology needs
charts in the model vector space; the manifolds are read in it through
{name}`TauCeti.BoundarylessModel`, so the models $`I` and $`J` may be any boundaryless models with
corners.

For oriented manifolds, the integral version counts preimages with the signs of the Jacobians
({name (scope := "TauCeti.Geometry.Manifold.Degree.Homological")}`TauCeti.Manifold.Orientation.exists_singularHomologyMap_eq_degreeAtRegularValue_smul`);
the mod $`2` count needs no orientation. For the double cover $`S^1 \to S^1`, $`z \mapsto z^2`,
every point has two preimages, so $`f_*[S^1] = 0` in $`H_1(S^1; \mathbb{Z}/2)`, while the integral
degree is $`2`.

## Main results

* {forward}`TauCeti.IsRegularValue.singularHomologyMap_eq_ncard_smul`:
  $`f_* \mu = \#f^{-1}(y) \cdot \nu` at a regular value $`y`.
* {forward}`TauCeti.IsRegularValue.natCast_ncard_preimage_eq`: two regular values have the same
  number of preimages in $`K`, so over {lean}`ZMod 2` the same parity.
* {forward}`TauCeti.IsRegularValue.singularHomologyMap_eq_zero_iff_even_ncard`: over {lean}`ZMod 2`,
  {forward_lean}`f_* μ = 0` exactly when a regular value has an even number of preimages.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia, 1965,
  §4 (the degree mod 2).
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Proposition 2.30, and Section 3.3, Theorem 3.26.
-/

public section

noncomputable section

open Module Set
open scoped Manifold

universe w

namespace TauCeti

section SubsingletonUnits

variable {E F M N : Type w} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J 1 N] [ConnectedSpace N]
  {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

variable (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]

include hE hF in
/-- *The mod 2 degree counts the preimages of a regular value.* Let $`f : M \to N` be a $`C^1` map
between closed manifolds of the same dimension {lean}`n`, with {lean}`N` connected, and let
{lean}`μ` and {lean}`ν` be fundamental classes of {lean}`M` and {lean}`N` with coefficients in a
ring {lean}`K` whose only unit is $`1`, such as {lean}`ZMod 2`. Then
$`f_* \mu = \#f^{-1}(y) \cdot \nu` for every regular value {lean}`y` of {lean}`f`. No orientation of
{lean}`M` or {lean}`N` is needed. -/
theorem IsRegularValue.singularHomologyMap_eq_ncard_smul {f : C(M, N)} (hf : ContMDiff I J 1 f)
    {y : N} (hy : IsRegularValue I J f y)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hν : IsFundamentalClass ν) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) n).obj
        (ModuleCat.of K K)).map (TopCat.ofHom f)).hom μ = ((f ⁻¹' {y}).ncard : K) • ν := by
  -- Local homology is read in charts with values in the model vector spaces.
  let : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel I M))
  let : ChartedSpace F N := inferInstanceAs (ChartedSpace F (BoundarylessModel J N))
  exact TauCeti.singularHomologyMap_eq_ncard_smul K hE hF
    (hy.finite_preimage_of_isProperMap (hE.trans hF.symm) f.continuous.isProperMap)
    (hy.isLocalHomeomorphOn_preimage (hE.trans hF.symm) hf le_rfl) hμ hν

include hE hF in
/-- *The parity of the number of preimages does not depend on the regular value.* For a $`C^1` map
$`f : M \to N` between closed manifolds of the same dimension, with {lean}`N` connected, two regular
values have the same number of preimages in a ring {lean}`K` whose only unit is $`1`, provided
{lean}`M` and {lean}`N` have fundamental classes with coefficients in {lean}`K`, as compact
manifolds do. Over {lean}`ZMod 2` this is the invariance of the mod $`2` degree. -/
theorem IsRegularValue.natCast_ncard_preimage_eq {f : C(M, N)} (hf : ContMDiff I J 1 f)
    {y y' : N} (hy : IsRegularValue I J f y) (hy' : IsRegularValue I J f y')
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hν : IsFundamentalClass ν) :
    ((f ⁻¹' {y}).ncard : K) = (f ⁻¹' {y'}).ncard := by
  let : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel I M))
  let : ChartedSpace F N := inferInstanceAs (ChartedSpace F (BoundarylessModel J N))
  have hdim := hE.trans hF.symm
  exact natCast_ncard_preimage_eq_of_isLocalHomeomorphOn K hE hF
    (hy.finite_preimage_of_isProperMap hdim f.continuous.isProperMap)
    (hy.isLocalHomeomorphOn_preimage hdim hf le_rfl)
    (hy'.finite_preimage_of_isProperMap hdim f.continuous.isProperMap)
    (hy'.isLocalHomeomorphOn_preimage hdim hf le_rfl) hμ hν

end SubsingletonUnits

section ZModTwo

variable {E F M N : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J 1 N] [ConnectedSpace N]
  {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hE hF in
/-- *Milnor's mod 2 degree.* For a $`C^1` map $`f : M \to N` between closed manifolds of the same
dimension, with {lean}`N` connected, and the mod $`2` fundamental classes {lean}`μ` and {lean}`ν`,
$`f_* \mu` vanishes in $`H_n(N; \mathbb{Z}/2)` exactly when a regular value {lean}`y` of {lean}`f`
has an even number of preimages. -/
theorem IsRegularValue.singularHomologyMap_eq_zero_iff_even_ncard {f : C(M, N)}
    (hf : ContMDiff I J 1 f) {y : N} (hy : IsRegularValue I J f y)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hν : IsFundamentalClass ν) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f)).hom μ = 0 ↔
      Even (f ⁻¹' {y}).ncard := by
  let : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel I M))
  let : ChartedSpace F N := inferInstanceAs (ChartedSpace F (BoundarylessModel J N))
  exact TauCeti.singularHomologyMap_eq_zero_iff_even_ncard hE hF
    (hy.finite_preimage_of_isProperMap (hE.trans hF.symm) f.continuous.isProperMap)
    (hy.isLocalHomeomorphOn_preimage (hE.trans hF.symm) hf le_rfl) hμ hν

end ZModTwo

end TauCeti
