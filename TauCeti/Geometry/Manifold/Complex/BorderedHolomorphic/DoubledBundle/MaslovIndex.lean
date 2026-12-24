/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Topology.VectorBundle.FiniteRank.DoubleAlong.WhitneySum
public import TauCeti.Topology.VectorBundle.FiniteRank.FirstChernClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov index of a bundle pair

Let $`M` be a compact Hausdorff Riemann surface with boundary and $`(C, F)` a bundle pair over $`M`:
a complex core $`C` real along the boundary, $`F` being the real coordinate subbundle over the
boundary. The *Maslov index* $`\mu(C, F) = c_1(E_F)[\Sigma_{\mathbb{C}}]`
({forward}`TauCeti.FiniteRankBundleCore.maslovIndex`) is the first Chern class of the doubled bundle
$`E_F`, given by {name}`TauCeti.SchottkyDouble.doubledBundleCore` applied to $`C` and $`hC`,
evaluated on the fundamental class of the canonical orientation of the Schottky double
$`\Sigma_{\mathbb{C}}`, a compact Riemann surface without boundary.

The doubled bundle used here is the topological double of $`C` along the boundary, which involves no
choices. The first Chern class only depends on a complex vector bundle up to topological
isomorphism, so the Maslov index is natural under isomorphisms of bundle pairs
({forward}`TauCeti.FiniteRankBundleCore.maslovIndex_eq_of_iso`): an isomorphism $`e : C \cong C'`
whose fibre maps over the boundary commute with coordinatewise conjugation, that is, which carries
$`F` onto $`F'`, doubles to an isomorphism of the doubled bundles commuting with the lifted
involutions ({name}`TauCeti.FiniteRankBundleCore.doubleAlongIso`,
{name}`TauCeti.FiniteRankBundleCore.doubleAlongMap_totalSpaceMap_doubleAlongSwap`).

In particular the Maslov index is independent of the choices made to give the doubled bundle a
smooth structure. Each collar form $`G` of $`C` supplied by
{name (scope := "TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle.CollarForm")}`TauCeti.SchottkyDouble.exists_iso_contMDiffOn_coordChange_doubledBundleCore`,
for any collar projection, comparison and neighbourhood of the boundary, comes with an isomorphism
$`G \cong C` commuting with conjugation over the boundary. So the smooth doubled bundle of $`G` is
isomorphic to the topological double of $`C`, compatibly with the lifted involutions, and $`G` and
$`C` have the same Maslov index.

The trivial pair $`(\mathbb{C}^n, \mathbb{R}^n)` has Maslov index zero
({forward (full := TauCeti.FiniteRankBundleCore.maslovIndex_trivial)}`maslovIndex_trivial`): its
double is the trivial bundle over $`\Sigma_{\mathbb{C}}`
({name}`TauCeti.FiniteRankBundleCore.doubleAlongTrivialIso`).

The Maslov index is additive under direct sums of bundle pairs
({forward (full := TauCeti.FiniteRankBundleCore.maslovIndex_whitneySum)}`maslovIndex_whitneySum`):
$`\mu(C \oplus D, F \oplus F') = \mu(C, F) + \mu(D, F')`. The double of a Whitney sum is the Whitney
sum of the doubles ({name}`TauCeti.FiniteRankBundleCore.doubleAlongWhitneySumIso`), and the first
Chern class is additive under Whitney sums
({name}`TauCeti.FiniteRankBundleCore.firstChernClass_whitneySum`).

## Main definitions

* {forward}`TauCeti.FiniteRankBundleCore.maslovIndex`: the Maslov index
  $`\mu(C, F) = c_1(E_F)[\Sigma_{\mathbb{C}}]` of a bundle pair over a compact Riemann surface with
  boundary.

## Main results

* {forward}`TauCeti.FiniteRankBundleCore.maslovIndex_eq_of_iso`: isomorphic bundle pairs have the
  same Maslov index.
* {forward}`TauCeti.FiniteRankBundleCore.maslovIndex_trivial`: the trivial pair has Maslov index
  zero.
* {forward}`TauCeti.FiniteRankBundleCore.maslovIndex_whitneySum`: the Maslov index is additive under
  direct sums.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, Appendix
  C.3 (the boundary Maslov index as $`c_1(E_F)[\Sigma_{\mathbb{C}}]`, and its direct sum axiom in
  Theorem C.3.5).
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold

namespace TauCeti.FiniteRankBundleCore

variable {M : Type} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [HasGroupoid M borderedHolomorphicGroupoid] [T2Space M] [CompactSpace M]

local notation "A" => (borderedInterior M : Set M)ᶜ

/-- *The Maslov index of a bundle pair* $`\mu(C, F) = c_1(E_F)[\Sigma_{\mathbb{C}}]`, for a complex
core {lean}`C` over a compact Riemann surface with boundary {lean}`M`, real along the boundary with
real subbundle $`F`: the first Chern class of the doubled bundle $`E_F`
({name}`TauCeti.SchottkyDouble.doubledBundleCore`) evaluated on the fundamental class of the
canonical orientation of the Schottky double. -/
def maslovIndex (C : FiniteRankBundleCore ℂ M) (hC : C.IsRealAlong A) : ℤ :=
  ((complexHomologicalOrientation (SchottkyDouble M)).evalFundamentalClass
    Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
    (SchottkyDouble.doubledBundleCore C hC).firstChernClass).down

/-- The Maslov index is the first Chern class of the doubled bundle evaluated on the fundamental
class of the Schottky double. -/
theorem maslovIndex_def (C : FiniteRankBundleCore ℂ M) (hC : C.IsRealAlong A) :
    C.maslovIndex hC =
      ((complexHomologicalOrientation (SchottkyDouble M)).evalFundamentalClass
        Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
        (SchottkyDouble.doubledBundleCore C hC).firstChernClass).down :=
  (rfl)

/-- *Naturality of the Maslov index.* Isomorphic bundle pairs have the same Maslov index: an
isomorphism $`e : C \cong C'` whose fibre maps over the boundary commute with coordinatewise
conjugation, so carry the real subbundle of {lean}`C` onto that of {lean}`C'`, doubles to an
isomorphism of the doubled bundles. -/
theorem maslovIndex_eq_of_iso {C C' : FiniteRankBundleCore ℂ M} (hC : C.IsRealAlong A)
    (hC' : C'.IsRealAlong A) (e : C ≅ C')
    (he : ∀ a ∈ A, ∀ v, e.hom.fiberMap a (star v) = star (e.hom.fiberMap a v)) :
    C.maslovIndex hC = C'.maslovIndex hC' := by
  rw [maslovIndex_def, maslovIndex_def, SchottkyDouble.doubledBundleCore_eq,
    SchottkyDouble.doubledBundleCore_eq, firstChernClass_eq_of_iso (doubleAlongIso hC hC' e he)]

/-- *The trivial pair $`(\mathbb{C}^n, \mathbb{R}^n)` has Maslov index zero*: its doubled bundle is
trivial. -/
@[simp]
theorem maslovIndex_trivial (n : ℕ) :
    (trivial ℂ M n).maslovIndex (isRealAlong_trivial n A) = 0 := by
  rw [maslovIndex_def, SchottkyDouble.doubledBundleCore_eq,
    firstChernClass_eq_of_iso (doubleAlongTrivialIso n), firstChernClass_trivial, map_zero,
    ULift.zero_down]

/-- *Additivity of the Maslov index under direct sums*:
$`\mu(C \oplus D, F \oplus F') = \mu(C, F) + \mu(D, F')` for bundle pairs $`(C, F)` and $`(D, F')`
over the same compact Riemann surface with boundary. -/
theorem maslovIndex_whitneySum {C D : FiniteRankBundleCore ℂ M} (hC : C.IsRealAlong A)
    (hD : D.IsRealAlong A) :
    (whitneySum C D).maslovIndex (hC.whitneySum hD) = C.maslovIndex hC + D.maslovIndex hD := by
  rw [maslovIndex_def, maslovIndex_def, maslovIndex_def, SchottkyDouble.doubledBundleCore_eq,
    SchottkyDouble.doubledBundleCore_eq, SchottkyDouble.doubledBundleCore_eq,
    firstChernClass_eq_of_iso (doubleAlongWhitneySumIso hC hD), firstChernClass_whitneySum,
    map_add, ULift.add_down]

end TauCeti.FiniteRankBundleCore
