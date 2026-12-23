/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Properties
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reducedness and integrality of $`\operatorname{Proj}`

For an $`\mathbb{N}`-graded ring $`A`, this file shows that $`\operatorname{Proj} A` is a reduced
scheme when $`A` is a reduced ring, and that it is an integral scheme when $`A` is an integral
domain whose irrelevant ideal is nonzero, that is, when $`A` has a nonzero homogeneous element of
positive degree.

## Main results

* {forward}`AlgebraicGeometry.Proj.isReduced`: $`\operatorname{Proj} A` is reduced if $`A` is
  reduced.
* {forward}`AlgebraicGeometry.Proj.isIntegral_of_isDomain`: $`\operatorname{Proj} A` is integral if
  $`A` is a domain with nonzero irrelevant ideal.
* {forward}`AlgebraicGeometry.Proj.dense_basicOpen_of_isDomain`: if $`A` is a domain, the standard
  open of a nonzero element is dense.

## References

* Stacks Project, Tag 01M3 (Proj of a graded ring).

## Provenance

Adapted from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], file
[projects/ModularCurves/ModularCurves/ForMathlib/ProjIntegral.lean][ProjIntegral], declaration
{forward}`AlgebraicGeometry.Proj.isIntegral_of_isDomain`. Here reducedness is a separate instance
for $`\operatorname{Proj}` of any reduced graded ring rather than of a domain, and the positivity
hypothesis is phrased as the nonvanishing of the irrelevant ideal.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[ProjIntegral]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/ForMathlib/ProjIntegral.lean
-/

public section

open HomogeneousLocalization

namespace AlgebraicGeometry.Proj

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜]

/-- $`\operatorname{Proj} A` of a reduced graded ring {lean}`A` is a reduced scheme. -/
instance isReduced [_root_.IsReduced A] : IsReduced (Proj 𝒜) :=
  -- each standard chart `Spec A_{(f)}` is reduced
  have (i : _) : IsReduced ((affineOpenCover 𝒜).openCover.X i) :=
    inferInstanceAs (IsReduced (Spec (.of (Away 𝒜 _))))
  .of_openCover _ (affineOpenCover 𝒜).openCover

-- `Proj A` of a graded domain `A` with nonzero irrelevant ideal, that is, with a nonzero
-- homogeneous element of positive degree, is irreducible.
private theorem irreducibleSpace_of_isDomain [IsDomain A]
    (h : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥) : IrreducibleSpace (Proj 𝒜) :=
  -- the zero ideal is a relevant homogeneous prime lying below every point, hence a generic point
  (irreducibleSpace_def _).mpr <| IsGenericPoint.isIrreducible <| Set.eq_univ_of_forall fun y ↦
    (ProjectiveSpectrum.le_iff_mem_closure 𝒜 ⟨⊥, Ideal.isPrime_bot, mt le_bot_iff.mp h⟩ y).mp
      (bot_le (a := y.asHomogeneousIdeal))

/-- In $`\operatorname{Proj} A` of a graded domain {lean}`A`, the standard open $`D_+(f)` of a
nonzero element {lean}`f` is dense: it contains the zero ideal, which lies below every point. -/
theorem dense_basicOpen_of_isDomain [IsDomain A] {f : A} (hf : f ≠ 0) :
    Dense (basicOpen 𝒜 f : Set (Proj 𝒜)) := by
  refine fun y ↦ ?_
  have h : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥ := fun h ↦
    ProjectiveSpectrum.not_irrelevant_le (𝒜 := 𝒜) y (h ▸ bot_le)
  let x : ProjectiveSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot, mt le_bot_iff.mp h⟩
  have hx : x ∈ (basicOpen 𝒜 f : Set (Proj 𝒜)) :=
    (mem_basicOpen 𝒜 f x).mpr (by simpa [x, ← HomogeneousIdeal.mem_iff] using hf)
  exact closure_mono (Set.singleton_subset_iff.mpr hx)
    ((ProjectiveSpectrum.le_iff_mem_closure 𝒜 x y).mp (bot_le (a := y.asHomogeneousIdeal)))

/-- $`\operatorname{Proj} A` of a graded domain {lean}`A` with nonzero irrelevant ideal, that is,
with a nonzero homogeneous element of positive degree, is an integral scheme. -/
theorem isIntegral_of_isDomain [IsDomain A] (h : HomogeneousIdeal.irrelevant 𝒜 ≠ ⊥) :
    IsIntegral (Proj 𝒜) :=
  -- an irreducible reduced scheme is integral; reducedness is the instance `Proj.isReduced`
  have := irreducibleSpace_of_isDomain 𝒜 h
  isIntegral_of_irreducibleSpace_of_isReduced _

end AlgebraicGeometry.Proj
