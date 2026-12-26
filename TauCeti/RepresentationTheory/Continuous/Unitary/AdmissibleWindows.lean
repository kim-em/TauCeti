/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Admissible windows for square-integrable representations

Let $`\pi` be a unitary representation of a group $`G` on a Hilbert space $`V`, and let $`\mu` be a
left-invariant measure on $`G` (in practice a regular left Haar measure on a locally compact group).
A window $`u : V` is _admissible_ when $`g \mapsto \langle \pi(g) u, a \rangle` belongs to
$`L^2(\mu)` for every signal $`a : V`, i.e. $`u \in \operatorname{squareIntegrableVectors}_\mu(\pi)`
({name}`ContRepresentation.squareIntegrableVectors`). For a strongly continuous, topologically
irreducible, square-integrable unitary representation on a complex Hilbert space with a regular left
Haar measure, these admissible windows form the domain of the Duflo–Moore operator, without assuming
unimodularity of $`G`.

* *One-coefficient criterion*
  ({forward}`ContRepresentation.IsTopologicallyIrreducible.mem_squareIntegrableVectors_of_memLp`):
  for a topologically irreducible unitary representation on a complex Hilbert space and a
  left-invariant measure $`\mu` on a group with measurable multiplication, if
  $`\langle \pi(\cdot) u, a \rangle \in L^2(\mu)` for a single nonzero signal $`a`, then
  $`\operatorname{coeffPMap}_\mu(\pi, u)` has full domain, so $`u` is admissible. The proof uses the
  closed graph space projection {name}`LinearPMap.graphFst` (and its intertwining packaging
  {name}`LinearPMap.graphFstIntertwiningMap` for {name}`LinearPMap.graphSpaceRepresentation`)
  together with Schur's lemma
  ({name}`ContRepresentation.IsTopologicallyIrreducible.exists_eq_smul_one`).
* *Density from a single nonzero matrix coefficient*
  ({forward}`ContRepresentation.IsTopologicallyIrreducible.dense_squareIntegrableVectors_of_memLp`):
  combining the one-coefficient criterion with right-translation rescaling by the modular character
  ({name}`MeasureTheory.Measure.map_right_mul_eq_modularCharacter_smul_of_regular`), if a
  topologically irreducible unitary representation on a complex Hilbert space has a single nonzero
  square integrable matrix coefficient for a regular left Haar measure $`\mu` on a locally compact
  group, then $`\operatorname{squareIntegrableVectors}_\mu(\pi)` is dense in $`H`.

## Main statements

* {forward}`ContRepresentation.IsTopologicallyIrreducible.mem_squareIntegrableVectors_of_memLp`: the
  one-coefficient criterion for admissibility.
* {forward (full := ContRepresentation.IsTopologicallyIrreducible.dense_squareIntegrableVectors_of_memLp_of_forall_map_mul_right_le)}`IsTopologicallyIrreducible.dense_squareIntegrableVectors_of_memLp_of_forall_map_mul_right_le`:
  density of the admissible windows from a single nonzero square-integrable matrix coefficient when
  right translations rescale $`\mu` by finite scalars.
* {forward}`ContRepresentation.IsTopologicallyIrreducible.dense_squareIntegrableVectors_of_memLp`:
  density of the admissible windows from a single nonzero square-integrable matrix coefficient for a
  regular left Haar measure.

## References

* M. Duflo and C. C. Moore, *On the regular representation of a nonunimodular locally compact
  group*, J. Funct. Anal. 21 (1976), 209–243, Theorem 3.
* H. Führ, _Abstract Harmonic Analysis of Continuous Wavelet Transforms_, Lecture Notes in
  Mathematics 1863, Springer (2005), §2.4.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ContRepresentation

section Complex

variable {G H : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : ContRepresentation ℂ G H} {μ : Measure G}

namespace IsTopologicallyIrreducible

/-- *One-coefficient criterion for admissible windows.* Let {lean}`π` be a topologically irreducible
unitary representation on a complex Hilbert space and {lean}`μ` a left-invariant measure on a group
{lean}`G` with measurable multiplication. If $`g \mapsto \langle \pi(g) u, a \rangle` is square
integrable for a single nonzero signal {lean}`a`, then {lean}`u` is admissible
({lean}`u ∈ π.squareIntegrableVectors μ`). -/
theorem mem_squareIntegrableVectors_of_memLp [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {u a : H} (ha₀ : a ≠ 0)
    (hsq : MemLp (fun g ↦ ⟪π g u, a⟫_ℂ) 2 μ) :
    u ∈ π.squareIntegrableVectors μ := by
  have : CompleteSpace (π.coeffPMap μ u).graphSpace :=
    (isClosed_coeffPMap (π := π) (μ := μ) u).completeSpace_graphSpace
  have heq := hu.isEquivariant_coeffPMap (μ := μ) u
  have hGu := LinearPMap.isUnitary_graphSpaceRepresentation heq hu μ.isUnitary_leftRegular
  let P := LinearPMap.graphFstIntertwiningMap heq
  let S : H →L[ℂ] H := P.toContinuousLinearMap ∘L (P.adjoint hGu hu).toContinuousLinearMap
  have hcomm (g : G) : π g * S = S * π g :=
    ((P.comp (P.adjoint hGu hu)).isIntertwining' g).symm
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hu hcomm
  have hS (x : H) : P.toContinuousLinearMap (P.toContinuousLinearMap.adjoint x) = c • x := by
    simpa only [S, ContIntertwiningMap.toContinuousLinearMap_adjoint,
      ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self] using
      DFunLike.congr_fun hc x
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hcomp0 :
        P.toContinuousLinearMap.adjoint.adjoint ∘L P.toContinuousLinearMap.adjoint = 0 := by
      ext x
      simpa [ContinuousLinearMap.adjoint_adjoint] using hS x
    have hPadj0 : P.toContinuousLinearMap.adjoint = 0 :=
      ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.1 hcomp0
    have hP0 : P.toContinuousLinearMap = 0 :=
      ContinuousLinearMap.adjoint.map_eq_zero_iff.1 hPadj0
    have ha0' : a = 0 := by
      simpa [P, LinearPMap.toContinuousLinearMap_graphFstIntertwiningMap,
        LinearPMap.graphFst_toGraphSpace] using
        DFunLike.congr_fun hP0
          ((π.coeffPMap μ u).toGraphSpace ⟨a, mem_coeffPMap_domain_iff.2 hsq⟩)
    exact ha₀ ha0'
  refine mem_squareIntegrableVectors_iff_coeffPMap_domain_eq_top.2 ?_
  rw [← LinearPMap.range_graphFst]
  refine LinearMap.range_eq_top.2 fun x ↦ ⟨c⁻¹ • P.toContinuousLinearMap.adjoint x, ?_⟩
  have hx : P.toContinuousLinearMap (c⁻¹ • P.toContinuousLinearMap.adjoint x) = x := by
    rw [map_smul, hS, inv_smul_smul₀ hc0]
  simpa only [P, LinearPMap.toContinuousLinearMap_graphFstIntertwiningMap,
    ContinuousLinearMap.coe_coe] using hx

/-- If a topologically irreducible unitary representation on a complex Hilbert space has a single
nonzero matrix coefficient {lean}`fun g ↦ ⟪π g u, a⟫_ℂ` in $`L^2(\mu)` with $`u \ne 0` and
$`a \ne 0`, for a left-invariant measure {lean}`μ` on a group with measurable multiplication whose
right translations rescale {lean}`μ` by finite scalars, then the admissible windows form a dense
subspace. -/
theorem dense_squareIntegrableVectors_of_memLp_of_forall_map_mul_right_le [MeasurableMul G]
    [μ.IsMulLeftInvariant]
    (hμ : ∀ h : G, ∃ c : ℝ≥0, Measure.map (· * h) μ ≤ (c : ℝ≥0∞) • μ)
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {u a : H} (hu₀ : u ≠ 0)
    (ha₀ : a ≠ 0) (hsq : MemLp (fun g ↦ ⟪π g u, a⟫_ℂ) 2 μ) :
    Dense (π.squareIntegrableVectors μ : Set H) :=
  hirr.dense_squareIntegrableVectors_of_forall_map_mul_right_le hμ hu₀
    (hirr.mem_squareIntegrableVectors_of_memLp hu ha₀ hsq)

/-- If a topologically irreducible unitary representation on a complex Hilbert space has a single
nonzero matrix coefficient {lean}`fun g ↦ ⟪π g u, a⟫_ℂ` in $`L^2(\mu)` with $`u \ne 0` and
$`a \ne 0`, for a regular left Haar measure {lean}`μ` on a locally compact group, then the
admissible windows form a dense subspace. -/
theorem dense_squareIntegrableVectors_of_memLp [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {u a : H} (hu₀ : u ≠ 0)
    (ha₀ : a ≠ 0) (hsq : MemLp (fun g ↦ ⟪π g u, a⟫_ℂ) 2 μ) :
    Dense (π.squareIntegrableVectors μ : Set H) :=
  hirr.dense_squareIntegrableVectors hu₀ (hirr.mem_squareIntegrableVectors_of_memLp hu ha₀ hsq)

end IsTopologicallyIrreducible

end Complex

end ContRepresentation
