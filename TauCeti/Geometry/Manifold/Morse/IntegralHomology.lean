/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Perfect
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField
import TauCeti.Geometry.Manifold.Morse.CWModel
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral homology from a Morse function with even indices

Let $`M` be a compact boundaryless manifold carrying a Morse function $`f` all of whose critical
points have even index. By the lacunary principle $`f` is perfect over every division ring, so the
odd Betti numbers of $`M` vanish over every field
({name}`TauCeti.IsMorse.bettiNumber_eq_zero_of_odd`), in particular over every prime field
$`\mathbb{F}_p`. This file deduces the integral statement:

* the integral homology $`H_j(M; \mathbb{Z})` vanishes in odd degrees
  ({forward}`TauCeti.IsMorse.isZero_singularHomology_int_of_odd`);
* it is a free abelian group in every degree ({forward}`TauCeti.IsMorse.free_singularHomology_int`),
  of finite rank ({name}`TauCeti.finite_singularHomology_int_of_isManifold`, in
  {module}`TauCeti.Geometry.Manifold.Morse.CWModel`).

The argument uses no cell structure beyond finiteness. Every compact boundaryless manifold has
finite CW type ({name}`TauCeti.FiniteCWType.of_isManifold`), so its integral homology is finitely
generated ({name}`TauCeti.finite_singularHomology_int_of_isManifold`, from
{name}`TauCeti.finite_singularHomology_int_of_finiteCWType`); no Morse function is needed for this.
In the coefficient long exact sequence of
$`0 \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z}/p \longrightarrow 0`,
vanishing of $`H_{j+1}(M; \mathbb{F}_p)` for odd $`j + 1` makes multiplication by $`p` injective on
$`H_j(M; \mathbb{Z})`, and vanishing of $`H_j(M; \mathbb{F}_p)` for odd $`j` makes it onto. A
finitely generated abelian group on which every prime acts injectively is free, and one on which
every prime acts surjectively is zero
({name}`TopCat.isTorsionFree_singularHomology_of_forall_isZero_zmod`,
{name}`TopCat.isZero_singularHomology_of_forall_isZero_zmod`).

## Main results

* {forward}`TauCeti.IsMorse.isZero_singularHomology_int_of_odd`: if all indices are even, the
  odd-degree integral homology vanishes.
* {forward}`TauCeti.IsMorse.free_singularHomology_int`: if all indices are even, the integral
  homology is free in every degree.

## References

* R. Bott, _Lectures on Morse theory, old and new_, Bull. Amer. Math. Soc. (N.S.) 7 (1982),
  331–358, §1 (the lacunary principle).
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A (the universal coefficient theorem and change of coefficients).
-/

public section

open CategoryTheory Limits AlgebraicTopology Module
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}

/-- For a Morse function with only even indices on a compact boundaryless manifold {lean}`M`, the
homology of {lean}`M` with coefficients in the integer module $`\mathbb{Z}/p`, for a prime
{lean}`p`, vanishes in odd degrees. -/
private theorem IsMorse.isZero_singularHomology_zmod_of_odd (hf : IsMorse I f)
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : Odd j) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) j).obj
      (ModuleCat.of ℤ (ULift.{u} (ZMod p)))).obj (TopCat.of M)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- the homology over the field `𝔽_p` is finite-dimensional of dimension the odd Betti number `0`
  have := (hf.isPerfectMorse_of_even (k := ULift.{u} (ZMod p)) heven).finite_singularHomology j
  have h := hf.bettiNumber_eq_zero_of_odd (k := ULift.{u} (ZMod p)) heven hj
  rw [bettiNumber_def, finrank_zero_iff] at h
  exact ((TopCat.of M).isZero_singularHomology_zmod_iff_of_ringEquiv p ULift.ringEquiv j).2
    (ModuleCat.isZero_of_subsingleton _)

/-- *Odd integral homology vanishes for a Morse function with only even indices.* On a compact
boundaryless manifold {lean}`M` carrying a Morse function all of whose critical points have even
index, $`H_j(M; \mathbb{Z}) = 0` for every odd {lean}`j`. -/
theorem IsMorse.isZero_singularHomology_int_of_odd (hf : IsMorse I f)
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) {j : ℕ} (hj : Odd j) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) j).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  have := finite_singularHomology_int_of_isManifold M I j
  exact (TopCat.of M).isZero_singularHomology_of_forall_isZero_zmod j fun _ hp ↦
    hf.isZero_singularHomology_zmod_of_odd heven hp hj

/-- *Integral homology is free for a Morse function with only even indices.* On a compact
boundaryless manifold {lean}`M` carrying a Morse function all of whose critical points have even
index, $`H_j(M; \mathbb{Z})` is a free abelian group in every degree: it is zero in odd degrees, and
in even degrees it is finitely generated and torsion-free. -/
theorem IsMorse.free_singularHomology_int (hf : IsMorse I f)
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) (j : ℕ) :
    Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) j).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  have := finite_singularHomology_int_of_isManifold M I j
  rcases Nat.even_or_odd j with hj | hj
  · -- in even degree `j`, the prime field homology vanishes in the odd degree `j + 1`
    have := (TopCat.of M).isTorsionFree_singularHomology_of_forall_isZero_zmod j fun _ hp ↦
      hf.isZero_singularHomology_zmod_of_odd heven hp hj.add_one
    infer_instance
  · have := ModuleCat.isZero_iff_subsingleton.1 (hf.isZero_singularHomology_int_of_odd heven hj)
    infer_instance

end TauCeti
