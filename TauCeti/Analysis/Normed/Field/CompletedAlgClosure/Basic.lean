/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.Analysis.Normed.Field.Completion
public import TauCeti.Topology.MetricSpace.Ultra.Completion

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Field.Approximation
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed algebraic closure of a complete non-archimedean field

Let $`K` be a field complete for a nontrivial ultrametric absolute value. Its algebraic closure
$`K^{\mathrm{alg}}` carries the spectral norm, the unique power-multiplicative extension of the
absolute value of $`K` (Mathlib's {name}`spectralNorm_unique`), and its uniform completion $`C` is a
complete normed field and normed $`K`-algebra. This file defines both and proves that the separable
closure of $`K` is dense in $`K^{\mathrm{alg}}` and in $`C`. The completion $`C` is nontrivially
normed and ultrametric by the instances for completions of nontrivially normed fields and of
ultrametric spaces.

## Main definitions

* {forward}`TauCeti.SpectralAlgClosure` $`K`: a type synonym of {name}`AlgebraicClosure` $`K` whose
  normed-field and normed-algebra structures are Mathlib's {name}`spectralNorm.normedField` and
  {name}`spectralNorm.normedAlgebra`. The synonym keeps the spectral norm from becoming an instance
  on {name}`AlgebraicClosure` $`K` itself.
* {forward}`TauCeti.SpectralAlgClosure.algEquiv` $`K`: the canonical $`K`-algebra isomorphism
  from {name}`AlgebraicClosure` $`K` to {forward}`TauCeti.SpectralAlgClosure` $`K`.
* {forward}`TauCeti.CompletedAlgClosure` $`K`: the field $`C`, the uniform completion of
  {forward}`TauCeti.SpectralAlgClosure` $`K`.
* {forward}`TauCeti.CompletedAlgClosure.separableClosureCompletionEquiv` identifies the completion
  of $`K^{\mathrm{sep}}` isometrically with $`C`.

## Main results

* {forward}`TauCeti.SpectralAlgClosure.dense_separableClosure`: $`K^{\mathrm{sep}}` is dense in
  $`K^{\mathrm{alg}}`.
* {forward}`TauCeti.CompletedAlgClosure.denseRange_separableClosure`: $`K^{\mathrm{sep}}` is dense
  in $`C`.

## Implementation notes

The density statements specialise {name}`TauCeti.dense_separableClosure` and
{name}`TauCeti.denseRange_separableClosure_completion`, which hold for any algebraically closed
normed field algebraic over a nontrivially normed field.

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
-/

public section

noncomputable section

namespace TauCeti

universe u

/-- The algebraic closure $`K^{\mathrm{alg}}` of a field {lean}`K`, as a type synonym of
{lean}`AlgebraicClosure K`. For a complete non-archimedean {lean}`K` it carries the spectral norm,
the unique power-multiplicative extension of the absolute value of {lean}`K`. The synonym keeps that
norm from becoming an instance on {lean}`AlgebraicClosure K` itself. -/
@[expose] def SpectralAlgClosure (K : Type u) [Field K] : Type u := AlgebraicClosure K

namespace SpectralAlgClosure

section Field

variable (K : Type u) [Field K]

/-- The field structure of {lean}`AlgebraicClosure K`. -/
instance instField : Field (SpectralAlgClosure K) :=
  inferInstanceAs (Field (AlgebraicClosure K))

/-- The {lean}`K`-algebra structure of {lean}`AlgebraicClosure K`. -/
instance instAlgebra : Algebra K (SpectralAlgClosure K) :=
  inferInstanceAs (Algebra K (AlgebraicClosure K))

/-- $`K^{\mathrm{alg}}` is algebraic over {lean}`K`. -/
instance instIsAlgebraic : Algebra.IsAlgebraic K (SpectralAlgClosure K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (AlgebraicClosure K))

/-- $`K^{\mathrm{alg}}` is algebraically closed. -/
instance instIsAlgClosed : IsAlgClosed (SpectralAlgClosure K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))

/-- $`K^{\mathrm{alg}}` is an algebraic closure of {lean}`K`. -/
instance instIsAlgClosure : IsAlgClosure K (SpectralAlgClosure K) :=
  inferInstanceAs (IsAlgClosure K (AlgebraicClosure K))

/-- The canonical {lean}`K`-algebra isomorphism from {lean}`AlgebraicClosure K` to its type synonym
{lean}`SpectralAlgClosure K`, the identity on the underlying type. -/
def algEquiv : AlgebraicClosure K ≃ₐ[K] SpectralAlgClosure K :=
  AlgEquiv.refl

/-- {lean}`algEquiv K` is the identity of the underlying type of {lean}`AlgebraicClosure K`. -/
theorem algEquiv_apply (x : AlgebraicClosure K) : algEquiv K x = x :=
  (rfl)

/-- The inverse of {lean}`algEquiv K` is the identity of the underlying type of
{lean}`AlgebraicClosure K`. -/
theorem algEquiv_symm_apply (x : SpectralAlgClosure K) : (algEquiv K).symm x = x :=
  (rfl)

/-- $`\sigma \mapsto \operatorname{algEquiv}(K) \circ \sigma \circ \operatorname{algEquiv}(K)^{-1}`
is continuous for the Krull topologies: it is the identity of the underlying type of
{lean}`AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`, and both Krull topologies are defined from the
same intermediate fields. -/
theorem continuous_autCongr_algEquiv : Continuous (AlgEquiv.autCongr (algEquiv K)) :=
  continuous_id

end Field

variable (K : Type u) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- The spectral norm on $`K^{\mathrm{alg}}`, for {lean}`K` complete for a nontrivial ultrametric
absolute value. -/
instance instNormedField : NormedField (SpectralAlgClosure K) :=
  spectralNorm.normedField K (SpectralAlgClosure K)

/-- $`K^{\mathrm{alg}}` with the spectral norm is a normed {lean}`K`-algebra. -/
instance instNormedAlgebra : NormedAlgebra K (SpectralAlgClosure K) :=
  spectralNorm.normedAlgebra K (SpectralAlgClosure K)

/-- The spectral norm on $`K^{\mathrm{alg}}` is nontrivial, since it extends the norm of {lean}`K`.
-/
instance instNontriviallyNormedField : NontriviallyNormedField (SpectralAlgClosure K) :=
  spectralNorm.nontriviallyNormedField K (SpectralAlgClosure K)

/-- The spectral norm on $`K^{\mathrm{alg}}` is ultrametric. -/
instance instIsUltrametricDist : IsUltrametricDist (SpectralAlgClosure K) :=
  IsUltrametricDist.of_normedAlgebra K

/-- The norm of $`K^{\mathrm{alg}}` is the spectral norm. -/
theorem norm_def (x : SpectralAlgClosure K) : ‖x‖ = spectralNorm K (SpectralAlgClosure K) x :=
  rfl

/-- *$`K^{\mathrm{sep}}` is dense in $`K^{\mathrm{alg}}`* (de Jong–van der Put, §3.6). -/
theorem dense_separableClosure :
    Dense (separableClosure K (SpectralAlgClosure K) : Set (SpectralAlgClosure K)) :=
  TauCeti.dense_separableClosure K (SpectralAlgClosure K)

end SpectralAlgClosure

/-- The completed algebraic closure $`C` of a complete non-archimedean field {lean}`K`: the uniform
completion of $`K^{\mathrm{alg}}` for the spectral norm, a complete normed field and normed
{lean}`K`-algebra. For $`K = \mathbb{Q}_p` this is the construction of Mathlib's
{name (scope := "Mathlib.NumberTheory.Padics.Complex")}`PadicComplex` $`p`. -/
abbrev CompletedAlgClosure (K : Type u) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] : Type u :=
  UniformSpace.Completion (SpectralAlgClosure K)

namespace CompletedAlgClosure

variable (K : Type u) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- *$`K^{\mathrm{sep}}` is dense in $`C`*. -/
theorem denseRange_separableClosure :
    DenseRange fun x : separableClosure K (SpectralAlgClosure K) ↦
      ((x : SpectralAlgClosure K) : CompletedAlgClosure K) :=
  denseRange_separableClosure_completion K (SpectralAlgClosure K)

open UniformSpace

/-- Completing the separable closure gives the same normed field as completing the
algebraic closure, via the extension of the inclusion. -/
def separableClosureCompletionEquiv :
    Completion (separableClosure K (SpectralAlgClosure K)) ≃ₐ[K] CompletedAlgClosure K :=
  AlgEquiv.ofBijective (separableClosure K (SpectralAlgClosure K)).completionEmbedding
    ⟨(separableClosure K (SpectralAlgClosure K)).isometry_completionEmbedding.injective,
      by
        rw [← Set.range_eq_univ, _root_.IntermediateField.range_completionEmbedding]
        exact (denseRange_separableClosure K).closure_range⟩

-- Keep this expansion explicit so that simp can cancel the equivalence with its inverse.
theorem separableClosureCompletionEquiv_apply
    (x : Completion (separableClosure K (SpectralAlgClosure K))) :
    separableClosureCompletionEquiv K x =
      (separableClosure K (SpectralAlgClosure K)).completionEmbedding x := (rfl)

@[simp]
theorem separableClosureCompletionEquiv_coe
    (x : separableClosure K (SpectralAlgClosure K)) :
    separableClosureCompletionEquiv K x = ((x : SpectralAlgClosure K) : CompletedAlgClosure K) := by
  rw [separableClosureCompletionEquiv_apply, _root_.IntermediateField.completionEmbedding_coe]

/-- The comparison on fields preserves distances. -/
theorem isometry_separableClosureCompletionEquiv :
    Isometry (separableClosureCompletionEquiv K) :=
  (separableClosure K (SpectralAlgClosure K)).isometry_completionEmbedding

@[simp]
theorem separableClosureCompletionEquiv_symm_coe
    (x : separableClosure K (SpectralAlgClosure K)) :
    (separableClosureCompletionEquiv K).symm ((x : SpectralAlgClosure K) : CompletedAlgClosure K) =
      (x : Completion _) := by
  rw [AlgEquiv.symm_apply_eq, separableClosureCompletionEquiv_coe]

end CompletedAlgClosure

end TauCeti
