/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Field.NormalizedTrace.Basic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized trace on the completed cyclotomic tower

The normalized trace on $`\mathbb{Q}_p(\mu_{p^{\infty}})` extends uniquely to a continuous
$`\mathbb{Q}_p`-linear retraction from its uniform completion to $`\mathbb{Q}_p`. Its norm is at
most $`p`, including at $`p = 2`. Its invariance under completed cyclotomic Galois automorphisms is
developed in {module -checked}`TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Galois`.
The retraction splits the completed tower as $`\mathbb{Q}_p \times \ker R_0`.

The trace-zero projection is the second coordinate of
{forward (full := TauCeti.cyclotomicCompletionNormalizedTraceEquiv)}`cyclotomicCompletionNormalizedTraceEquiv`,
with formula
{forward (full := TauCeti.cyclotomicCompletionNormalizedTraceEquiv_snd)}`cyclotomicCompletionNormalizedTraceEquiv_snd`.
The algebraic trace-zero elements are dense in the completed trace kernel
({forward (full := TauCeti.denseRange_cyclotomicNormalizedTraceKerToCompletion)}`denseRange_cyclotomicNormalizedTraceKerToCompletion`),
with inclusion bundled as
{forward (full := TauCeti.cyclotomicNormalizedTraceKerToCompletion)}`cyclotomicNormalizedTraceKerToCompletion`.
This permits extending bounded operators from the algebraic trace-zero tower to the completed
kernel, with values in a complete separated codomain.

The carrier is Mathlib's uniform completion of the full cyclotomic tower, retaining its finite
torsion Galois action. Its identification with the closure in $`\mathbb{C}_p` is an instance of
{name (scope := "TauCeti.Analysis.Normed.Field.Completion")}`IntermediateField.completionEmbedding`,
in {module -checked}`TauCeti.Analysis.Normed.Field.Completion`.

## References

* J. Tate, _p-divisible groups_, Proceedings of a Conference on Local Fields (1967), §3.1.
* O. Brinon and B. Conrad, _CMI summer school notes on p-adic Hodge theory_, §14.1,
  the discussion following Lemma 14.1.4 for completion and splitting, and the proof of
  Proposition 14.1.7 for kernel density.

The algebraic trace bound is {name}`PadicAlgCl.norm_normalizedTrace_le`.
-/

public section

open UniformSpace Completion Algebra

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "F" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)
local notation "Fhat" => Completion F

/-- Tate's normalized trace $`R_0 : \widehat{\mathbb{Q}_p(\mu_{p^\infty})} \to \mathbb{Q}_p`. -/
noncomputable def cyclotomicCompletionNormalizedTrace : Fhat →L[ℚ_[p]] ℚ_[p] :=
  normalizedTraceCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p)

/-- On the algebraic tower, the completed trace is the field-theoretic normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTrace_coe (x : F) :
    cyclotomicCompletionNormalizedTrace p (x : Fhat) = normalizedTrace ℚ_[p] F x := by
  simp [cyclotomicCompletionNormalizedTrace]

/-- A continuous map agreeing with the algebraic trace is Tate's completed trace. -/
theorem eq_cyclotomicCompletionNormalizedTrace_of_continuous {f : Fhat → ℚ_[p]}
    (hf : Continuous f) (hf_coe : ∀ x : F, f x = normalizedTrace ℚ_[p] F x) :
    f = ⇑(cyclotomicCompletionNormalizedTrace p) :=
  eq_normalizedTraceCompletion_of_continuous ℚ_[p] F p
    (norm_normalizedTrace_cyclotomicTower_le p) hf hf_coe

/-- The operator norm of $`R_0` is at most {lean}`p`. -/
theorem norm_cyclotomicCompletionNormalizedTrace_le :
    ‖cyclotomicCompletionNormalizedTrace p‖ ≤ p :=
  norm_normalizedTraceCompletion_le ℚ_[p] F p
    (norm_normalizedTrace_cyclotomicTower_le p)

/-- The completed trace fixes the scalar field. -/
@[simp]
theorem cyclotomicCompletionNormalizedTrace_algebraMap (a : ℚ_[p]) :
    cyclotomicCompletionNormalizedTrace p (algebraMap ℚ_[p] Fhat a) = a :=
  normalizedTraceCompletion_algebraMap ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) a

/-- The continuous splitting of the completed tower into constants and trace-zero elements. -/
noncomputable def cyclotomicCompletionNormalizedTraceEquiv :
    Fhat ≃L[ℚ_[p]] ℚ_[p] × (cyclotomicCompletionNormalizedTrace p).ker :=
  normalizedTraceCompletionEquiv ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p)

/-- The scalar coordinate of the splitting is the completed normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_fst (x : Fhat) :
    (cyclotomicCompletionNormalizedTraceEquiv p x).1 = cyclotomicCompletionNormalizedTrace p x :=
  normalizedTraceCompletionEquiv_fst ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) x

/-- The kernel coordinate subtracts the scalar inclusion of the completed normalized trace. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_snd (x : Fhat) :
    ((cyclotomicCompletionNormalizedTraceEquiv p x).2 : Fhat) =
      x - algebraMap ℚ_[p] Fhat (cyclotomicCompletionNormalizedTrace p x) :=
  normalizedTraceCompletionEquiv_snd ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) x

/-- The inverse splitting adds the scalar and trace-zero components. -/
@[simp]
theorem cyclotomicCompletionNormalizedTraceEquiv_symm_apply
    (x : ℚ_[p] × (cyclotomicCompletionNormalizedTrace p).ker) :
    (cyclotomicCompletionNormalizedTraceEquiv p).symm x = algebraMap ℚ_[p] Fhat x.1 + x.2 :=
  normalizedTraceCompletionEquiv_symm_apply ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) x

/-- The isometric inclusion of the algebraic trace-zero tower in the completed kernel. -/
noncomputable def cyclotomicNormalizedTraceKerToCompletion :
    (normalizedTrace ℚ_[p] F).ker →ₗᵢ[ℚ_[p]] (cyclotomicCompletionNormalizedTrace p).ker :=
  normalizedTraceKerToCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p)

/-- On underlying vectors the trace-kernel inclusion is the completion coercion. -/
@[simp]
theorem coe_cyclotomicNormalizedTraceKerToCompletion (x : (normalizedTrace ℚ_[p] F).ker) :
    (cyclotomicNormalizedTraceKerToCompletion p x : Fhat) = (x : F) :=
  coe_normalizedTraceKerToCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p) x

/-- Algebraic trace-zero elements are dense in the completed trace-zero summand. -/
theorem denseRange_cyclotomicNormalizedTraceKerToCompletion :
    DenseRange (cyclotomicNormalizedTraceKerToCompletion p) :=
  denseRange_normalizedTraceKerToCompletion ℚ_[p] F p (norm_normalizedTrace_cyclotomicTower_le p)

end TauCeti
