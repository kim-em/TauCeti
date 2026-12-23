/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isometric invariance of the Hilbert–Schmidt energy and norm

Composing a bounded operator $`T` on the left with a norm-preserving map $`U` does not change any of
its columns' norms $`\|T b_i\|`, so it preserves the Hilbert–Schmidt energy
$`E_b(T) = \sum_i \|T b_i\|_e^2` exactly. Dually, composing on the right with a _coisometry_ $`V`, a
map whose adjoint $`V^\dagger` preserves norms, preserves the energy: passing to adjoints turns
$`T V` into $`V^\dagger T^\dagger`, and the energy is invariant under adjoints. Together these give
the two-sided invariance $`\|U T V\|_{HS} = \|T\|_{HS}`. Unitary operators are both isometries and
coisometries, so in particular the Hilbert–Schmidt norm is invariant under unitary conjugation.

All statements are equalities in $`\mathbb{R}\ge0\infty` or of real Hilbert–Schmidt norms, and hold
for operators of infinite energy as well; no finiteness hypothesis is needed.

## Main results

* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp`: $`E_b(U T) = E_b(T)` when $`U`
  preserves norms.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_comp_coisometry`: $`E_b(T V) = E_c(T)` when
  $`V^\dagger` preserves norms.
* {forward}`ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp_coisometry`:
  $`E_b(U T V) = E_c(T)`.
* {forward}`ContinuousLinearMap.hilbertSchmidtNorm_comp_starProjection`:
  $`\|T \circ pr_U\|_{HS} = \|T \circ \iota_U\|_{HS}` for the orthogonal projection $`pr_U` onto a
  complete subspace $`U` and its inclusion $`\iota_U`.
* {forward}`ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp`,
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_comp_coisometry` and
  {forward}`ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp_coisometry`: the corresponding
  identities $`\|U T\|_{HS} = \|T\|_{HS}`, $`\|T V\|_{HS} = \|T\|_{HS}` and
  $`\|U T V\|_{HS} = \|T\|_{HS}`.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, revised
  edition, Academic Press, 1980, Section VI.6.
* B. Simon, _Trace Ideals and Their Applications_, second edition, Mathematical Surveys and
  Monographs 120, American Mathematical Society, 2005, Section 2.
-/

public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F G H ι ι' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- *Left isometric invariance of the energy.* If {lean}`U` preserves norms, then
$`E_b(U T) = E_b(T)`.
-/
theorem hilbertSchmidtEnergy_isometry_comp (U : F →L[𝕜] G) (hU : ∀ x, ‖U x‖ = ‖x‖)
    (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    (U ∘L T).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b := by
  simp [hilbertSchmidtEnergy_def, ← ofReal_norm, hU]

variable [CompleteSpace E] [CompleteSpace F]

omit [CompleteSpace F] in
/-- *Left isometric invariance of the Hilbert–Schmidt norm.* If {lean}`U` preserves norms, then
$`\|U T\|_{HS} = \|T\|_{HS}`. -/
theorem hilbertSchmidtNorm_isometry_comp (U : F →L[𝕜] G) (hU : ∀ x, ‖U x‖ = ‖x‖)
    (T : E →L[𝕜] F) :
    (U ∘L T).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_isometry_comp U hU]

/-- *Right coisometric invariance of the energy.* If the adjoint of {lean}`V` preserves norms, then
$`E_b(T V) = E_c(T)`, where {lean}`b` and {lean}`c` are Hilbert bases of the sources of {lean}`V`
and {lean}`T`. -/
theorem hilbertSchmidtEnergy_comp_coisometry (T : F →L[𝕜] G) (V : E →L[𝕜] F)
    (hV : ∀ x, ‖adjoint V x‖ = ‖x‖) (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis ι' 𝕜 F) :
    (T ∘L V).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy c := by
  -- Adjoints need a complete target, so first embed `G` into its completion.
  rw [← hilbertSchmidtEnergy_toComplL_comp (T ∘L V) b, ← hilbertSchmidtEnergy_toComplL_comp T c,
    ← comp_assoc]
  obtain ⟨w, d, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion G)
  rw [← hilbertSchmidtEnergy_adjoint _ b d, ← hilbertSchmidtEnergy_adjoint _ c d, adjoint_comp,
    hilbertSchmidtEnergy_isometry_comp _ hV]

/-- *Right coisometric invariance of the Hilbert–Schmidt norm.* If the adjoint of {lean}`V`
preserves norms, then $`\|T V\|_{HS} = \|T\|_{HS}`. -/
theorem hilbertSchmidtNorm_comp_coisometry (T : F →L[𝕜] G) (V : E →L[𝕜] F)
    (hV : ∀ x, ‖adjoint V x‖ = ‖x‖) :
    (T ∘L V).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtNorm_eq_sqrt _ c,
    hilbertSchmidtEnergy_comp_coisometry T V hV b c]

omit [CompleteSpace F] in
/-- *Compression to a subspace.* For a complete subspace {lean}`U` of the source, composing with the
orthogonal projection onto {lean}`U` gives the Hilbert–Schmidt norm of the restriction of {lean}`T`
to {lean}`U`: $`\|T \circ pr_U\|_{HS} = \|T \circ \iota_U\|_{HS}`. -/
theorem hilbertSchmidtNorm_comp_starProjection (T : E →L[𝕜] F) (U : Submodule 𝕜 E)
    [CompleteSpace U] :
    (T ∘L U.starProjection).hilbertSchmidtNorm = (T ∘L U.subtypeL).hilbertSchmidtNorm := by
  -- `pr_U = ι_U ∘ π_U`, and the adjoint of `π_U` is `ι_U`, which preserves norms.
  rw [Submodule.starProjection, ← comp_assoc]
  exact hilbertSchmidtNorm_comp_coisometry _ _ fun x ↦ by
    simp [Submodule.adjoint_orthogonalProjectionOnto]

/-- *Two-sided isometric invariance of the energy.* If {lean}`U` and the adjoint of {lean}`V`
preserve norms, then $`E_b(U T V) = E_c(T)`. -/
theorem hilbertSchmidtEnergy_isometry_comp_coisometry (U : G →L[𝕜] H) (hU : ∀ x, ‖U x‖ = ‖x‖)
    (T : F →L[𝕜] G) (V : E →L[𝕜] F) (hV : ∀ x, ‖adjoint V x‖ = ‖x‖) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis ι' 𝕜 F) :
    (U ∘L T ∘L V).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy c := by
  rw [hilbertSchmidtEnergy_isometry_comp U hU, hilbertSchmidtEnergy_comp_coisometry T V hV b c]

/-- *Two-sided isometric invariance of the Hilbert–Schmidt norm.* If {lean}`U` and the adjoint of
{lean}`V` preserve norms, then $`\|U T V\|_{HS} = \|T\|_{HS}`. In particular the Hilbert–Schmidt
norm is invariant under conjugation by unitaries. -/
theorem hilbertSchmidtNorm_isometry_comp_coisometry (U : G →L[𝕜] H)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (T : F →L[𝕜] G) (V : E →L[𝕜] F) (hV : ∀ x, ‖adjoint V x‖ = ‖x‖) :
    (U ∘L T ∘L V).hilbertSchmidtNorm = T.hilbertSchmidtNorm := by
  rw [hilbertSchmidtNorm_isometry_comp U hU, hilbertSchmidtNorm_comp_coisometry T V hV]

end ContinuousLinearMap
