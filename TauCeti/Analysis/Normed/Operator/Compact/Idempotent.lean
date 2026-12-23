/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import scripts.DocRoles

set_option doc.verso true

/-!
# Noncompact idempotent operators on Hilbert spaces

On a separable Hilbert space $`H` over $`\Bbbk` ({lean}`ℝ` or {lean}`ℂ`), every noncompact
continuous idempotent operator $`p \colon H \to H` ($`p \cdot p = p`) dominates the identity via
a linear isometry $`v \colon H \to H` taking values in the range of $`p`, so that $`p \cdot v = v`
and $`v^* \cdot p \cdot v = 1`.

In particular, any two-sided ideal of the algebra of continuous linear operators on $`H` containing
a noncompact idempotent operator contains $`1` and therefore equals $`\top`.

## Main results

* {forward}`IsIdempotentElem.exists_linearIsometry_mul_eq_and_star_mul_mul_eq_one`: on a
  separable Hilbert space, every noncompact idempotent operator $`p` admits a linear isometry
  $`v \colon H \to H` satisfying $`p \cdot v = v` and $`v^* \cdot p \cdot v = 1`.

## References

* J. W. Calkin, *Two-sided ideals and congruences in the ring of bounded operators in Hilbert
  space*, Annals of Mathematics 42 (1941), 839–873, §1.
* G. J. Murphy, _C\*-Algebras and Operator Theory_, Academic Press (1990), Theorem 2.4.9.
-/

public noncomputable section

open TopologicalSpace

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- On a separable Hilbert space, every noncompact idempotent operator {lean}`p` admits a linear
isometry $`v` : {lean}`H →ₗᵢ[𝕜] H` satisfying $`p \cdot v = v` and
{forward_lean}`star v * p * v = 1`. -/
theorem IsIdempotentElem.exists_linearIsometry_mul_eq_and_star_mul_mul_eq_one [SeparableSpace H]
    {p : H →L[𝕜] H} (hp : IsIdempotentElem p) (hnc : ¬ IsCompactOperator p) :
    ∃ v : H →ₗᵢ[𝕜] H,
      p * v.toContinuousLinearMap = v.toContinuousLinearMap ∧
        Star.star v.toContinuousLinearMap * p * v.toContinuousLinearMap = 1 := by
  have : CompleteSpace p.range := ContinuousLinearMap.IsIdempotentElem.completeSpace_range hp
  have hinf : ¬ FiniteDimensional 𝕜 p.range := fun _ ↦
    hnc (LinearMap.HasFiniteRange.isCompactOperator Submodule.FG.of_finite)
  obtain ⟨e⟩ := TauCeti.nonempty_linearIsometryEquiv_of_separableSpace_of_not_finiteDimensional
    (𝕜 := 𝕜) (E := H) (F := p.range) (fun _ ↦ hinf inferInstance) hinf
  let v : H →ₗᵢ[𝕜] H := p.range.subtypeₗᵢ.comp e.toLinearIsometry
  have hpv : p * v.toContinuousLinearMap = v.toContinuousLinearMap := by
    ext x
    simp [v, ContinuousLinearMap.IsIdempotentElem.apply_coe_range hp]
  refine ⟨v, hpv, ?_⟩
  rw [mul_assoc, hpv, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    v.adjoint_comp_self]

end
