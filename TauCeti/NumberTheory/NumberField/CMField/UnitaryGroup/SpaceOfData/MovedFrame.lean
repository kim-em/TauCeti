/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace

set_option doc.verso true

/-!
# Moving the frame of a theta functional

When the adelic frame of a hermitian space is multiplied on the right by $`g`, its rational
vectors move by $`g^{-1}`. Precomposing a theta functional with the Weil operator for $`g` gives a
normalized theta functional for the new frame for any right-invariant probability measure.

## Attribution

Compare the source's composition lemma for theta functionals, New.Space.IsThetaFunctional.comp, in
[src/Lib/Weil/Construction/AdelicRepresentation.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/Construction/AdelicRepresentation.lean)
and the source's theta-moving lemma, [New.Space.theta\_move][CanonicalTheta-170], in
[src/Lib/Weil/Construction/CanonicalTheta.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/Construction/CanonicalTheta.lean)
of https://github.com/leanprover-community/riemann-hypothesis (commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, from https://github.com/lsernau/grh-lean at
[72fead1](https://github.com/lsernau/grh-lean/commit/72fead1)). The proof here was derived
independently by applying
{name (full := TauCeti.ReproducingModel.IsThetaFunctional.transport)}`ReproducingModel.IsThetaFunctional.transport`
to the frame coordinates.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[CanonicalTheta-170]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/CanonicalTheta.lean#L170
-/

public section

open NumberField
open MeasureTheory MulOpposite
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- Moving a frame by {lean}`g` transports a theta functional by precomposition with $`\omega(g)`.
-/
theorem isThetaFunctional_comp_dataWeilRep (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional V.rationalVectors ν θ) (g : adelicUnitaryGroup E s)
    (ν' : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (op g • V).rationalVectors.range)) [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant] :
    IsThetaFunctional (op g • V).rationalVectors ν' (θ ∘L W.dataWeilRep s h₄ h₇ g) := by
  refine hθ.transport (σ := RingHom.id ℂ) (T := W.dataWeilRep s h₄ h₇ g)
    (a := DistribSMul.toAddMonoidHom _ g) (W.isSelfDualLattice_rationalVectors V) ν'
    ?_ ?_ ?_ ?_ ?_ (fun _ ↦ rfl)
  · -- The additive homomorphism for the action coerces to the function x ↦ g • x.
    rw [funext (DistribSMul.toAddMonoidHom_apply _ g)]
    exact (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨g⁻¹ • x, congrArg QuotientAddGroup.mk (smul_inv_smul g x)⟩
  · -- A rational vector has the same label in both frames.
    intro γ
    refine ⟨γ, ?_⟩
    simp only [DistribSMul.toAddMonoidHom_apply,
      FramedHermitianSpace.rationalVectors_eq_frameCoords_symm,
      FramedHermitianSpace.frameCoords_smul_symm_apply, unop_op, smul_inv_smul]
  · rw [← W.dataHeisenbergRep_eq s]
    exact W.dataWeilRep_dataHeisenbergRep h₄ h₇ g
  · rw [innerSL_dataWeilRep, innerSL_vacuum, vacuum_apply_zero]

end TauCeti.WeilData
