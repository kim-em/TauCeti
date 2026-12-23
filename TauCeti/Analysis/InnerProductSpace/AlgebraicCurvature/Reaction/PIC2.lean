/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Isotropic.ZeroExtension
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
import scripts.DocRoles

set_option doc.verso true

/-!
# PIC preservation by the reaction ODE gives PIC2 preservation

Let $`V` be a finite-dimensional real inner product space of dimension at least four and $`U` one of
dimension at least two. The reaction $`Q` commutes with zero extension from $`V` to $`V \times U`
({name}`TauCeti.FourTensor.reactionTensor_compContinuousLinearMap_fstL`), and PIC2 on $`V` is
nonnegative isotropic curvature of the zero extension
({name}`TauCeti.FourTensor.isPICFourFrame_compContinuousLinearMap_fstL_iff`). So invariance of
nonnegative isotropic curvature under the ODE $`R' = Q(R)` on $`V \times U` gives invariance of PIC2
on $`V`.

## Main results

* {forward}`TauCeti.FourTensor.isReactionInvariant_isPIC2FourFrame_of_isReactionInvariant_isPICFourFrame`:
  PIC preservation by the reaction ODE gives PIC2 preservation.

## References

* S. Brendle and R. Schoen, _Manifolds with 1/4-pinched curvature are space forms_,
  J. Amer. Math. Soc. 22 (2009), 287–307, Proposition 21.
-/

public section

open Set

noncomputable section

namespace TauCeti.FourTensor

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- *PIC preservation gives PIC2 preservation.* The reaction $`Q` commutes with zero extension, so
if the algebraic curvature tensors with nonnegative isotropic curvature on $`V \times U` are
invariant under $`R' = Q(R)`, for {lean}`U` of dimension at least two, then so are the algebraic
curvature tensors satisfying PIC2 on {lean}`V`, in dimension at least four. -/
theorem isReactionInvariant_isPIC2FourFrame_of_isReactionInvariant_isPICFourFrame
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] (hn : 4 ≤ Module.finrank ℝ V)
    (hU : 2 ≤ Module.finrank ℝ U)
    (h : IsReactionInvariant
      {q : FourTensor (WithLp 2 (V × U)) | IsAlgebraicCurvature q ∧ IsPICFourFrame q}) :
    IsReactionInvariant {r : FourTensor V | IsAlgebraicCurvature r ∧ IsPIC2FourFrame r} := by
  refine isReactionInvariant_iff.2 fun R a b hR hR' ha ↦ ?_
  set L : FourTensor V →L[ℝ] FourTensor (WithLp 2 (V × U)) :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ WithLp.fstL 2 ℝ V U
  have hL (r : FourTensor V) : L r = r.compContinuousLinearMap fun _ ↦ WithLp.fstL 2 ℝ V U :=
    ContinuousMultilinearMap.compContinuousLinearMapL_apply _ r
  -- The zero extension of a solution is a solution on `V × U`.
  have hmaps := h.mapsTo (R := fun t ↦ L (R t)) (L.continuous.comp_continuousOn hR)
    (fun t ht ↦ by
      have := L.hasFDerivAt.comp_hasDerivWithinAt t (hR' t ht)
      rwa [hL, ← reactionTensor_compContinuousLinearMap_fstL, ← hL] at this)
    ⟨hL _ ▸ ha.1.compContinuousLinearMap _,
      hL _ ▸ (isPICFourFrame_compContinuousLinearMap_fstL_iff ha.1 hn hU).2 ha.2⟩
  have halg := isReactionInvariant_algebraicCurvatureSubmodule.mapsTo hR hR'
    (mem_algebraicCurvatureSubmodule.2 ha.1)
  exact fun t ht ↦ ⟨mem_algebraicCurvatureSubmodule.1 (halg ht),
    isPIC2FourFrame_of_isPICFourFrame_compContinuousLinearMap_fstL hU (hL _ ▸ (hmaps ht).2)⟩

end TauCeti.FourTensor
