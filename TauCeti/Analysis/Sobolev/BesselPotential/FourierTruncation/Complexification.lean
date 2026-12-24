/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier truncations of fields with complexified values

For fields $`u \in H^s(E; X_{\mathbb{C}})` with values in
$`X_{\mathbb{C}} = \operatorname{WithLp}(2, \operatorname{Complexification}(X))`, the Fourier
truncations $`P_N` and the truncated Laplacian $`\Delta_N` commute with the conjugation
{name}`BesselPotentialSpace.complexConjCLM`
({forward}`BesselPotentialSpace.truncationCLM_complexConjCLM`,
{forward}`BesselPotentialSpace.laplacianTruncationCLM_complexConjCLM`), since their symbols are real
and even. Hence they commute with the real part {name}`BesselPotentialSpace.complexRealPartCLM`
({forward}`BesselPotentialSpace.truncationCLM_complexRealPartCLM`,
{forward}`BesselPotentialSpace.laplacianTruncationCLM_complexRealPartCLM`), and they send real
fields to real fields.
-/

public section

noncomputable section

open scoped BesselPotentialSpace

namespace BesselPotentialSpace

open TauCeti (Complexification)

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {r s : ℝ}

local notation "X_ℂ" => WithLp 2 (Complexification X)

theorem truncationCLM_complexConjCLM (N : ℝ) (u : H^{s}(E, X_ℂ)) :
    truncationCLM N r s (complexConjCLM X s u) = complexConjCLM X r (truncationCLM N r s u) := by
  rw [complexConjCLM_apply, complexConjCLM_apply]
  exact truncationCLM_conjPostcomp N _ u

theorem laplacianTruncationCLM_complexConjCLM (N : ℝ) (u : H^{s}(E, X_ℂ)) :
    laplacianTruncationCLM N s (complexConjCLM X s u) =
      complexConjCLM X s (laplacianTruncationCLM N s u) := by
  rw [complexConjCLM_apply, complexConjCLM_apply]
  exact laplacianTruncationCLM_conjPostcomp N _ u

theorem truncationCLM_complexRealPartCLM (N : ℝ) (u : H^{s}(E, X_ℂ)) :
    truncationCLM N r s (complexRealPartCLM X s u) =
      complexRealPartCLM X r (truncationCLM N r s u) :=
  map_complexRealPartCLM (truncationCLM_complexConjCLM N) u

theorem laplacianTruncationCLM_complexRealPartCLM (N : ℝ) (u : H^{s}(E, X_ℂ)) :
    laplacianTruncationCLM N s (complexRealPartCLM X s u) =
      complexRealPartCLM X s (laplacianTruncationCLM N s u) :=
  map_complexRealPartCLM (laplacianTruncationCLM_complexConjCLM N) u

end BesselPotentialSpace
