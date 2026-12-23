/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Frechet
public import TauCeti.Analysis.Distribution.TestFunction.Separable
public import TauCeti.Analysis.LocallyConvex.WeightedSynthesis
import scripts.DocRoles

set_option doc.verso true

/-!
# A separable Banach space of functions supported in a compact set

Transversality arguments perturb geometric data (Hamiltonian terms, almost complex structures) along
a separable Banach space of smooth directions, so that the Sard–Smale theorem applies while every
perturbation stays smooth. This file constructs such a space for the $`C^n` functions supported in a
fixed compact set $`K`, $`n = \infty` included, with values in a separable Banach space.

The space $`\mathcal{D}^n_K(E, F)` is a separable Fréchet space
({name}`ContDiffMapSupportedIn.instCompleteSpace`,
{name}`ContDiffMapSupportedIn.instSecondCountableTopology`), so it has a dense sequence $`e \nu`
({name}`TopologicalSpace.denseSeq`). The weighted synthesis of
{module}`TauCeti.Analysis.LocallyConvex.WeightedSynthesis`, with the testing elements $`e \nu` and
the bounds $`N_m(e \nu)` given by the defining seminorms of $`\mathcal{D}^n_K(E, F)`, then produces
the separable Banach space {forward}`TauCeti.SupportedInCarrier` applied to $`E`, $`F`, $`n` and
$`K`, in the manner of Floer's space $`C_{\varepsilon}`. It comes with a continuous injective linear
map into $`\mathcal{D}^n_K(E, F)` ({forward}`TauCeti.supportedInCarrierMap_injective`) with dense
range ({forward}`TauCeti.denseRange_supportedInCarrierMap`), and each seminorm $`N_m` is bounded on
it by a multiple of the norm ({forward}`TauCeti.exists_seminorm_supportedInCarrierMap_le`). So the
elements of the carrier are honest $`C^n` functions supported in $`K`, every $`C^m` norm with
$`m \le n` is controlled by the Banach norm, and every continuous linear functional on
$`\mathcal{D}^n_K(E, F)` that vanishes on the carrier vanishes identically.

## Main definitions

* {forward}`TauCeti.SupportedInCarrier` applied to $`E`, $`F`, $`n` and $`K`: the separable Banach
  carrier of $`C^n` functions supported in $`K`.
* {forward}`TauCeti.supportedInCarrierMap` applied to $`E`, $`F`, $`n` and $`K`: its continuous
  injective linear map into $`\mathcal{D}^n_K(E, F)`.

## Main results

* {forward}`TauCeti.supportedInCarrierMap_injective`,
  {forward}`TauCeti.denseRange_supportedInCarrierMap`: the map into $`\mathcal{D}^n_K(E, F)` is
  injective with dense range.
* {forward}`TauCeti.exists_supportedInCarrierMap_eq_denseSeq`: every term of the dense sequence
  {name}`TopologicalSpace.denseSeq` of $`\mathcal{D}^n_K(E, F)`, on which the carrier is built,
  lies in its range.
* {forward}`TauCeti.exists_seminorm_supportedInCarrierMap_le`: every defining seminorm of
  $`\mathcal{D}^n_K(E, F)` is bounded on the carrier.

## References

* A. Floer, _The unregularized gradient flow of the symplectic action_, Comm. Pure Appl. Math. 41
  (1988), 775–813, Section 5 (the space $`C_{\varepsilon}` of smooth perturbations).
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.2.
-/

public section

open TopologicalSpace
open scoped Distributions NNReal

namespace TauCeti

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F] (n : ℕ∞) (K : Compacts E)

/-- *The separable Banach carrier of $`C^n` functions supported in {lean}`K`.* It is the synthesis
carrier ({name}`TauCeti.SynthesisCarrier`) of a dense sequence of $`\mathcal{D}^n_K(E, F)`, weighted
by the values of the defining seminorms $`N_m` on it. -/
def SupportedInCarrier : Type :=
  SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K) fun m ν ↦
    Real.le_coe_toNNReal (ContDiffMapSupportedIn.seminorm ℝ E F n K m (denseSeq _ ν))

noncomputable instance : NormedAddCommGroup (SupportedInCarrier E F n K) :=
  inferInstanceAs <| NormedAddCommGroup <|
    SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K) fun m ν ↦
      Real.le_coe_toNNReal (ContDiffMapSupportedIn.seminorm ℝ E F n K m (denseSeq _ ν))

noncomputable instance : NormedSpace ℝ (SupportedInCarrier E F n K) :=
  inferInstanceAs <| NormedSpace ℝ <|
    SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K) fun m ν ↦
      Real.le_coe_toNNReal (ContDiffMapSupportedIn.seminorm ℝ E F n K m (denseSeq _ ν))

instance : CompleteSpace (SupportedInCarrier E F n K) :=
  inferInstanceAs <| CompleteSpace <|
    SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K) fun m ν ↦
      Real.le_coe_toNNReal (ContDiffMapSupportedIn.seminorm ℝ E F n K m (denseSeq _ ν))

instance : SeparableSpace (SupportedInCarrier E F n K) :=
  inferInstanceAs <| SeparableSpace <|
    SynthesisCarrier (ContDiffMapSupportedIn.withSeminorms ℝ E F n K) fun m ν ↦
      Real.le_coe_toNNReal (ContDiffMapSupportedIn.seminorm ℝ E F n K m (denseSeq _ ν))

/-- The continuous injective linear map from the carrier {lean}`TauCeti.SupportedInCarrier E F n K`
into $`\mathcal{D}^n_K(E, F)`. -/
noncomputable def supportedInCarrierMap : SupportedInCarrier E F n K →L[ℝ] 𝓓^{n}_{K}(E, F) :=
  synthesisCarrierMap (ContDiffMapSupportedIn.withSeminorms ℝ E F n K) fun m ν ↦
    Real.le_coe_toNNReal (ContDiffMapSupportedIn.seminorm ℝ E F n K m (denseSeq _ ν))

/-- The carrier maps injectively into $`\mathcal{D}^n_K(E, F)`. -/
theorem supportedInCarrierMap_injective : Function.Injective (supportedInCarrierMap E F n K) :=
  synthesisCarrierMap_injective _ _

/-- The carrier is dense in $`\mathcal{D}^n_K(E, F)`. -/
theorem denseRange_supportedInCarrierMap : DenseRange (supportedInCarrierMap E F n K) :=
  denseRange_synthesisCarrierMap _ _ ((denseRange_denseSeq _).mono Submodule.subset_span)

/-- Every term of the dense sequence of $`\mathcal{D}^n_K(E, F)` on which the carrier is built lies
in its range. -/
theorem exists_supportedInCarrierMap_eq_denseSeq (ν : ℕ) :
    ∃ x, supportedInCarrierMap E F n K x = denseSeq 𝓓^{n}_{K}(E, F) ν :=
  exists_synthesisCarrierMap_eq _ _ ν

/-- Each defining seminorm $`N_m` of $`\mathcal{D}^n_K(E, F)` is bounded on the carrier by a
multiple of its norm. -/
theorem exists_seminorm_supportedInCarrierMap_le (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x : SupportedInCarrier E F n K,
      ContDiffMapSupportedIn.seminorm ℝ E F n K m (supportedInCarrierMap E F n K x) ≤ C * ‖x‖ :=
  ⟨_, seminorm_synthesisCarrierMap_le _ _ m⟩

end TauCeti
