/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Huber.ClosedSubmodule
import Mathlib.RingTheory.Flat.Tensor
import scripts.DocRoles

set_option doc.verso true

/-!
# $`A\langle T_1, \ldots, T_k\rangle` is faithfully flat over a complete noetherian Tate ring

Wedhorn's Lemma 8.31(1): for a complete noetherian Tate ring $`A`, the ring of restricted power
series $`A\langle T_1, \ldots, T_k\rangle` is faithfully flat over $`A`.

Flatness is Remark 8.29 applied to the ideals of $`A`: for an ideal $`I`, the comparison maps
identify $`I \otimes_{A} A\langle T\rangle \to A \otimes_{A} A\langle T\rangle` with the
coefficientwise inclusion $`I\langle T\rangle \to A\langle T\rangle`, which is injective, and
Mathlib's {name}`Module.Flat.iff_rTensor_injective` asks for nothing more. Faithfulness is the prime
$`\{\sum a_\nu T^\nu \mid a_0 \in \mathfrak{p}\}` Wedhorn writes down: the constant coefficient is a
ring homomorphism $`A\langle T\rangle \to A` retracting $`A \to A\langle T\rangle`, so every prime
of $`A` is the contraction of a prime of $`A\langle T\rangle`, and
{name}`Module.FaithfullyFlat.of_comap_surjective` concludes.

## Main results

* {forward}`TauCeti.Huber.flat_restrictedMvPowerSeriesSubring`: $`A\langle T_1, \ldots, T_k\rangle`
  is flat over $`A`.
* {forward}`TauCeti.Huber.faithfullyFlat_restrictedMvPowerSeriesSubring`: it is faithfully flat.

## Implementation notes

For an ideal $`I` of $`A`, Remark 8.29
({name (full := TauCeti.Huber.restrictedMvPowerSeriesBaseChange_bijective)}`restrictedMvPowerSeriesBaseChange_bijective`)
is applied to $`I` with its subspace topology: $`I` is closed
({name (full := TauCeti.Huber.isClosed_of_isNoetherian)}`isClosed_of_isNoetherian`), hence complete,
hence carries the module topology
({name (full := TauCeti.Huber.IsTateRing.isModuleTopology)}`IsTateRing.isModuleTopology`).
Faithfulness goes through {name}`Module.FaithfullyFlat.of_comap_surjective`, with the constant
coefficient {name}`MvPowerSeries.constantCoeff` composed with
{forward}`TauCeti.Huber.restrictedMvPowerSeriesSubringVal` as the ring homomorphism whose
{name}`PrimeSpectrum.comap` sections
$`\operatorname{Spec} (A\langle T\rangle) \to \operatorname{Spec} A`.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Lemma 8.31.
-/

open Filter Topology
open scoped Uniformity

public section

namespace TauCeti.Huber

variable {k : ℕ} {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [(𝓤 A).IsCountablyGenerated] [T0Space A] [NonarchimedeanRing A] [IsTateRing A]
  [IsNoetherianRing A]

/-- *$`A\langle T_1, \ldots, T_k\rangle` is flat over a complete noetherian Tate ring* (Wedhorn,
Lemma 8.31(1)). -/
theorem flat_restrictedMvPowerSeriesSubring :
    Module.Flat A (restrictedMvPowerSeriesSubring k A) := by
  rw [Module.Flat.iff_rTensor_injective]
  intro I _
  -- An ideal of a noetherian complete Tate ring is closed, so with its subspace topology it is a
  -- finite complete metrisable module, hence carries the module topology and Remark 8.29 applies.
  have : CompleteSpace I := (isClosed_of_isNoetherian I).completeSpace_coe
  have : Module.Finite A I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  have : IsModuleTopology A I := IsTateRing.isModuleTopology
  have hι : ContinuousAt (I.subtype : I → A) 0 := continuous_subtypeVal.continuousAt
  intro x y hxy
  apply (restrictedMvPowerSeriesBaseChange_bijective (k := k) (A := A) (M := I)).injective
  apply restrictedMvPowerSeriesSubmoduleMap_injective (k := k) I.subtype hι I.injective_subtype
  rw [restrictedMvPowerSeriesSubmoduleMap_baseChange,
    restrictedMvPowerSeriesSubmoduleMap_baseChange]
  exact congrArg _ hxy

/-- *$`A\langle T_1, \ldots, T_k\rangle` is faithfully flat over a complete noetherian Tate ring*
(Wedhorn, Lemma 8.31(1)). -/
theorem faithfullyFlat_restrictedMvPowerSeriesSubring :
    Module.FaithfullyFlat A (restrictedMvPowerSeriesSubring k A) := by
  have := flat_restrictedMvPowerSeriesSubring (k := k) (A := A)
  -- The constant coefficient retracts `algebraMap`, so `comap` along it sections `Spec`.
  set c : restrictedMvPowerSeriesSubring k A →+* A :=
    (MvPowerSeries.constantCoeff (σ := Fin k) (R := A)).comp
      restrictedMvPowerSeriesSubringVal.toRingHom with hc
  have hsect : c.comp (algebraMap A (restrictedMvPowerSeriesSubring k A)) = RingHom.id A := by
    ext a
    simp [hc, MvPowerSeries.algebraMap_apply]
  refine Module.FaithfullyFlat.of_comap_surjective fun p ↦ ⟨PrimeSpectrum.comap c p, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hsect, PrimeSpectrum.comap_id]

end TauCeti.Huber
