/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.MeasureTheory.Measure.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman measure

Let $`\sigma` be a two-form on a manifold $`M` modelled on a space of dimension $`2 \cdot n`, and
let $`\mu : M \to F` be a map, typically the moment map $`\mu : M \to \mathfrak{t}^*` of a
Hamiltonian torus action. The *Duistermaat–Heckman measure*
({forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure`, applied to $`\sigma`, $`n` and
$`\mu`) is the pushforward
$`\mu_* |\sigma^n / n!|` of the Liouville measure along $`\mu`: it measures a set of moment values
by the symplectic volume of its preimage. By the Duistermaat–Heckman theorem, for an effective
action on a compact connected manifold its density with respect to Lebesgue measure is piecewise
polynomial and records the symplectic volumes of the reduced spaces; for a symplectic toric manifold
it is $`(2\pi)^n` times Lebesgue measure on the moment polytope. Those theorems rest on symplectic
reduction and are not proved here.

This file develops the basic properties of the measure that need no reduction theory.

* *Total mass.* For measurable $`\mu`, the measure of the whole space is the symplectic volume of
  $`M` ({forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_univ`); it is a finite measure on
  a compact manifold ({forward}`TauCeti.SmoothTwoForm.isFiniteMeasure_duistermaatHeckmanMeasure`). A
  constant map has measure the symplectic volume times a point mass
  ({forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_const`).
* *Properness.* If $`\mu` is a proper map to a Hausdorff space, the measure is finite on compact
  sets ({forward}`TauCeti.SmoothTwoForm.isFiniteMeasureOnCompacts_duistermaatHeckmanMeasure`), hence
  locally finite when the target is locally compact, even when $`M` is not compact.
* *Moment map normalizations.* Composing $`\mu` with a measurable map $`g` pushes the measure
  forward along $`g` ({forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_comp`). This covers
  the two standard changes of moment map: shifting $`\mu` by a constant translates the measure
  ({forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_add_const`), and restricting the action
  to a subtorus $`\mathfrak{s} \subseteq \mathfrak{t}` replaces $`\mu` by its composition with the
  restriction $`\mathfrak{t}^* \to \mathfrak{s}^*`.
* *Rescaling and restriction.* Replacing $`\sigma` by $`r \cdot \sigma` multiplies the measure by
  $`|r|^n` ({forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_smul`), and restricting
  $`\sigma` and $`\mu` to an open subset $`U` gives the pushforward of the Liouville measure
  restricted to $`U`
  ({forward}`TauCeti.SmoothTwoForm.duistermaatHeckmanMeasure_mpullback_subtypeVal`).
* *Support.* For a nondegenerate form and a continuous map, the support of the measure is the
  closure of the image of $`\mu`
  ({forward}`TauCeti.SmoothTwoForm.support_duistermaatHeckmanMeasure`).
* *Invariance.* A differentiable homeomorphism $`\Phi : M \to N` with $`\Phi^* \tau = \sigma`,
  intertwining the maps $`\mu = \nu \circ \Phi`, identifies the two Duistermaat–Heckman measures
  ({forward}`Homeomorph.duistermaatHeckmanMeasure_eq`). In particular equivariant symplectomorphisms
  preserving the moment maps preserve the measure.

The measure of the linear model $`\mathbb{C}^{\iota}` of a torus action at a fixed point is computed
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.DuistermaatHeckman`.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* Victor Guillemin, _Moment maps and combinatorial invariants of Hamiltonian $`T^n`-spaces_,
  Progress in Mathematics 122, Birkhäuser (1994), Chapter 2.
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped ContDiff Manifold

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {n : ℕ} [Fact (finrank ℝ E = 2 * n)] [MeasurableSpace F]

namespace TauCeti

namespace SmoothTwoForm

variable (σ : SmoothTwoForm I M) (n) in
/-- The *Duistermaat–Heckman measure* $`\mu_* |\sigma^n / n!|` of a map $`\mu : M \to F`, typically
the moment map of a Hamiltonian torus action: the pushforward of the Liouville measure of {lean}`σ`
along {lean}`μ`. -/
def duistermaatHeckmanMeasure (μ : M → F) : Measure F :=
  (σ.liouvilleMeasure n).map μ

variable {σ : SmoothTwoForm I M} {μ : M → F}

variable (σ n μ) in
/-- The Duistermaat–Heckman measure is the pushforward of the Liouville measure. -/
theorem duistermaatHeckmanMeasure_def :
    σ.duistermaatHeckmanMeasure n μ = (σ.liouvilleMeasure n).map μ :=
  (rfl)

/-- The Duistermaat–Heckman measure of a measurable set of values is the Liouville measure of its
preimage. -/
theorem duistermaatHeckmanMeasure_apply (hμ : Measurable μ) {s : Set F} (hs : MeasurableSet s) :
    σ.duistermaatHeckmanMeasure n μ s = σ.liouvilleMeasure n (μ ⁻¹' s) :=
  Measure.map_apply hμ hs

/-- *The total mass of the Duistermaat–Heckman measure is the symplectic volume.* -/
theorem duistermaatHeckmanMeasure_univ (hμ : Measurable μ) :
    σ.duistermaatHeckmanMeasure n μ univ = σ.liouvilleMeasure n univ := by
  rw [duistermaatHeckmanMeasure_apply hμ MeasurableSet.univ, preimage_univ]

/-- *Changing the moment map.* The Duistermaat–Heckman measure of $`g \circ \mu` is the pushforward
along {lean}`g` of that of {lean}`μ`. For a linear map {lean}`g` this is the measure of the
restricted action of a subtorus, and for a translation {lean}`g` it is the measure of a shifted
moment map. -/
theorem duistermaatHeckmanMeasure_comp {G : Type*} [MeasurableSpace G] {g : F → G}
    (hg : Measurable g) (hμ : Measurable μ) :
    σ.duistermaatHeckmanMeasure n (g ∘ μ) = (σ.duistermaatHeckmanMeasure n μ).map g :=
  (Measure.map_map hg hμ).symm

/-- *Shifting the moment map.* Adding a constant {lean}`c` to {lean}`μ` translates its
Duistermaat–Heckman measure by {lean}`c`. -/
theorem duistermaatHeckmanMeasure_add_const [Add F] [MeasurableAdd F] (hμ : Measurable μ) (c : F) :
    σ.duistermaatHeckmanMeasure n (fun x ↦ μ x + c) =
      (σ.duistermaatHeckmanMeasure n μ).map (· + c) :=
  duistermaatHeckmanMeasure_comp (measurable_add_const c) hμ

variable (σ n) in
/-- *A constant moment map.* A constant map, such as the moment map of the trivial action, has
Duistermaat–Heckman measure the symplectic volume of {lean}`M` times the point mass at its value. -/
@[simp]
theorem duistermaatHeckmanMeasure_const (c : F) :
    σ.duistermaatHeckmanMeasure n (fun _ ↦ c) = σ.liouvilleMeasure n univ • Measure.dirac c :=
  Measure.map_const _ c

/-- *Rescaling the form.* Replacing {lean}`σ` by $`r \cdot \sigma` multiplies the
Duistermaat–Heckman measure by $`|r|^n`. -/
@[simp]
theorem duistermaatHeckmanMeasure_smul (hμ : Measurable μ) (r : ℝ) :
    (r • σ).duistermaatHeckmanMeasure n μ =
      ENNReal.ofReal (|r| ^ n) • σ.duistermaatHeckmanMeasure n μ := by
  rw [duistermaatHeckmanMeasure_def, duistermaatHeckmanMeasure_def, liouvilleMeasure_smul,
    Measure.map_smul _ hμ.aemeasurable]

/-- *Restriction to an open subset.* The Duistermaat–Heckman measure of the restrictions of
{lean}`σ` and of a measurable map {lean}`μ` to an open subset {lean}`U` is the pushforward along
{lean}`μ` of the restriction to {lean}`U` of the Liouville measure of {lean}`σ`. -/
theorem duistermaatHeckmanMeasure_mpullback_subtypeVal (U : TopologicalSpace.Opens M)
    [LindelofSpace U] (hμ : Measurable μ) :
    duistermaatHeckmanMeasure n (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ)
        (μ ∘ Subtype.val) = ((σ.liouvilleMeasure n).restrict U).map μ := by
  rw [duistermaatHeckmanMeasure_def, ← Measure.map_map hμ measurable_subtypeVal,
    map_liouvilleMeasure_mpullback_subtypeVal]

/-- On a compact manifold the Duistermaat–Heckman measure is finite. -/
instance isFiniteMeasure_duistermaatHeckmanMeasure [CompactSpace M] :
    IsFiniteMeasure (σ.duistermaatHeckmanMeasure n μ) := by
  rw [duistermaatHeckmanMeasure_def]
  infer_instance

/-- *Properness gives finiteness on compact sets.* The Duistermaat–Heckman measure of a proper
map to a Hausdorff space is finite on compact sets, even when {lean}`M` is not compact. -/
theorem isFiniteMeasureOnCompacts_duistermaatHeckmanMeasure [TopologicalSpace F] [BorelSpace F]
    [T2Space F] (hμ : IsProperMap μ) :
    IsFiniteMeasureOnCompacts (σ.duistermaatHeckmanMeasure n μ) :=
  Measure.isFiniteMeasureOnCompacts_map_of_isProperMap _ hμ

/-- *Properness gives local finiteness.* The Duistermaat–Heckman measure of a proper map to a
locally compact Hausdorff space, such as the dual of the Lie algebra of a torus, is locally
finite. -/
theorem isLocallyFiniteMeasure_duistermaatHeckmanMeasure [TopologicalSpace F] [BorelSpace F]
    [T2Space F] [WeaklyLocallyCompactSpace F] (hμ : IsProperMap μ) :
    IsLocallyFiniteMeasure (σ.duistermaatHeckmanMeasure n μ) :=
  have := isFiniteMeasureOnCompacts_duistermaatHeckmanMeasure (σ := σ) (n := n) hμ
  inferInstance

/-- *The support of the Duistermaat–Heckman measure.* For a nondegenerate two-form and a continuous
map {lean}`μ`, the Duistermaat–Heckman measure charges exactly the closure of the image of
{lean}`μ`: a value lies in its support exactly when it is a limit of values of {lean}`μ`. -/
theorem support_duistermaatHeckmanMeasure [TopologicalSpace F] [BorelSpace F]
    (hσ : σ.IsNondegenerate) (hμ : Continuous μ) :
    (σ.duistermaatHeckmanMeasure n μ).support = closure (range μ) := by
  have := hσ.isOpenPosMeasure_liouvilleMeasure (n := n)
  exact Measure.support_map_eq_closure_range _ Measure.support_eq_univ hμ

end SmoothTwoForm

end TauCeti

namespace Homeomorph

open TauCeti

variable {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]

/-- *Invariance of the Duistermaat–Heckman measure.* If a differentiable homeomorphism
$`\Phi : M \to N` pulls {lean}`τ` back to {lean}`σ` and $`\mu = \nu \circ \Phi`, then {lean}`σ` and
{lean}`μ` have the same Duistermaat–Heckman measure as {lean}`τ` and {lean}`ν`. In particular an
equivariant symplectomorphism intertwining two moment maps preserves the Duistermaat–Heckman
measure. -/
theorem duistermaatHeckmanMeasure_eq {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N}
    (Φ : M ≃ₜ N) (hΦ : MDifferentiable I J Φ) (h : mpullback I J Φ τ.val = σ.val) {μ : M → F}
    {ν : N → F} (hν : Measurable ν) (hμν : ν ∘ Φ = μ) :
    σ.duistermaatHeckmanMeasure n μ = τ.duistermaatHeckmanMeasure n ν := by
  rw [SmoothTwoForm.duistermaatHeckmanMeasure_def, SmoothTwoForm.duistermaatHeckmanMeasure_def,
    ← hμν, ← Measure.map_map hν Φ.measurable,
    (Φ.measurePreserving_liouvilleMeasure hΦ h).map_eq]

end Homeomorph
