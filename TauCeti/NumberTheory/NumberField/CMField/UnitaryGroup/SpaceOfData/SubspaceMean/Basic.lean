/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.IsotropicMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Subspace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Means of invariant forms over the adelic points of an isotropic subspace

Let $`V = (J, x)` be a hermitian space over a CM field $`E` with an adelic frame of signs $`s`, and
let $`Z` be a subspace of $`E^{\iota}` that is isotropic for $`J`. Its adelic points
$`Z(\mathbb{A})` modulo its rational points $`Z(E)` form a compact group
({name}`Submodule.compactSpace_adelicPoints_quotient`). In the coordinates
$`x^{-1} a = \operatorname{frameCoords}_V^{-1}(a)` the adelic Heisenberg datum $`\beta_s` is trivial
on $`Z(\mathbb{A})`
({name}`TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one`), so for
a bounded form $`\Lambda` on the space of data $`\mathcal{S}(V)` with
$`\Lambda (\varrho (x^{-1} \gamma) f) = \Lambda f` for $`\gamma \in Z` and a finite measure on
$`Z(\mathbb{A}) / Z(E)` for a measurable structure in which open sets are measurable, the mean
$`\Lambda_0 f` of $`\Lambda (\varrho (x^{-1} a) f)` over $`a \in Z(\mathbb{A}) / Z(E)` is again a
bounded form. When the translations of $`Z(\mathbb{A}) / Z(E)` are measurable and the measure is
right-invariant (for instance the Haar probability), $`\Lambda_0` is invariant under the operators
$`\varrho (x^{-1} a)` for all $`a \in Z(\mathbb{A})`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.subspaceMean`: the mean $`\Lambda_0` of an invariant form
  over $`Z(\mathbb{A}) / Z(E)`, a bounded form on the space of data.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.integrable_apply_dataHeisenbergRep_out`: the integrand
  $`\Lambda (\varrho (x^{-1} a) f)` of the mean, $`a` a representative of each class, is integrable.
* {forward}`TauCeti.FramedHermitianSpace.apply_dataHeisenbergRep_out_mk`: the integrand at the class
  of an adelic point $`a` is $`\Lambda (\varrho (x^{-1} a) f)`.
* {forward}`TauCeti.FramedHermitianSpace.apply_dataHeisenbergRep_frameCoords_symm_algebraMap_comp_add`:
  $`\Lambda (\varrho (x^{-1} (\gamma + a)) f) = \Lambda (\varrho (x^{-1} a) f)` for $`\gamma \in Z`
  and $`a \in Z(\mathbb{A})`.
* {forward}`TauCeti.FramedHermitianSpace.norm_subspaceMean_le`:
  $`\|\Lambda_0\| \le \nu(Z(\mathbb{A}) / Z(E)) \|\Lambda\|`.
* {forward}`TauCeti.FramedHermitianSpace.subspaceMean_apply_dataHeisenbergRep`: for measurable
  translations and a right-invariant measure, $`\Lambda_0 (\varrho (x^{-1} a) f) = \Lambda_0 f` for
  $`a \in Z(\mathbb{A})`.
* {forward}`TauCeti.FramedHermitianSpace.norm_sub_subspaceMean_apply_le`: for a probability measure,
  $`|(\Lambda - \Lambda_0) f|` is at most any bound of the differences
  $`|\Lambda f - \Lambda (\varrho (x^{-1} a) f)|`, $`a \in Z(\mathbb{A})`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
https://github.com/lsernau/grh-lean), file
[src/Lib/Weil/DualPair/ShortIsotropicVectors.lean][ShortIsotropicVectors], lines 253-412 (the
source's rational points of a subspace, the source's compactness instance (here
{name}`Submodule.compactSpace_adelicPoints_quotient`), the source's subspace mean (here
{forward}`TauCeti.FramedHermitianSpace.subspaceMean`), the source's lemma computing the subspace
mean as an integral, the source's invariance lemma for the subspace mean) and lines 575-584 (the
mean-of-differences step expressing the difference as a mean, bounding the shifted differences in
the proof of the source's lemma bounding the difference between a form and its subspace mean, which
is
{forward (full := TauCeti.FramedHermitianSpace.norm_sub_subspaceMean_apply_le)}`norm_sub_subspaceMean_apply_le`
here). There the adelic points carry the factor $`x^{-1}`; here they are Tau Ceti's
{name}`Submodule.adelicPoints`, the factor $`x^{-1}` is the inverse of
{name (full := TauCeti.FramedHermitianSpace.frameCoords)}`FramedHermitianSpace.frameCoords`, the
isotropy of $`Z(\mathbb{A})` in these coordinates is in
{module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Subspace`, the mean is
taken for any finite measure on the quotient for a measurable structure in which open sets are
measurable, and the analytic part is {name}`TauCeti.HeisenbergDatum.Representation.isotropicMean`.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[ShortIsotropicVectors]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ShortIsotropicVectors.lean
-/

public section
noncomputable section

open MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {Φ : CMType E} (W : WeilData Φ) {Z : Submodule E (ι → E)}
  (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0) {ℓ : W.spaceOfData s →L[ℂ] ℂ}
  (hℓ : ∀ γ ∈ Z, ∀ f, ℓ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = ℓ f)

include hℓ in
/-- The invariance of $`\Lambda` under the rational points, in the form taken by
{name}`HeisenbergDatum.Representation.isotropicMean`. -/
private theorem apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem {γ : Z.adelicPoints}
    (hγ : γ ∈ Z.rationalPoints) (f : W.spaceOfData s) :
    ℓ (W.dataHeisenbergRep s (V.adelicPointsFrameCoords Z γ) f) = ℓ f := by
  obtain ⟨z, hz, h⟩ := Submodule.mem_rationalPoints_iff.1 hγ
  rw [adelicPointsFrameCoords_apply, ← h]
  simpa [rationalVectors_eq_frameCoords_symm, Function.comp_def] using hℓ z hz f

include hZ hℓ in
/-- The integrand of the mean over $`Z(\mathbb{A}) / Z(E)` at the class of an adelic point {lean}`a`
of {lean}`Z` is $`\Lambda (\varrho (x^{-1} a) f)`, whichever representative of the class is chosen.
-/
theorem apply_dataHeisenbergRep_out_mk (a : Z.adelicPoints) (f : W.spaceOfData s) :
    ℓ (W.dataHeisenbergRep s
        (V.frameCoords.symm (Quotient.out (a : Z.adelicPoints ⧸ Z.rationalPoints) :
          Z.adelicPoints)) f) =
      ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a) f) := by
  simp only [← adelicPointsFrameCoords_apply]
  exact QuotientAddGroup.apply_out_mk
    (f := fun b ↦ ℓ (W.dataHeisenbergRep s (V.adelicPointsFrameCoords Z b) f))
    (fun b _ hγ ↦ (W.dataHeisenbergRep s).apply_map_add_of_mem
      (V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one _ _ hZ)
      (fun _ hγ ↦ V.apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem W hℓ hγ) f b hγ) a

include hZ hℓ in
/-- An invariant form does not see the rational part of a translation along $`Z(\mathbb{A})`:
$`\Lambda (\varrho (x^{-1} (\gamma + a)) f) = \Lambda (\varrho (x^{-1} a) f)` for $`\gamma \in Z`
and an adelic point {lean}`a` of {lean}`Z`. -/
theorem apply_dataHeisenbergRep_frameCoords_symm_algebraMap_comp_add {γ : ι → E} (hγ : γ ∈ Z)
    {a : ι → 𝔸[E]} (ha : a ∈ Z.adelicPoints) (f : W.spaceOfData s) :
    ℓ (W.dataHeisenbergRep s (V.frameCoords.symm (algebraMap E 𝔸[E] ∘ γ + a)) f) =
      ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a) f) := by
  rw [add_comm]
  simpa only [adelicPointsFrameCoords_apply, Submodule.coe_add] using
    (W.dataHeisenbergRep s).apply_map_add_of_mem
      (V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one _ _ hZ)
      (fun _ hγ ↦ V.apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem W hℓ hγ) f ⟨a, ha⟩
      (γ := ⟨algebraMap E 𝔸[E] ∘ γ, Submodule.algebraMap_comp_mem_adelicPoints hγ⟩)
      (Submodule.mem_rationalPoints_iff.mpr ⟨γ, hγ, rfl⟩)

variable [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  [OpensMeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  (ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints))

section IsFiniteMeasure

variable [IsFiniteMeasure ν]

include hZ hℓ in
/-- The *mean of an invariant form over the adelic points of an isotropic subspace*: for {lean}`Z`
isotropic for the form of $`J`, a bounded form $`\Lambda` on the space of data with
$`\Lambda (\varrho (x^{-1} \gamma) f) = \Lambda f` for $`\gamma \in Z`, and a finite measure
{lean}`ν` on $`Z(\mathbb{A}) / Z(E)`, for a measurable structure in which open sets are measurable,
the bounded form $`f \mapsto \int \Lambda (\varrho (x^{-1} a) f) \, d\nu(a)`, the integrand being
evaluated at a representative $`a` of each class. -/
def subspaceMean : W.spaceOfData s →L[ℂ] ℂ :=
  (W.dataHeisenbergRep s).isotropicMean (Γ := Z.rationalPoints) (ℓ := ℓ)
    (φ := V.adelicPointsFrameCoords Z) ν
    (V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one _ _ hZ)
    (fun _ hγ ↦ V.apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem W hℓ hγ)

include hZ hℓ in
/-- The integrand $`q \mapsto \Lambda (\varrho (x^{-1} a) f)` of the mean over
$`Z(\mathbb{A}) / Z(E)`, $`a` the representative of $`q`, is integrable for a finite measure. -/
theorem integrable_apply_dataHeisenbergRep_out (f : W.spaceOfData s) :
    Integrable (fun q : Z.adelicPoints ⧸ Z.rationalPoints ↦
      ℓ (W.dataHeisenbergRep s (V.frameCoords.symm (Quotient.out q : Z.adelicPoints)) f)) ν := by
  simpa only [adelicPointsFrameCoords_apply] using
    (W.dataHeisenbergRep s).integrable_apply_map_out (φ := V.adelicPointsFrameCoords Z) ν
      (V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one _ _ hZ)
      (fun _ hγ ↦ V.apply_dataHeisenbergRep_adelicPointsFrameCoords_of_mem W hℓ hγ) f

/-- The mean of an invariant form over $`Z(\mathbb{A}) / Z(E)` is the integral of
$`\Lambda (\varrho (x^{-1} a) f)`.
-/
@[simp]
theorem subspaceMean_apply (f : W.spaceOfData s) :
    V.subspaceMean W hZ hℓ ν f =
      ∫ q, ℓ (W.dataHeisenbergRep s (V.frameCoords.symm (Quotient.out q : Z.adelicPoints)) f)
        ∂ν := by
  simp only [← adelicPointsFrameCoords_apply]
  exact HeisenbergDatum.Representation.isotropicMean_apply _ _ _ _ f

/-- The mean of an invariant form over $`Z(\mathbb{A}) / Z(E)` has norm at most
$`\nu(Z(\mathbb{A}) / Z(E)) \|\Lambda\|`. -/
theorem norm_subspaceMean_le : ‖V.subspaceMean W hZ hℓ ν‖ ≤ ν.real Set.univ * ‖ℓ‖ :=
  HeisenbergDatum.Representation.norm_isotropicMean_le _ _ _ _

/-- For measurable translations of $`Z(\mathbb{A}) / Z(E)` and a right-invariant measure, such as
the Haar probability, the mean $`\Lambda_0` of an invariant form satisfies
$`\Lambda_0 (\varrho (x^{-1} a) f) = \Lambda_0 f` for every adelic point {lean}`a` of {lean}`Z`. -/
theorem subspaceMean_apply_dataHeisenbergRep [MeasurableAdd (Z.adelicPoints ⧸ Z.rationalPoints)]
    [ν.IsAddRightInvariant] {a : ι → 𝔸[E]} (ha : a ∈ Z.adelicPoints) (f : W.spaceOfData s) :
    V.subspaceMean W hZ hℓ ν (W.dataHeisenbergRep s (V.frameCoords.symm a) f) =
      V.subspaceMean W hZ hℓ ν f := by
  rw [← V.adelicPointsFrameCoords_apply Z ⟨a, ha⟩]
  exact HeisenbergDatum.Representation.isotropicMean_apply_map _ _ _ _ _ f

end IsFiniteMeasure

/-- For a probability measure, the difference $`\Lambda - \Lambda_0` between an invariant form and
its mean is bounded at {lean}`f` by any bound {lean}`B` of the norms
$`\|\Lambda f - \Lambda (\varrho (x^{-1} a) f)\|`, $`a \in Z(\mathbb{A})`: the complex number
$`(\Lambda - \Lambda_0) f` is the mean of the complex differences
$`\Lambda f - \Lambda (\varrho (x^{-1} a) f)`, so its norm is at most the mean of their norms. -/
theorem norm_sub_subspaceMean_apply_le [IsProbabilityMeasure ν] (f : W.spaceOfData s) {B : ℝ}
    (hB : ∀ a ∈ Z.adelicPoints,
      ‖ℓ f - ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a) f)‖ ≤ B) :
    ‖(ℓ - V.subspaceMean W hZ hℓ ν) f‖ ≤ B :=
  (W.dataHeisenbergRep s).norm_sub_isotropicMean_apply_le ν _ _ f fun a ↦ by
    simpa only [adelicPointsFrameCoords_apply] using hB a a.property

end TauCeti.FramedHermitianSpace
