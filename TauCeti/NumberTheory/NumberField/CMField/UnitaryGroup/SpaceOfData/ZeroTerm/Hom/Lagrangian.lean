/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero terms along Lagrangians

Let $`V = (J, x)` be a framed hermitian space of signs $`s` on $`n` over a CM field $`E`, with Gram
matrix $`J` and adelic frame $`x`, and $`T` a framed hermitian space of signs $`s'` on $`n'`; write
$`x_H` for the adelic frame of the space of maps $`\operatorname{Hom}(V, T)`. A complete splitting
$`P` of $`J` ({name}`Matrix.CompleteSplitting`), with frames $`k`, $`l` and coordinates
{name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting")}`TauCeti.IsotropicSplitting.kCoord`
of $`P`,
{name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting")}`TauCeti.IsotropicSplitting.lCoord`
of $`P`, is a splitting of $`V` over the standard space of rank zero. It induces a splitting of
$`\operatorname{Hom}(V, T)` over the rank-zero space $`\operatorname{Hom}(0, T)`
({name}`TauCeti.IsotropicSplitting.homSource`), whose frame $`k` we write $`k_H`. The matrix slices
$`f \mapsto f[X]` of $`\operatorname{Hom}(V, T)` ({name}`TauCeti.IsotropicSplitting.homSlice`) take
values in the data of $`\operatorname{Hom}(0, T)`, functions on a point. Evaluating there gives the
value $`f[X](0)` of $`f` at $`X` in the Schrödinger model of $`P`. For a finite measure $`\mu` and a
form $`\theta` invariant under the rational vectors of $`\operatorname{Hom}(V, T)`, the value at
$`X = 0` is the mean $`\int \theta(\varrho(x_H^{-1} k_H b) f) \, d\mu(b)` along $`k_H`.

The *zero term along a Lagrangian* $`L` of $`V` is the value at $`0` for the complete splitting
chosen for $`L` ({name}`Matrix.IsLagrangian.chosenSplitting`) and the Haar probability measure. For
a form $`\theta` invariant under the rational vectors of $`\operatorname{Hom}(V, T)` it depends on
$`L` only: it is the value at $`0` of every complete splitting whose Lagrangian is $`L`, for every
right-invariant probability measure.

## Main definitions

* {forward}`Matrix.CompleteSplitting.mixedValue`: the value $`f \mapsto f[X](0)` in the model of a
  complete splitting.
* {forward}`Matrix.IsLagrangian.zeroTerm`: the zero term along a Lagrangian.

## Main results

* {forward}`Matrix.CompleteSplitting.mixedValue_apply`: the value at $`X` is the value at $`0` of
  the translate $`\varrho(X \cdot \operatorname{kCoord}(P) \cdot x) f`.
* {forward}`Matrix.CompleteSplitting.mixedValue_zero_apply`: the value at $`0` is the mean along
  $`k_H`.
* {forward}`Matrix.CompleteSplitting.mixedValue_zero_eq_of_lagrangian_eq`: complete splittings with
  the same Lagrangian have the same value at $`0`.
* {forward}`Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero`: the zero term along $`L` is the value
  at $`0` of every complete splitting whose Lagrangian is $`L`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean][LagrangianZeroTerms],
declarations the source's mixed value, the source's Lagrangian zero term and the source's theorem
identifying the Lagrangian zero term with the theta integral. There the theta functionals and
measures are the canonical ones; here the form $`\theta` on $`\operatorname{Hom}(V, T)` and the
measure of {forward (full := Matrix.CompleteSplitting.mixedValue)}`mixedValue` are parameters,
$`\operatorname{Hom}(0, T)` is read through evaluation at its point, and the adelic matrix $`X` is
given by its archimedean and finite components.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[LagrangianZeroTerms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] [Fintype q]
  [DecidableEq q] {s : n → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)

namespace Matrix.CompleteSplitting

variable (P : CompleteSplitting V.gram p)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- The *value at {lean}`X` in the Schrödinger model* of a complete splitting {lean}`P` of
{lean}`V`: the form $`f \mapsto f[X](0)` on $`\mathcal{S}(\operatorname{Hom}(V, T))`, where $`f[X]`
is the matrix slice of $`f` at the adelic $`n' \times p` matrix {lean}`X`, a datum of the rank-zero
space $`\operatorname{Hom}(0, T)`, evaluated at its point. -/
def mixedValue (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ :=
  evalCLM 0 ∘L (P.copy rfl gram_standard).homSlice T W μ θ (evalCLM 0) X

/-- The value at {lean}`X` is the evaluation of the matrix slice at {lean}`X`. -/
theorem mixedValue_def (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    P.mixedValue T W μ θ X =
      evalCLM 0 ∘L (P.copy rfl gram_standard).homSlice T W μ θ (evalCLM 0) X :=
  (rfl)

/-- The value at {lean}`X` is the value at $`0` of the translate
$`\varrho(X \cdot \operatorname{kCoord}(P) \cdot x) f`, by the adelic $`n' \times n` matrix
$`X \cdot \operatorname{kCoord}(P) \cdot x` read as a vector of $`\operatorname{Hom}(V, T)`, $`x`
being the frame of {lean}`V`. -/
theorem mixedValue_apply (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ X f = P.mixedValue T W μ θ 0 (W.dataHeisenbergRep (pairSigns s' s)
      (adelicUncurry E n' n (X.1 * (P.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        X.2 * (P.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)))) f) := by
  rw [mixedValue_def, mixedValue_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_apply,
    IsotropicSplitting.homSlice_zero, IsotropicSplitting.copy_kCoord]

variable [IsFiniteMeasure μ] {θ} (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- *The value at $`0` is the mean along $`k_H`*: for a finite measure {lean}`μ` and a form
{lean}`θ` invariant under the rational vectors of $`\operatorname{Hom}(V, T)`, the value of
{lean}`f` at $`0` is $`\int \theta(\varrho(x_H^{-1} k_H b) f) \, d\mu(b)`, the integral running over
$`b \in \mathbb{A}^{n' \times p} / E^{n' \times p}`, with $`x_H` the frame of
$`\operatorname{Hom}(V, T)` and $`k_H` the frame of the splitting of $`\operatorname{Hom}(V, T)`
induced by {lean}`P`. -/
theorem mixedValue_zero_apply (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ 0 f = ∫ r, θ (W.dataHeisenbergRep (pairSigns s' s)
      (((P.copy rfl gram_standard).homSource T).kVec (Quotient.out r)) f) ∂μ := by
  rw [mixedValue_def, ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_zero,
    IsotropicSplitting.zeroTerm_evalCLM_zero _ W μ hθ, ContinuousLinearMap.smulRight_apply,
    evalCLM_apply, ReproducingModel.smul_apply, dataVacuum_eq, vacuum_apply_zero, mul_one,
    IsotropicSplitting.kMean_apply]

omit [IsFiniteMeasure μ] in
include hθ in
/-- *Complete splittings with the same Lagrangian have the same value at $`0`*: for complete
splittings {lean}`P` and {lean}`P'` of {lean}`V` with {lean}`P.lagrangian = P'.lagrangian`, a form
{lean}`θ` invariant under the rational vectors of $`\operatorname{Hom}(V, T)` and right-invariant
probability measures {lean}`μ` and {lean}`μ'`, the values at $`0` in the models of {lean}`P` and
{lean}`P'` agree. -/
theorem mixedValue_zero_eq_of_lagrangian_eq [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (P' : CompleteSplitting V.gram q) (h : P.lagrangian = P'.lagrangian)
    (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant] :
    P.mixedValue T W μ θ 0 = P'.mixedValue T W μ' θ 0 := by
  have hk : LinearMap.range (P'.copy rfl gram_standard).k.mulVecLin =
      LinearMap.range (P.copy rfl gram_standard).k.mulVecLin := by
    rw [IsotropicSplitting.copy_k, IsotropicSplitting.copy_k, ← P.lagrangian_def,
      ← P'.lagrangian_def, h]
  have hH : LinearMap.range ((P'.copy rfl gram_standard).homSource T).k.mulVecLin =
      LinearMap.range ((P.copy rfl gram_standard).homSource T).k.mulVecLin := by
    rw [IsotropicSplitting.homSource_k, IsotropicSplitting.homSource_k,
      ← IsotropicSplitting.kroneckerSource_k _ T.isHermitian_gram T.isUnit_gram,
      ← IsotropicSplitting.kroneckerSource_k _ T.isHermitian_gram T.isUnit_gram]
    exact le_antisymm (IsotropicSplitting.range_kroneckerSource_k_le _ _ _ hk.le)
      (IsotropicSplitting.range_kroneckerSource_k_le _ _ _ hk.ge)
  ext1 f
  rw [P.mixedValue_zero_apply T W μ hθ, P'.mixedValue_zero_apply T W μ' hθ,
    ← IsotropicSplitting.kMean_apply _ W μ hθ, ← IsotropicSplitting.kMean_apply _ W μ' hθ,
    IsotropicSplitting.kMean_eq_of_range_k_eq W μ μ' hθ _ hH]

end Matrix.CompleteSplitting

namespace Matrix.IsLagrangian

variable {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L)
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- The *zero term along a Lagrangian* {lean}`L` of {lean}`V`: the value at $`0` in the Schrödinger
model of the complete splitting chosen for {lean}`L`, taken against the Haar probability measure, a
form on $`\mathcal{S}(\operatorname{Hom}(V, T))`. For a form {lean}`θ` invariant under the rational
vectors of $`\operatorname{Hom}(V, T)` it is the value at $`0` of every complete splitting whose
Lagrangian is {lean}`L`, for every right-invariant probability measure
({forward}`Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero`). -/
def zeroTerm : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ :=
  (hL.chosenSplitting V.isHermitian_gram V.isUnit_gram).mixedValue T W
    (Measure.addHaarMeasure ⊤) θ 0

/-- The zero term along {lean}`L` is the value at $`0` of the chosen splitting for the Haar
probability measure. -/
theorem zeroTerm_def :
    hL.zeroTerm T W θ = (hL.chosenSplitting V.isHermitian_gram V.isUnit_gram).mixedValue T W
      (Measure.addHaarMeasure ⊤) θ 0 :=
  (rfl)

variable {θ} in
/-- *The zero term along a Lagrangian does not depend on the splitting*: for a form {lean}`θ`
invariant under the rational vectors of $`\operatorname{Hom}(V, T)`, every complete splitting
{lean}`P` of {lean}`V` whose Lagrangian is {lean}`L` and every right-invariant probability measure
{lean}`μ'`, the zero term along {lean}`L` is the value at $`0` in the model of {lean}`P`. -/
theorem zeroTerm_eq_mixedValue_zero (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    (P : CompleteSplitting V.gram q) (hP : P.lagrangian = L)
    (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant] :
    hL.zeroTerm T W θ = P.mixedValue T W μ' θ 0 := by
  have : IsProbabilityMeasure (Measure.addHaarMeasure ⊤ : Measure (((n' ×
      Fin (Module.finrank E L) → InfiniteAdeleRing E) × (n' × Fin (Module.finrank E L) → 𝔸ᶠ[E])) ⧸
        (FramedHermitianSpace.standard E (n' × Fin (Module.finrank E L))).rationalVectors.range)) :=
    ⟨Measure.addHaarMeasure_self⟩
  exact CompleteSplitting.mixedValue_zero_eq_of_lagrangian_eq T W _ _ hθ P
    (by rw [lagrangian_chosenSplitting, hP]) μ'

end Matrix.IsLagrangian
