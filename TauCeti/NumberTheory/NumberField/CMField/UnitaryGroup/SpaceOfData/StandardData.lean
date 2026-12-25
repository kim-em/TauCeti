/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralAfter
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FinitePointIntegrality
import scripts.DocRoles

set_option doc.verso true

/-!
# Standard data and their stability

Let $`W` be Weil data of a CM field $`E`, let $`\mathcal{S}(V)` be the space of data of signs $`s`,
let $`v` be a valuation of $`\mathbb{C}`, let $`\delta \in \mathcal{O}_E`, let $`S` be a set of
finite places of $`E` and let $`c \in \mathbb{C}`. The _standard data_ $`\mathcal{D}(V, \delta)` are
the span, over the valuation ring of $`v`, of the finite Heisenberg translates
$`\varrho_f(x)(c \cdot \operatorname{vac})` of the scaled vacuum by the vectors $`x` that are
$`\delta`-integral outside $`S`. When $`v` is the pull-back of the $`p`-adic valuation along an
embedding $`\mathbb{C} \to \mathbb{C}_p`, $`S` is the set of places not above $`p` and
$`c \cdot \operatorname{vac}` is the integral vacuum, these are the standard data of level $`\delta`
at $`p`.

The scalar relating $`\varrho_f(x) \varrho_f(y)` and $`\varrho_f(x + y)` is a root of unity, so it
is a unit of the valuation ring ({name}`TauCeti.WeilData.valuation_finHeisenbergOp_scalar`), and the
standard data are stable under $`\varrho_f(x)` for every $`x` that is $`\delta`-integral outside
$`S`, in particular for every $`x \in \hat{O}^n`.

## Main definitions

* {forward}`TauCeti.WeilData.standardData`: the standard data $`\mathcal{D}(V, \delta)`.

## Main results

* {forward}`TauCeti.WeilData.standardData_le_iff`,
  {forward}`TauCeti.WeilData.standardData_induction`: the standard data lie in a submodule, or
  satisfy a property, as soon as the generating translates do.
* {forward}`TauCeti.WeilData.smul_mem_standardData`: $`\mathcal{D}(V, \delta)` is stable under
  multiplication by the complex numbers of valuation at most one.
* {forward}`TauCeti.WeilData.finHeisenbergOp_mem_standardData`: $`\mathcal{D}(V, \delta)` is stable
  under $`\varrho_f(x)` for every $`x` that is $`\delta`-integral outside $`S`, and in particular
  ({forward}`TauCeti.WeilData.finHeisenbergOp_mem_standardData_of_mem_piIntegralAdeles`) for
  $`x \in \hat{O}^n`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files [grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean][IntegralVacuum] (the source's
definition New.Parameters.standardData) and
[grh/src/New/Derivatives/Vacuum/JetIntegrality.lean][JetIntegrality] (the source's lemma that the
standard data are stable under scalars of norm at most one, the source's lemma that the finite
Heisenberg translates of the integral vacuum lie in the standard data, the source's lemma that the
standard data are stable under the finite Heisenberg operators), generalized from the $`p`-adic
embedding to any valuation of $`\mathbb{C}`, from the places above $`p` to any set of places, from
$`\delta \in \mathcal{O}_K` to $`\delta \in \mathcal{O}_E`, and from the integral vacuum to any
multiple of the vacuum.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[IntegralVacuum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean
[JetIntegrality]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/JetIntegrality.lean
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace TauCeti

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)

/-- The *standard data* $`\mathcal{D}(V, \delta)`: the span, over the valuation ring of {lean}`v`,
of the finite Heisenberg translates $`\varrho_f(x)(c \cdot \operatorname{vac})` of the vacuum scaled
by {lean}`c`, for the vectors $`x` that are {lean}`δ`-integral outside {lean}`S`. -/
def standardData (s : n → ℤˣ) (δ : 𝓞 E) (S : Set (HeightOneSpectrum (𝓞 E))) (c : ℂ) :
    Submodule v.valuationSubring (W.spaceOfData s) :=
  Submodule.span v.valuationSubring
    ((fun x ↦ W.finHeisenbergOp s x (c • W.dataVacuum s)) '' integralAfter (𝓞 E) E n δ S)

/-- The standard data are the span of the translates $`\varrho_f(x)(c \cdot \operatorname{vac})` for
the vectors $`x` that are {lean}`δ`-integral outside {lean}`S`. -/
theorem standardData_def (s : n → ℤˣ) (δ : 𝓞 E) (S : Set (HeightOneSpectrum (𝓞 E))) (c : ℂ) :
    W.standardData v s δ S c = Submodule.span v.valuationSubring
      ((fun x ↦ W.finHeisenbergOp s x (c • W.dataVacuum s)) '' integralAfter (𝓞 E) E n δ S) :=
  (rfl)

variable {v} {s : n → ℤˣ} {δ : 𝓞 E} {S : Set (HeightOneSpectrum (𝓞 E))} {c : ℂ}

/-- The translate $`\varrho_f(x)(c \cdot \operatorname{vac})` of the scaled vacuum by a vector
{lean}`x` that is {lean}`δ`-integral outside {lean}`S` lies in the standard data. -/
theorem finHeisenbergOp_smul_dataVacuum_mem_standardData {x : n → 𝔸ᶠ[E]}
    (hx : x ∈ integralAfter (𝓞 E) E n δ S) :
    W.finHeisenbergOp s x (c • W.dataVacuum s) ∈ W.standardData v s δ S c :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- The standard data lie in a submodule {lean}`N` if and only if every translate
$`\varrho_f(x)(c \cdot \operatorname{vac})` by a vector $`x` that is {lean}`δ`-integral outside
{lean}`S` lies in {lean}`N`. -/
theorem standardData_le_iff {N : Submodule v.valuationSubring (W.spaceOfData s)} :
    W.standardData v s δ S c ≤ N ↔
      ∀ x ∈ integralAfter (𝓞 E) E n δ S, W.finHeisenbergOp s x (c • W.dataVacuum s) ∈ N := by
  rw [standardData_def, Submodule.span_le, Set.image_subset_iff]
  rfl

/-- *Induction principle for the standard data*: a property of the elements of the standard data
holds for all of them if it holds for the translates $`\varrho_f(x)(c \cdot \operatorname{vac})` by
the vectors $`x` that are {lean}`δ`-integral outside {lean}`S` and is preserved by $`0`, by sums and
by scalars of valuation at most one. -/
@[elab_as_elim]
theorem standardData_induction {p : (f : W.spaceOfData s) → f ∈ W.standardData v s δ S c → Prop}
    (mem : ∀ x (hx : x ∈ integralAfter (𝓞 E) E n δ S),
      p (W.finHeisenbergOp s x (c • W.dataVacuum s))
        (W.finHeisenbergOp_smul_dataVacuum_mem_standardData hx))
    (zero : p 0 (zero_mem _))
    (add : ∀ f g hf hg, p f hf → p g hg → p (f + g) (add_mem hf hg))
    (smul : ∀ (a : v.valuationSubring) f hf, p f hf → p (a • f) (Submodule.smul_mem _ a hf))
    {f : W.spaceOfData s} (hf : f ∈ W.standardData v s δ S c) : p f hf := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    exact mem y hy
  | zero => exact zero
  | add f g _ _ hf hg => exact add _ _ _ _ hf hg
  | smul a f _ hf => exact smul a _ _ hf

/-- *The standard data are stable under the complex numbers of valuation at most one.* -/
theorem smul_mem_standardData {a : ℂ} (ha : v a ≤ 1) {f : W.spaceOfData s}
    (hf : f ∈ W.standardData v s δ S c) : a • f ∈ W.standardData v s δ S c :=
  Submodule.smul_mem _ (⟨a, ha⟩ : v.valuationSubring) hf

/-- *The standard data are stable under the finite Heisenberg operators* $`\varrho_f(x)` of the
vectors {lean}`x` that are {lean}`δ`-integral outside {lean}`S`. -/
theorem finHeisenbergOp_mem_standardData {x : n → 𝔸ᶠ[E]}
    (hx : x ∈ integralAfter (𝓞 E) E n δ S) {f : W.spaceOfData s}
    (hf : f ∈ W.standardData v s δ S c) :
    W.finHeisenbergOp s x f ∈ W.standardData v s δ S c := by
  induction hf using W.standardData_induction with
  | mem y hy =>
    rw [finHeisenbergOp_finHeisenbergOp]
    exact W.smul_mem_standardData (W.valuation_finHeisenbergOp_scalar v x y).le
      (W.finHeisenbergOp_smul_dataVacuum_mem_standardData (add_mem hx hy))
  | zero => simpa only [map_zero] using zero_mem _
  | add f g _ _ hf hg => simpa only [map_add] using add_mem hf hg
  | smul a f _ hf =>
    simpa only [ContinuousLinearMap.map_smul_of_tower] using Submodule.smul_mem _ a hf

/-- *The standard data are stable under the integral finite Heisenberg operators*: $`\varrho_f(x)`
for $`x \in \hat{O}^n`. -/
theorem finHeisenbergOp_mem_standardData_of_mem_piIntegralAdeles {x : n → 𝔸ᶠ[E]}
    (hx : x ∈ piIntegralAdeles (𝓞 E) E n) {f : W.spaceOfData s}
    (hf : f ∈ W.standardData v s δ S c) :
    W.finHeisenbergOp s x f ∈ W.standardData v s δ S c :=
  W.finHeisenbergOp_mem_standardData (piIntegralAdeles_le_integralAfter _ _ _ δ S hx) hf

end WeilData

end TauCeti
