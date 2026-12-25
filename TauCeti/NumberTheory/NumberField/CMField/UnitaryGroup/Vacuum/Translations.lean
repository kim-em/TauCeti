/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralAfter
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
import scripts.DocRoles

set_option doc.verso true


/-!
# Translations of the integral vacuum along a chain of spaces

Let $`E` be a CM field with finite adeles $`\mathbb{A}_f`, let
$`X \colon \mathbb{N} \to \mathrm{Type}` be a chain of index types (the bases of the spaces
$`X_0, X_1, \ldots` of a chain of theta lifts), and let $`W` be Weil data. A _translation_ is a
family $`x = (x_j)_{j \ge 0}` of finite adelic matrices $`x_j` of shape $`X_{j+1} \times X_j`, that
is, of finite adelic vectors on $`\operatorname{Hom}(X_j, X_{j+1})`
({forward}`TauCeti.WeilData.ChainTranslation`). For a scale $`c` and signatures $`s_j` of
$`\operatorname{Hom}(X_j, X_{j+1})`, the translate of the integral vacuum by $`x` in position $`j`
is $`v_j(x) = \varrho_f(x_j)\, \mathrm{vac}^\circ` ({forward}`TauCeti.WeilData.chainTranslate`), a
vacuum combination of size $`1`
({name}`TauCeti.WeilData.IsVacuumCombination.finHeisenbergOp_integralVacuum` after
{forward}`TauCeti.WeilData.chainTranslate_def`), and the translate by $`0` is $`\mathrm{vac}^\circ`
({forward}`TauCeti.WeilData.chainTranslate_zero`). Only
{forward (full := TauCeti.WeilData.chainTranslate)}`chainTranslate` and its lemmas need finiteness,
as {name}`Fintype` and {name}`DecidableEq` for the single position $`X_{j+1} \times X_j`.

A translation is _admissible for_ a set of finite places $`S` and a finite adele $`a` if every
$`a \cdot x_j` is integral at every place outside $`S`
({forward}`TauCeti.WeilData.ChainTranslation.IsAdmissible`), stated with the projection onto the
places outside $`S` and the integral vectors
{name}`IsDedekindDomain.FiniteAdeleRing.piIntegralAdeles`
({forward}`TauCeti.WeilData.ChainTranslation.isAdmissible_iff_projectPlaces`); when every
$`X_{j+1} \times X_j` is finite it is membership in the integral box
{name}`IsDedekindDomain.FiniteAdeleRing.integralBox` of $`S^{c}` (written Sᶜ). It is _supported on_
$`S` if the projection of every $`x_j` onto the places outside $`S` is $`0`
({forward}`TauCeti.WeilData.ChainTranslation.IsSupportedOn`), stated with the projection
{name}`IsDedekindDomain.FiniteAdeleRing.projectPlaces`. In the application, $`a` is the image in
$`\mathbb{A}_f` of a fixed integer of $`E`, and $`S` is the set of places dividing a level. The
glued tensor of a chain is a sum of the translates $`v_j(x)` against a finitely supported
coefficient function on translations. A chain datum for a tame character $`\vartheta` then asks
every translation with nonzero coefficient to be admissible for $`q_{\vartheta}` and supported at
$`M q_{\vartheta}`. For a scalar $`a` coming from $`\mathcal{O} E`, admissibility in each position
is the $`\delta`-integrality {name}`IsDedekindDomain.FiniteAdeleRing.integralAfter` used by the
standard data ({forward}`TauCeti.WeilData.ChainTranslation.isAdmissible_algebraMap_iff`).

## Main definitions

* {forward}`TauCeti.WeilData.ChainTranslation`: the translations of a chain.
* {forward}`TauCeti.WeilData.chainTranslate`: the translate
  $`v_j(x) = \varrho_f(x_j)\, \mathrm{vac}^\circ`.
* {forward}`TauCeti.WeilData.ChainTranslation.IsAdmissible`,
  {forward}`TauCeti.WeilData.ChainTranslation.IsSupportedOn`: admissibility and support.

## Main results

* {forward}`TauCeti.WeilData.ChainTranslation.isAdmissible_iff_projectPlaces`: admissibility,
  unfolded.
* {forward}`TauCeti.WeilData.ChainTranslation.isAdmissible_iff`: when every $`X_{j+1} \times X_j` is
  finite, admissibility is membership in the integral box.
* {forward}`TauCeti.WeilData.ChainTranslation.isSupportedOn_iff`: support, unfolded, and
  {forward}`TauCeti.WeilData.ChainTranslation.isAdmissible_iff_forall`,
  {forward}`TauCeti.WeilData.ChainTranslation.isSupportedOn_iff_forall`: their coordinate forms.
* {forward}`TauCeti.WeilData.ChainTranslation.isAdmissible_algebraMap_iff`: for a scalar from
  $`\mathcal{O} E`, admissibility is membership of every $`x_j` in
  {name (full := IsDedekindDomain.FiniteAdeleRing.integralAfter)}`integralAfter`.
* {forward}`TauCeti.WeilData.ChainTranslation.IsAdmissible.mono`,
  {forward}`TauCeti.WeilData.ChainTranslation.IsSupportedOn.mono`: both conditions pass to larger
  sets of places.
* {forward}`TauCeti.WeilData.ChainTranslation.IsSupportedOn.isAdmissible`: a translation supported
  on $`S` is admissible for $`S` and every $`a`; in particular the zero translation is both.
* {forward}`TauCeti.WeilData.chainTranslate_of_mem_piIntegralAdeles`,
  {forward}`TauCeti.WeilData.chainTranslate_zero`: the translate by an integral $`x_j`, in
  particular by the zero translation, is $`\mathrm{vac}^\circ`.

## Provenance

Adapted from the source's type of translations, its translate datum, its admissible translations
and its supported translations in [src/New/UpperBound/Objects/Columns.lean][Columns] of
grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC). There the chain, the scale and the levels are fields of a fixed datum; here they are
parameters, and the levels $`q`, $`q'` are replaced by arbitrary sets of finite places.

[Columns]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Columns.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

namespace WeilData

variable (E) in
/-- The *translations* of a chain $`X_0, X_1, \ldots` of index types: families
$`x = (x_j)_{j \ge 0}` of finite adelic matrices of shape $`X_{j+1} \times X_j`, read as finite
adelic vectors on $`\operatorname{Hom}(X_j, X_{j+1})`. -/
abbrev ChainTranslation (X : ℕ → Type*) : Type _ :=
  ∀ j : ℕ, X (j + 1) × X j → 𝔸ᶠ[E]

variable {X : ℕ → Type*}

namespace ChainTranslation

/-- A translation {lean}`x` is *supported on* a set {lean}`S` of finite places if the projection of
every $`x_j` onto the places outside {lean}`S` is $`0`, that is, every $`x_j` vanishes at every
finite place outside {lean}`S`
({forward}`TauCeti.WeilData.ChainTranslation.isSupportedOn_iff_forall`). -/
def IsSupportedOn (S : Set (HeightOneSpectrum (𝓞 E))) (x : ChainTranslation E X) : Prop :=
  ∀ j, projectPlaces Sᶜ (x j) = 0

variable {a : 𝔸ᶠ[E]} {S S' : Set (HeightOneSpectrum (𝓞 E))} {x : ChainTranslation E X}

/-- Support on {lean}`S` is the vanishing of every $`x_j` after projecting onto the places outside
{lean}`S`. -/
theorem isSupportedOn_iff : IsSupportedOn S x ↔ ∀ j, projectPlaces Sᶜ (x j) = 0 :=
  Iff.rfl

/-- Support in coordinates: every $`x_j` vanishes at every finite place outside {lean}`S`. -/
theorem isSupportedOn_iff_forall : IsSupportedOn S x ↔ ∀ j k, ∀ v ∉ S, x j k v = 0 := by
  simp only [isSupportedOn_iff, funext_iff, FiniteAdeleRing.ext_iff, projectPlaces_apply,
    Pi.zero_apply, FiniteAdeleRing.zero_apply, ite_eq_right_iff, Set.mem_compl_iff]

/-- Support passes to a larger set of places. -/
theorem IsSupportedOn.mono (hx : IsSupportedOn S x) (hS : S ⊆ S') : IsSupportedOn S' x :=
  isSupportedOn_iff_forall.2 fun j k v hv ↦ isSupportedOn_iff_forall.1 hx j k v fun h ↦ hv (hS h)

/-- The zero translation is supported on every set of places. -/
@[simp]
theorem isSupportedOn_zero : IsSupportedOn S (0 : ChainTranslation E X) :=
  fun _ ↦ projectPlaces_zero _

/-- Every translation is supported on the set of all finite places. -/
@[simp]
theorem isSupportedOn_univ : IsSupportedOn Set.univ x := fun _ ↦ by
  rw [Set.compl_univ, projectPlaces_empty]

/-- A translation is supported on no place exactly when it is zero. -/
@[simp]
theorem isSupportedOn_empty_iff : IsSupportedOn ∅ x ↔ x = 0 := by
  simp only [isSupportedOn_iff, Set.compl_empty, projectPlaces_univ, funext_iff, Pi.zero_apply]

/-- A translation {lean}`x` is *admissible* for a finite adele {lean}`a` and a set {lean}`S` of
finite places if the projection of every $`a \cdot x_j` onto the places outside {lean}`S` is
integral, that is, every entry of every $`a \cdot x_j` is integral at every finite place outside
{lean}`S` ({forward}`TauCeti.WeilData.ChainTranslation.isAdmissible_iff_forall`). When every
$`X_{j+1} \times X_j` is finite this is membership of every $`a \cdot x_j` in the integral box
$`\operatorname{integralBox}(S^c)` ({forward}`TauCeti.WeilData.ChainTranslation.isAdmissible_iff`).
-/
def IsAdmissible (a : 𝔸ᶠ[E]) (S : Set (HeightOneSpectrum (𝓞 E))) (x : ChainTranslation E X) :
    Prop :=
  ∀ j, projectPlaces Sᶜ (a • x j) ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j)

/-- Admissibility is integrality of the projection of every $`a \cdot x_j` onto the places outside
{lean}`S`. -/
theorem isAdmissible_iff_projectPlaces :
    IsAdmissible a S x ↔
      ∀ j, projectPlaces Sᶜ (a • x j) ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j) :=
  Iff.rfl

/-- When every matrix index type $`X_{j+1} \times X_j` is finite, admissibility is membership of
every scaled matrix $`a \cdot x_j` in the integral box over the places outside {lean}`S`. -/
theorem isAdmissible_iff [∀ j, Finite (X (j + 1) × X j)] :
    IsAdmissible a S x ↔ ∀ j, a • x j ∈ integralBox (R := 𝓞 E) (K := E) Sᶜ :=
  forall_congr' fun j ↦ (mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ (a • x j)).symm

/-- Admissibility in coordinates: every entry of every $`a \cdot x_j` is integral at every finite
place outside {lean}`S`. -/
theorem isAdmissible_iff_forall :
    IsAdmissible a S x ↔ ∀ j k, ∀ v ∉ S, (a * x j k) v ∈ v.adicCompletionIntegers E := by
  simp only [IsAdmissible, mem_piIntegralAdeles, projectPlaces_eq_smul, Pi.smul_apply,
    smul_eq_mul, indicatorOne_mul_mem_integralAdeles_iff, Set.mem_compl_iff]

/-- For a scalar {lean}`δ` of {lean}`𝓞 E`, admissibility for {lean}`δ` and {lean}`S` is membership
of every $`x_j` in {name}`integralAfter`, the vectors {lean}`δ`-integral outside {lean}`S` used by
the standard data. -/
theorem isAdmissible_algebraMap_iff {δ : 𝓞 E} :
    IsAdmissible (algebraMap (𝓞 E) 𝔸ᶠ[E] δ) S x ↔
      ∀ j, x j ∈ integralAfter (𝓞 E) E (X (j + 1) × X j) δ S := by
  simp only [isAdmissible_iff_forall, mem_integralAfter, mem_sIntegralAdeles]
  -- The two sides differ only in the `𝓞 E`-algebra structure on `𝔸ᶠ[E]` behind `algebraMap`:
  -- `RingOfIntegers.instAlgebra` (through the `E`-algebra structure) on the left and
  -- `FiniteAdeleRing.instAlgebra_1` on the right. They agree definitionally.
  exact Iff.rfl

/-- Admissibility passes to a larger set of places. -/
theorem IsAdmissible.mono (hx : IsAdmissible a S x) (hS : S ⊆ S') : IsAdmissible a S' x :=
  isAdmissible_iff_forall.2 fun j k v hv ↦ isAdmissible_iff_forall.1 hx j k v fun h ↦ hv (hS h)

/-- A translation supported on {lean}`S` is admissible for {lean}`S` and every finite adele
{lean}`a`: outside {lean}`S` the projection of $`a \cdot x_j` is {lean}`a` times that of $`x_j`,
which is $`0`. -/
theorem IsSupportedOn.isAdmissible (hx : IsSupportedOn S x) (a : 𝔸ᶠ[E]) : IsAdmissible a S x :=
  isAdmissible_iff_forall.2 fun j k v hv ↦ by
    rw [FiniteAdeleRing.mul_apply, isSupportedOn_iff_forall.1 hx j k v hv, mul_zero]
    exact zero_mem _

/-- The zero translation is admissible for every finite adele and every set of places. -/
@[simp]
theorem isAdmissible_zero : IsAdmissible a S (0 : ChainTranslation E X) :=
  isSupportedOn_zero.isAdmissible a

/-- Every translation is admissible for the zero adele and every set of places. -/
@[simp]
theorem isAdmissible_zero_left : IsAdmissible 0 S x := by
  simp only [IsAdmissible, zero_smul, projectPlaces_zero, zero_mem, implies_true]

/-- Every translation is admissible for the set of all finite places. -/
@[simp]
theorem isAdmissible_univ : IsAdmissible a Set.univ x :=
  isSupportedOn_univ.isAdmissible a

/-- Admissibility for the empty set of places asks every scaled translation matrix $`a \cdot x j` to
be integral at all finite places. -/
@[simp]
theorem isAdmissible_empty_iff :
    IsAdmissible a ∅ x ↔ ∀ j, a • x j ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j) := by
  simp only [IsAdmissible, Set.compl_empty, projectPlaces_univ]

end ChainTranslation

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- The *translate of the integral vacuum* in position {name}`j`:
$`v_j(x) = \varrho_f(x_j)\, \mathrm{vac}^\circ`, for the integral vacuum $`\mathrm{vac}^\circ` of
scale {lean}`c` on $`\operatorname{Hom}(X_j, X_{j+1})` with signature {lean}`s j`. -/
noncomputable def chainTranslate (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    (x : ChainTranslation E X) (j : ℕ) [Fintype (X (j + 1) × X j)]
    [DecidableEq (X (j + 1) × X j)] : W.spaceOfData (s j) :=
  W.finHeisenbergOp (s j) (x j) (W.integralVacuum c (s j))

/-- The translate $`v_j(x)` is $`\varrho_f(x_j)\, \mathrm{vac}^\circ`. -/
theorem chainTranslate_def (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (x : ChainTranslation E X)
    (j : ℕ) [Fintype (X (j + 1) × X j)] [DecidableEq (X (j + 1) × X j)] :
    W.chainTranslate c s x j = W.finHeisenbergOp (s j) (x j) (W.integralVacuum c (s j)) :=
  (rfl)

/-- The translate by a translation whose matrix $`x_j` is integral is the integral vacuum
$`\mathrm{vac}^\circ`. -/
theorem chainTranslate_of_mem_piIntegralAdeles (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ)
    {x : ChainTranslation E X} {j : ℕ} [Fintype (X (j + 1) × X j)]
    [DecidableEq (X (j + 1) × X j)] (hx : x j ∈ piIntegralAdeles (𝓞 E) E (X (j + 1) × X j)) :
    W.chainTranslate c s x j = W.integralVacuum c (s j) := by
  rw [chainTranslate_def, integralVacuum_def, map_smul, W.finHeisenbergOp_dataVacuum (s j) hx]

/-- The translate by the zero translation is the integral vacuum $`\mathrm{vac}^\circ`. -/
@[simp]
theorem chainTranslate_zero (c : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (j : ℕ)
    [Fintype (X (j + 1) × X j)] [DecidableEq (X (j + 1) × X j)] :
    W.chainTranslate c s 0 j = W.integralVacuum c (s j) :=
  W.chainTranslate_of_mem_piIntegralAdeles c s (zero_mem _)

end WeilData

end TauCeti
