/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent pairs

A descent pair $`O` ({forward}`TauCeti.ThetaLift.DescentPair`) over a CM field $`E` with CM type
$`\Phi` consists of

* the level places: finite sets of chosen places $`C` and twist places $`Q` of $`E`, disjoint, with
  no level place equal to its own conjugate or to the conjugate of another;
* a hermitian space $`W` with an adelic frame, of rank $`r` (a finite type) and signs
  $`\varepsilon`, with a numbering of its basis vectors;
* an embedding {forward_lean}`r ↪ Fin n` into the basis of the definite space $`V = I_n`, with
  $`\operatorname{card} r < n`;
* column counts $`k^+(\tau, i)` and $`k^-(\tau, i)` at the infinite places $`\tau`, for heights
  $`0 < i < n`;
* a character $`\mu` of the norm-one ideles, trivial on the rational ones, of weight $`e_{\mu}` with
  tame part $`(\psi_w)` at the level places.

Attached to it are the level $`K_O` ({forward}`TauCeti.ThetaLift.DescentPair.levelGroup`), the
descent level {name}`TauCeti.ThetaLift.descentLevel` for the image of $`r` in the basis of $`V`,
with its character $`k \mapsto \prod_{w \in Q} \psi_w^{-1}(\det k_{w,00})`
({forward}`TauCeti.ThetaLift.DescentPair.levelChar`), the pullback along reduction of the residue
characters $`\psi_w^{-1} \circ \det \circ (\cdot)_{00}` on the block upper triangular groups at the
twist places ({forward}`TauCeti.ThetaLift.DescentPair.residueLevelChar`); the weight $`(c_O, e_O)`
with $`c_O(\tau, i) = k^+(\tau, i) + k^-(\tau, n - i)` and
$`e_O(\tau) = -\sum_{1 \le i < n} k^-(\tau, i)`; the representation
$`z \mapsto \rho_{c_O,e_O}(\operatorname{conj}(z))` of $`U(n)^{\Phi}` of this weight
({forward}`TauCeti.ThetaLift.DescentPair.weightRep`, an instance of
{name}`TauCeti.CMType.columnWeightRep`); the forms on $`V` of this weight, of level $`K_O` with this
character ({forward}`TauCeti.ThetaLift.DescentPair.formsV`); the doubled parameter $`l_O` of the
weight ({forward}`TauCeti.ThetaLift.DescentPair.paramV`); the parameters on $`W` that fit the pair
({forward}`TauCeti.ThetaLift.DescentPair.FitsParams`); the characters $`\nu_W = \upsilon^{r_-}` and
$`\nu_V = \mu \upsilon^{\lfloor n/2\rfloor}` ({forward}`TauCeti.ThetaLift.DescentPair.charW`,
{forward}`TauCeti.ThetaLift.DescentPair.charV`), read through their values $`\chi(\varpi_w) q^{m/2}`
at uniformisers ({name}`TauCeti.WeilData.frobeniusValue`); and the lift Hecke polynomials of forms
on $`V` ({forward}`TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial`), indexed by the split
places $`w` such that neither $`w` nor its conjugate is a level place
({forward}`TauCeti.ThetaLift.DescentPair.liftPlaces`), stated through the q-Pochhammer product
{name}`TauCeti.qPochhammer` and the reflected Hecke polynomial {name}`TauCeti.glnHeckePolynomial`.

## Main results

* {forward}`TauCeti.ThetaLift.DescentPair.paramV_eq`: $`l_O` is twice the Harish-Chandra parameter
  of $`\mu = \operatorname{columnEmbeddingWeight}(n, c_O, e_O)`, the highest weight of the Weyl
  modules from which {forward (full := TauCeti.ThetaLift.DescentPair.weightRep)}`weightRep` is
  built, before the pullback by entrywise conjugation.
* {forward}`TauCeti.ThetaLift.DescentPair.levelChar_eq_prod_residueLevelChar`: the level character
  is the product of the residue characters of the reductions at the twist places.
* {forward}`TauCeti.ThetaLift.DescentPair.FitsParams.numbering_injOn`,
  {forward}`TauCeti.ThetaLift.DescentPair.FitsParams.numbering_lt`: for a fitting parameter the
  numbering of the vectors of each sign is injective with values below the number of vectors of that
  sign, so a bijection onto an initial segment.
* {forward}`TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial.eq`: a nonzero form has the lift
  Hecke polynomial of at most one family $`z(w)` indexed by
  {forward (full := TauCeti.ThetaLift.DescentPair.liftPlaces)}`liftPlaces`, the split places $`w`
  such that neither $`w` nor its conjugate is a level place; there the Hecke polynomials are unique.

## Provenance

The definitions follow New.DescentPair, New.DescentPair.levelGroup,
New.DescentPair.residueLevelChar, New.DescentPair.levelChar, New.DescentPair.columnCount,
New.DescentPair.detExp, New.DescentPair.FormV, New.DescentPair.charW, New.DescentPair.charV,
New.DescentPair.HasLiftHeckePolynomial, New.DescentPair.paramV and New.DescentPair.FitsParams in the
file grh/src/New/UpperBound/Objects/AuxiliaryPair.lean of lsernau/grh-lean at revision 72fead1
(Apache 2.0, Copyright 2026 Anthropic, PBC). Here the level places are finite sets of places rather
than indexed families, the basis of $`V` is {forward_lean}`Fin n`, and the residue character is
applied directly on the level, as in {name}`TauCeti.ThetaLift.descentLevelChar`, and lives on the
twist places only ({forward}`TauCeti.ThetaLift.DescentPair.residueLevelChar`).
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Representation TauCeti.GlobalNumberFields
open TauCeti.DiscreteSeries
open scoped WithZero

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "E⁺" => maximalRealSubfield E
local notation "U" => MonoidHom.ker
  (ideleNormMap (maximalRealSubfield E) E : IdeleGroup (𝓞 E) E →* IdeleGroup (𝓞 E⁺) E⁺)

/-- The units of the residue field of `E` at a finite place `w`. -/
local notation "𝔽ˣ" w => (IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w))ˣ

/-- A descent pair: disjoint finite sets of chosen and twist places, none conjugate to itself or to
another; a hermitian space $`W` of rank {lean}`r` with signs, an embedding of the basis indices of
$`W` in those of $`V = I_n` with $`\operatorname{card} r < n`, and a numbering of the basis of $`W`;
column counts $`k^+` and $`k^-`, zero outside the heights $`0 < i < n`; and an automorphic character
$`\mu` of the norm-one ideles with weight $`e_{\mu}` and tame part $`(\psi_w)` at the level places,
read in the CM type {lean}`Φ`. -/
@[ext]
structure DescentPair (Φ : CMType E) (r : Type*) [Fintype r] [DecidableEq r] (n : ℕ) where
  /-- The chosen places $`C`. -/
  chosen : Finset (HeightOneSpectrum (𝓞 E))
  /-- The twist places $`Q`. -/
  twist : Finset (HeightOneSpectrum (𝓞 E))
  /-- No place is both chosen and a twist place. -/
  disjoint : Disjoint chosen twist
  /-- The conjugate of a level place is not a level place: no level place is fixed by
  conjugation, and no two are conjugate. -/
  conjPlace_notMem (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ chosen.disjUnion twist disjoint → w.conjPlace ∉ chosen.disjUnion twist disjoint
  /-- The signs $`\varepsilon` of the basis vectors of $`W`. -/
  signs : r → ℤˣ
  /-- The hermitian space $`W` with an adelic frame of signs $`\varepsilon`. -/
  space : FramedHermitianSpace E signs
  /-- The numbering of the basis vectors of $`W`. -/
  numbering : r → ℕ
  /-- The embedding of the basis indices of $`W` in those of $`V = I_n`. -/
  embedding : r ↪ Fin n
  /-- $`W` has smaller rank than $`V`. -/
  card_lt : Fintype.card r < n
  /-- $`k^+(\tau, i)`: the number of columns of height $`i` at $`\tau` for the sign $`1`. -/
  colsPlus : InfinitePlace E → ℕ → ℕ
  /-- $`k^-(\tau, i)`: the number of columns of height $`i` at $`\tau` for the sign $`-1`. -/
  colsMinus : InfinitePlace E → ℕ → ℕ
  /-- $`k^+(\tau, i) = 0` unless $`0 < i < n`. -/
  colsPlus_eq_zero_of_notMem (τ : InfinitePlace E) {i : ℕ} : i ∉ Set.Ioo 0 n → colsPlus τ i = 0
  /-- $`k^-(\tau, i) = 0` unless $`0 < i < n`. -/
  colsMinus_eq_zero_of_notMem (τ : InfinitePlace E) {i : ℕ} : i ∉ Set.Ioo 0 n → colsMinus τ i = 0
  /-- The character $`\mu` of the norm-one ideles. -/
  character : U →ₜ* Circle
  /-- $`\mu` is trivial on the rational norm-one ideles. -/
  apply_principal (x : U) (hx : x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) : character x = 1
  /-- The weight $`e_{\mu}` of $`\mu`. -/
  weight : InfinitePlace E → ℤ
  /-- The tame part $`(\psi_w)` of $`\mu` at the level places. -/
  tamePart (w : chosen.disjUnion twist disjoint) : (𝔽ˣ w.val) →* Circle
  /-- $`\mu` has weight $`e_{\mu}` and tame part $`(\psi_w)`. -/
  hasWeightTamePart : Φ.HasWeightTamePart weight tamePart character

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-! ### The level and its character -/

/-- The level places: the chosen places and the twist places. -/
def levelPlaces : Finset (HeightOneSpectrum (𝓞 E)) := O.chosen.disjUnion O.twist O.disjoint

/-- The level places are the disjoint union of the chosen places and the twist places, the
index set of {name}`tamePart`. -/
theorem levelPlaces_def : O.levelPlaces = O.chosen.disjUnion O.twist O.disjoint :=
  (rfl)

/-- A level place is a chosen place or a twist place. -/
@[simp]
theorem mem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ O.levelPlaces ↔ w ∈ O.chosen ∨ w ∈ O.twist :=
  Finset.mem_disjUnion

/-- The conjugate of a level place is not a level place. -/
theorem conjPlace_notMem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.levelPlaces) :
    w.conjPlace ∉ O.levelPlaces :=
  O.conjPlace_notMem w (O.levelPlaces_def ▸ hw)

/-- A level place is split: it is not its own conjugate. -/
theorem conjPlace_ne_of_mem_levelPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.levelPlaces) :
    w.conjPlace ≠ w :=
  fun h ↦ O.conjPlace_notMem_levelPlaces hw (by rwa [h])

/-- The tame part $`\psi_w` of $`\mu` at a twist place {lean}`w`. -/
def twistTamePart (w : O.twist) : (𝔽ˣ w.val) →* Circle :=
  O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inr w.prop)⟩

/-- $`\psi_w` at a twist place is the tame part at {lean}`w` as a level place. -/
theorem twistTamePart_def (w : O.twist) :
    O.twistTamePart w = O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inr w.prop)⟩ :=
  (rfl)

open Classical in
/-- The level $`K_O`: the integral points whose reductions fix the basis vectors of $`V` indexed by
the image of {lean}`r` at the chosen places, and preserve the span of the other basis vectors at the
twist places. -/
abbrev levelGroup : Subgroup (finiteAdelicUnitaryGroup E (Fin n)) :=
  descentLevel O.chosen O.twist (Set.range O.embedding)

open Classical in
/-- The character $`k \mapsto \prod_{w \in Q} \psi_w^{-1}(\det k_{w,00})` of the level, where
$`k_{w,00}` is the diagonal block, on the basis vectors indexed by the image of {lean}`r`, of the
reduction of $`k` at $`w`. -/
def levelChar : O.levelGroup →* ℂ :=
  descentLevelChar fun w ↦ Circle.coeHom.comp (O.twistTamePart w)⁻¹

open Classical in
/-- The value of the level character is the product over the twist places of $`\psi_w^{-1}` of the
determinant of the diagonal block indexed by the image of {lean}`r`. -/
@[simp]
theorem levelChar_apply (k : O.levelGroup) :
    O.levelChar k = ∏ w : O.twist, ((O.twistTamePart w)⁻¹ (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock (descentLabel (Set.range O.embedding)) true
        (columnFixingLevelResidue w k))) : ℂ) := by
  rw [levelChar, descentLevelChar_apply]
  -- Mathlib's `Circle.coeHom_apply` is stated on `Submonoid.unitSphere ℂ`, the type underlying
  -- `Circle`, so `simp` does not fire on it; it applies by unification.
  exact Finset.prod_congr rfl fun w _ ↦ Circle.coeHom_apply _

open Classical in
/-- The residue character $`\psi_w^{-1}(\det k_{00})` at a twist place {lean}`w`, on the block upper
triangular group over the residue field at {lean}`w` (the residue factor of {name}`levelGroup` at
{lean}`w`), with $`k_{00}` the diagonal block indexed by the image of {lean}`r`. -/
def residueLevelChar (w : O.twist) : blockTriangularGroup (IsLocalRing.ResidueField
    (w.val.adicCompletionIntegers E)) (descentLabel (Set.range O.embedding)) →* ℂ :=
  (Circle.coeHom.comp (O.twistTamePart w)⁻¹).comp (GeneralLinearGroup.det.comp
    (BlockTriangularGroup.diagBlock (descentLabel (Set.range O.embedding)) true))

open Classical in
/-- The residue character at a twist place is $`\psi_w^{-1}` of the determinant of the diagonal
block indexed by the image of {lean}`r`. -/
@[simp]
theorem residueLevelChar_apply (w : O.twist) (k : blockTriangularGroup (IsLocalRing.ResidueField
    (w.val.adicCompletionIntegers E)) (descentLabel (Set.range O.embedding))) :
    O.residueLevelChar w k = ((O.twistTamePart w)⁻¹ (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock (descentLabel (Set.range O.embedding)) true k)) : ℂ) := by
  rw [residueLevelChar, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply]
  -- As in `levelChar_apply`, `Circle.coeHom_apply` applies by unification, not by `simp`.
  exact Circle.coeHom_apply _

/-- The level character is the pullback along reduction of the residue characters: its value is
the product over the twist places of the residue characters of the reductions. -/
theorem levelChar_eq_prod_residueLevelChar (k : O.levelGroup) :
    O.levelChar k = ∏ w : O.twist, O.residueLevelChar w (columnFixingLevelResidue w k) := by
  simp only [levelChar_apply, residueLevelChar_apply]

/-! ### The weight, the forms on $`V` and the doubled parameter -/

/-- The column counts $`c_O(\tau, i) = k^+(\tau, i) + k^-(\tau, n - i)` of the weight of the forms
on $`V`. -/
def columnWeight (τ : InfinitePlace E) (i : ℕ) : ℕ := O.colsPlus τ i + O.colsMinus τ (n - i)

/-- $`c_O(\tau, i) = k^+(\tau, i) + k^-(\tau, n - i)`. -/
theorem columnWeight_def (τ : InfinitePlace E) (i : ℕ) :
    O.columnWeight τ i = O.colsPlus τ i + O.colsMinus τ (n - i) :=
  (rfl)

/-- The power $`e_O(\tau) = -\sum_{1 \le i < n} k^-(\tau, i)` of the determinant in the weight of
the forms on $`V`. -/
def detWeight (τ : InfinitePlace E) : ℤ := -∑ i ∈ Finset.Ico 1 n, (O.colsMinus τ i : ℤ)

/-- $`e_O(\tau) = -\sum_{1 \le i < n} k^-(\tau, i)`. -/
theorem detWeight_def (τ : InfinitePlace E) :
    O.detWeight τ = -∑ i ∈ Finset.Ico 1 n, (O.colsMinus τ i : ℤ) :=
  (rfl)

/-- The representation $`z \mapsto \rho_{c_O,e_O}(\operatorname{conj}(z))` of $`U(n)^{\Phi}` of
weight $`(c_O, e_O)`. -/
abbrev weightRep :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (columnEmbeddingWeight n O.columnWeight O.detWeight).CoefficientSpace :=
  Φ.columnWeightRep n O.columnWeight O.detWeight

/-- The forms on $`V = I_n` of the pair: the algebraic forms of weight $`(c_O, e_O)` of level $`K_O`
with the character of the pair. -/
abbrev formsV :
    Submodule ℂ (coindV (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel O.weightRep O.levelGroup
    O.levelChar

/-- The doubled Harish-Chandra parameter $`l_O` of the weight $`(c_O, e_O)` on $`V`: at {lean}`τ`,
the entry at {lean}`i` is $`2 \mu_i + n - 1 - 2 i` for the highest weight $`\mu` of
$`(c_O(\tau), e_O(\tau))`. -/
def paramV (τ : InfinitePlace E) (i : Fin n) : ℤ :=
  doubledHCParameter n (O.columnWeight τ) (O.detWeight τ) i

/-- The parameter $`l_O` lists the doubled Harish-Chandra parameter of $`(c_O, e_O)`. -/
theorem isDoubledHCParameter_paramV (τ : InfinitePlace E) :
    IsDoubledHCParameter (O.columnWeight τ) (O.detWeight τ) (O.paramV τ) :=
  isDoubledHCParameter_doubledHCParameter n (O.columnWeight τ) (O.detWeight τ)

/-- $`l_O` is twice the Harish-Chandra parameter $`\mu + \rho` of
$`\mu = \operatorname{columnEmbeddingWeight}(n, c_O, e_O)`, the highest weight of the Weyl module
from which {name}`weightRep` is built, before the pullback by entrywise conjugation:
$`l_{O,\tau,i} = 2 \mu_{\tau,i} + n - 1 - 2 i`. -/
theorem paramV_eq (τ : InfinitePlace E) (i : Fin n) :
    O.paramV τ i =
      2 * (columnEmbeddingWeight n O.columnWeight O.detWeight τ).val i + n - 1 - 2 * i := by
  rw [paramV, columnEmbeddingWeight_apply_coe, doubledHCParameter_def]

/-! ### Parameters that fit the pair -/

/-- The number $`r_-` of basis vectors of $`W` of sign $`-1`. -/
def negCount : ℕ := Fintype.card {c // O.signs c = -1}

/-- $`r_-` is the number of basis vectors of sign $`-1`. -/
theorem negCount_def : O.negCount = Fintype.card {c // O.signs c = -1} :=
  (rfl)

/-- A doubled parameter {lean}`l` on $`W` fits the pair: at every infinite place $`\tau`, {lean}`l`
(signs $`\varepsilon`) and $`l_O` (signs $`1`) satisfy the block rule for the weights $`r_-` and
$`\lfloor n/2\rfloor + e_{\mu}(\tau)`, with the gap $`500 (\operatorname{card} r + n)^3`; the
numbering lists the basis vectors of each sign by decreasing $`\pm l`; and $`k^{\pm}(\tau, i) = 0`
for $`i` above the number of signs $`\pm1` of $`W`. -/
structure FitsParams (l : InfinitePlace E → r → ℤ) : Prop where
  /-- {lean}`l` and $`l_O` correspond at every infinite place. -/
  isBlockRule (τ : InfinitePlace E) :
    IsBlockRule (500 * (Fintype.card r + n) ^ 3) O.signs 1 O.negCount
      ((n / 2 : ℕ) + O.weight τ) (l τ) (O.paramV τ)
  /-- The vectors of each sign $`\pm1` are numbered from $`0` by decreasing $`\pm l`. -/
  numbering_eq (τ : InfinitePlace E) (c : r) :
    O.numbering c = (Finset.univ.filter fun c' : r ↦
      O.signs c' = O.signs c ∧ (O.signs c : ℤ) * l τ c < (O.signs c : ℤ) * l τ c').card
  /-- $`k^+(\tau, i) = 0` above the number of signs $`1` of $`W`. -/
  colsPlus_eq_zero (τ : InfinitePlace E) (i : ℕ) :
    Fintype.card {c // O.signs c = 1} < i → O.colsPlus τ i = 0
  /-- $`k^-(\tau, i) = 0` above the number $`r_-` of signs $`-1` of $`W`. -/
  colsMinus_eq_zero (τ : InfinitePlace E) (i : ℕ) : O.negCount < i → O.colsMinus τ i = 0

namespace FitsParams

variable {O} {l : InfinitePlace E → r → ℤ}

/-- For a fitting parameter, of two vectors of the same sign $`\varepsilon`, the one with the larger
$`\varepsilon l` at some place has the smaller number. -/
theorem numbering_lt_numbering (h : O.FitsParams l) (τ : InfinitePlace E) {c d : r}
    (hcd : O.signs c = O.signs d) (hlt : (O.signs c : ℤ) * l τ c < (O.signs c : ℤ) * l τ d) :
    O.numbering d < O.numbering c := by
  rw [h.numbering_eq τ c, h.numbering_eq τ d, ← hcd]
  -- The vectors above `d` are those above `c` that lie above `d`; `d` itself is not one of them.
  have hsub : Finset.univ.filter (fun c' : r ↦ O.signs c' = O.signs c ∧
        (O.signs c : ℤ) * l τ d < (O.signs c : ℤ) * l τ c') =
      (Finset.univ.filter fun c' : r ↦ O.signs c' = O.signs c ∧
        (O.signs c : ℤ) * l τ c < (O.signs c : ℤ) * l τ c').filter
          fun c' ↦ (O.signs c : ℤ) * l τ d < (O.signs c : ℤ) * l τ c' := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun c' _ ↦
      ⟨fun h ↦ ⟨⟨h.1, hlt.trans h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [hsub]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr
    ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd.symm, hlt⟩, lt_irrefl _⟩)

/-- For a fitting parameter, distinct vectors of the same sign have distinct numbers. -/
theorem numbering_injOn (h : O.FitsParams l) (ε : ℤˣ) :
    Set.InjOn O.numbering {c | O.signs c = ε} := by
  intro c hc d hd hn
  have hcd : O.signs c = O.signs d := hc.trans hd.symm
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace E))
  by_contra hne
  have hl : (O.signs c : ℤ) * l τ c ≠ (O.signs c : ℤ) * l τ d := fun e ↦
    hne ((h.isBlockRule τ).left.injective (mul_left_cancel₀ (O.signs c).ne_zero e))
  rcases hl.lt_or_gt with hlt | hlt
  · exact (h.numbering_lt_numbering τ hcd hlt).ne' hn
  · exact (h.numbering_lt_numbering τ hcd.symm (by rwa [hcd] at hlt)).ne hn

/-- For a fitting parameter, the number of a vector is less than the number of vectors of its
sign. -/
theorem numbering_lt (h : O.FitsParams l) (c : r) :
    O.numbering c < Fintype.card {c' // O.signs c' = O.signs c} := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace E))
  rw [h.numbering_eq τ c, Fintype.card_subtype, ← Finset.filter_filter]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨c, by simp, lt_irrefl _⟩)

end FitsParams

/-! ### The characters of $`W` and $`V` and the lift Hecke polynomials -/

/-- The character $`\nu_W = \upsilon^{r_-}` of the norm-one ideles, for $`\upsilon` the splitting
character of the Weil data. -/
def charW (D : WeilData Φ) : normOneIdeles E⁺ E →ₜ* Circle :=
  HeckeCharacter.normOneRestriction D.υ ^ O.negCount

/-- $`\nu_W(x) = \upsilon(x)^{r_-}`. -/
@[simp]
theorem charW_apply (D : WeilData Φ) (x : normOneIdeles E⁺ E) :
    O.charW D x = HeckeCharacter.normOneRestriction D.υ x ^ O.negCount :=
  pow_apply _ _ _

/-- The character $`\nu_V = \mu \upsilon^{\lfloor n/2\rfloor}` of the norm-one ideles, the rank
twist of $`\mu`. -/
def charV (D : WeilData Φ) : normOneIdeles E⁺ E →ₜ* Circle :=
  O.character.comp (normOneIdelesEquivKer E⁺ E).toContinuousMonoidHom *
    HeckeCharacter.normOneRestriction D.υ ^ (n / 2)

/-- $`\nu_V(x) = \mu(x) \upsilon(x)^{\lfloor n/2\rfloor}`. -/
@[simp]
theorem charV_apply (D : WeilData Φ) (x : normOneIdeles E⁺ E) :
    O.charV D x = O.character (normOneIdelesEquivKer E⁺ E x) *
      HeckeCharacter.normOneRestriction D.υ x ^ (n / 2) := by
  simp only [charV, mul_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom, pow_apply]

/-- The places at which the lift Hecke polynomials are read: the split places $`w` such that
neither $`w` nor its conjugate is a level place. -/
def liftPlaces : Set (HeightOneSpectrum (𝓞 E)) :=
  {w | w.conjPlace ≠ w ∧ w ∉ O.levelPlaces ∧ w.conjPlace ∉ O.levelPlaces}

/-- A place is in {name}`liftPlaces` when it is split and neither it nor its conjugate is a level
place. -/
@[simp]
theorem mem_liftPlaces {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ O.liftPlaces ↔ w.conjPlace ≠ w ∧ w ∉ O.levelPlaces ∧ w.conjPlace ∉ O.levelPlaces :=
  Iff.rfl

/-- A place of {name}`liftPlaces` is split. -/
theorem conjPlace_ne_of_mem_liftPlaces {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ O.liftPlaces) :
    w.conjPlace ≠ w :=
  (O.mem_liftPlaces.mp hw).1

/-- A form {lean}`y` on $`V` has the lift Hecke polynomial of {lean}`z`: at every place $`w` of
{name}`liftPlaces` (split, with neither $`w` nor its conjugate a level place), {lean}`y` is
spherical at $`w`, and for every $`T \in \mathbb{C}` the operator
$`\sum_{0 \le i \le n} (-T)^i q^{i(i-1)/2} T_{w,i}` acts on {lean}`y` by
$`(\nu T; q)_{n - \operatorname{card} r} \cdot H_{z(w)}(q^{n - \operatorname{card} r} \nu / \nu' \cdot T)`.
Here $`(x; q)_m` is the q-Pochhammer product {name}`qPochhammer`,
$`H_{z(w)}(X) = \sum_{0 \le i \le \operatorname{card} r} (-X)^i q^{i(i-1)/2} z_i(w)` is the
reflected {name}`glnHeckePolynomial`, $`q` is the norm of $`w`, and $`\nu`, $`\nu'` are the
Frobenius values ({name}`TauCeti.WeilData.frobeniusValue`) of $`\nu_W` in rank
$`\operatorname{card} r` and $`\nu_V` in rank {lean}`n` at the given uniformiser $`\varpi_w`. -/
def HasLiftHeckePolynomial (D : WeilData Φ)
    (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)})
    (y : O.formsV) (z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ) : Prop :=
  ∀ w : O.liftPlaces,
    let π := coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
      ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
    let hw := O.conjPlace_ne_of_mem_liftPlaces w.prop
    let q : ℂ := Nat.card (𝓞 E ⧸ w.val.asIdeal)
    let ν := D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val)
    let ν' := D.frobeniusValue (O.charV D) n w.val (ϖ w.val)
    y.val ∈ π.splitSphericalVectors w.val hw ∧ ∀ T : ℂ,
      glnHeckePolynomialOperator q (fun i : Fin (n + 1) ↦ π.splitHeckeOperator w.val hw i) T
          y.val =
        (qPochhammer (ν * T) q (n - Fintype.card r) *
          ((glnHeckePolynomial (Fintype.card r) q (z w)).reflect (Fintype.card r)).eval
            (q ^ (n - Fintype.card r) * ν / ν' * T)) • y.val

/-- The defining property of {name}`HasLiftHeckePolynomial`. -/
theorem hasLiftHeckePolynomial_iff (D : WeilData Φ)
    (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)})
    (y : O.formsV) (z : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ) :
    O.HasLiftHeckePolynomial D ϖ y z ↔ ∀ w : O.liftPlaces,
      let π := coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)
      let hw := O.conjPlace_ne_of_mem_liftPlaces w.prop
      let q : ℂ := Nat.card (𝓞 E ⧸ w.val.asIdeal)
      let ν := D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val)
      let ν' := D.frobeniusValue (O.charV D) n w.val (ϖ w.val)
      y.val ∈ π.splitSphericalVectors w.val hw ∧ ∀ T : ℂ,
        glnHeckePolynomialOperator q (fun i : Fin (n + 1) ↦ π.splitHeckeOperator w.val hw i) T
            y.val =
          (qPochhammer (ν * T) q (n - Fintype.card r) *
            ((glnHeckePolynomial (Fintype.card r) q (z w)).reflect (Fintype.card r)).eval
              (q ^ (n - Fintype.card r) * ν / ν' * T)) • y.val :=
  Iff.rfl

namespace HasLiftHeckePolynomial

variable {O}

open Polynomial in
/-- A nonzero form on $`V` determines its lift Hecke polynomial at each place of {name}`liftPlaces`:
if $`y \ne 0` has the lift Hecke polynomials of {lean}`z` and {lean}`z'`, then $`z(w) = z'(w)` for
every split place {lean}`w` such that neither {lean}`w` nor its conjugate is a level place. -/
theorem apply_eq {D : WeilData Φ}
    {ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)}}
    {y : O.formsV} {z z' : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ}
    (h : O.HasLiftHeckePolynomial D ϖ y z) (h' : O.HasLiftHeckePolynomial D ϖ y z') (hy : y ≠ 0)
    (w : O.liftPlaces) : z w = z' w := by
  set q : ℂ := ((Nat.card (𝓞 E ⧸ w.val.asIdeal) : ℕ) : ℂ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr w.val.natCard_quotient_ne_zero
  set ν := D.frobeniusValue (O.charW D) (Fintype.card r) w.val (ϖ w.val)
  set a := q ^ (n - Fintype.card r) * ν / D.frobeniusValue (O.charV D) n w.val (ϖ w.val)
  have ha : a ≠ 0 := div_ne_zero
    (mul_ne_zero (pow_ne_zero _ hq) (D.frobeniusValue_ne_zero _ _ _ _))
    (D.frobeniusValue_ne_zero _ _ _ _)
  -- The two eigenvalue polynomials `(ν X; q)_m · H_{z(w)}(a X)` agree at every `T`.
  let F (t : Fin (Fintype.card r + 1) → ℂ) : ℂ[X] :=
    qPochhammer (C ν * X) (C q) (n - Fintype.card r) *
      ((glnHeckePolynomial (Fintype.card r) q t).reflect (Fintype.card r)).comp (C a * X)
  have hF : F (z w) = F (z' w) := Polynomial.funext fun T ↦ by
    simp only [F, eval_mul, eval_qPochhammer, eval_comp, eval_C, eval_X]
    exact smul_left_injective ℂ (fun h0 ↦ hy (Subtype.ext h0))
      (((h w).2 T).symm.trans ((h' w).2 T))
  have hA : qPochhammer (C ν * X) (C q) (n - Fintype.card r) ≠ 0 := fun h0 ↦ by
    simpa [eval_qPochhammer, qPochhammer_zero_left] using congrArg (eval 0) h0
  have hP := mul_left_cancel₀ hA hF
  simp only [reflect_glnHeckePolynomial_comp_C_mul_X] at hP
  funext i
  have hi := congrArg (fun p : ℂ[X] ↦ p.coeff i) hP
  simp only [coeff_reflect_glnHeckePolynomial] at hi
  exact mul_left_cancel₀ (pow_ne_zero _ ha) (mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hq)) hi)

/-- A nonzero form on $`V` has the lift Hecke polynomial of at most one family {lean}`z` on
{name}`liftPlaces`. -/
theorem eq {D : WeilData Φ}
    {ϖ : ∀ w : HeightOneSpectrum (𝓞 E), {π : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)}}
    {y : O.formsV} {z z' : O.liftPlaces → Fin (Fintype.card r + 1) → ℂ}
    (h : O.HasLiftHeckePolynomial D ϖ y z) (h' : O.HasLiftHeckePolynomial D ϖ y z')
    (hy : y ≠ 0) : z = z' :=
  funext (h.apply_eq h' hy)

end HasLiftHeckePolynomial

end DescentPair

end TauCeti.ThetaLift
