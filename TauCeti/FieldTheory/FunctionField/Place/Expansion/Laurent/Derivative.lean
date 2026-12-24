/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import TauCeti.FieldTheory.FunctionField.Frobenius
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Expansion
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.ChangeOfUniformizer
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.CoefficientField
import scripts.DocRoles

set_option doc.verso true

/-!
# Laurent expansions of derivatives, and residues of differentials

Let $`P` be a rational place of $`F / k` and let $`t` have order one at $`P`, with $`F` separable
over $`k(t)`. Differentiation with respect to $`t` ({name}`TauCeti.derivativeOfSeparating`) is then
compatible with Laurent expansion in $`t`: the expansion of $`dz/dt` is the formal derivative of the
expansion of $`z`. Both sides are $`k`-derivations of $`F` into $`k((T))` taking $`t` to $`1`, and a
derivation of $`F` is determined by its value at a separating element
({name}`Derivation.apply_eq_derivativeOfSeparating_smul`).

This identifies the function-field derivative $`ds/dt` with the series $`s'(T)` used in the
change-of-uniformizer formula ({name}`TauCeti.Place.residue_eq_residue_mul`), giving Stichtenoth's
transformation formula $`\operatorname{res}_{P,s}(z) = \operatorname{res}_{P,t}(z \cdot ds/dt)` for
two uniformizers $`s` and $`t` (Proposition 4.2.9). It holds in every characteristic.

The formula makes the residue of a Kähler differential well defined (Definition 4.2.10). Writing
$`\omega = z dt`, the residue $`\operatorname{res}_P(\omega) := \operatorname{res}_{P,t}(z)` does
not depend on the separating uniformizer $`t`, since $`z dt = (z \cdot dt/ds) ds`. An exact
differential $`dy` has residue zero, because the formal derivative of a Laurent series has no
$`T^{-1}` term.

Over a perfect field every prime element of a place is separating
({name}`TauCeti.Place.transcendental_and_isSeparable_adjoin_of_ord_eq_one`), so the residue of a
differential at a rational place needs no choice of uniformizer at all:
{forward}`TauCeti.Place.kaehlerResidueOfPerfectField` computes it with any prime element.

The compatibility of expansions with derivatives holds for every $`k`-algebra map $`F \to A((X))`
sending $`t` to $`X` ({forward}`TauCeti.algHom_derivativeOfSeparating`), so it also holds at a place
of any degree whose residue field $`F_P` is separable over $`k`, for the expansion with coefficients
in $`F_P` ({name}`TauCeti.Place.laurentSeriesExpansionResidueField`).

The derivation $`z \mapsto (e z)'` of such an expansion $`e` sends $`t` to $`1`, so $`dt \ne 0` in
$`\Omega_{F/k}` ({name}`TauCeti.D_ne_zero_of_algHom_laurentSeries`). Hence at a place whose residue
field is separable over $`k` every uniformizer has a nonzero differential, over any constant field
({forward}`TauCeti.Place.D_ne_zero_of_ord_eq_one`). When $`F / k` has a separating element, the
Kähler differentials form a line, and so every uniformizer at such a place is separating
({forward}`TauCeti.Place.isSeparable_adjoin_of_ord_eq_one`). This needs no perfect constant field:
over an imperfect field it supplies separating uniformizers wherever the residue field is separable.

The compatibility of expansions with derivatives gives the order of a derivative at such a place:
if $`z` vanishes to order at least $`m` at $`P`, then $`dz/dt \equiv m z / t` modulo functions
vanishing to order at least $`m`, and iterating, $`d^iz/dt^i` is congruent to
$`m (m - 1) \cdots (m - i + 1) z / t^i`. In particular, for a separating uniformizer $`t` at such a
place $`P`, $`dz/dt` is integral at $`P` whenever $`z` is. This is the local input for computing
orders of Wronskians, and for comparing regular Kähler differentials with regular Weil
differentials.

The transformation formula and the residue of a differential also carry over to a place $`P` of
arbitrary degree whose residue field $`F_P` is separable over $`k`, with Laurent expansions and
residues taking values in $`F_P` ({name}`TauCeti.Place.laurentSeriesExpansionResidueField`,
{name}`TauCeti.Place.residueResidueField`). The residue $`\operatorname{res}_P(\omega) \in F_P` of a
Kähler differential is again well defined, and so is its trace
$`\operatorname{Tr}_{F_P/k} \operatorname{res}_P(\omega) \in k`, the $`k`-valued residue at a place
of higher degree (Stichtenoth, Remark 4.3.7). At a rational place the latter is the residue
{forward}`TauCeti.Place.kaehlerResidue`.

## Main definitions

* {forward}`TauCeti.Place.kaehlerResidue`: the residue $`\operatorname{res}_P(\omega)` of a Kähler
  differential $`\omega` at a rational place, computed with a separating uniformizer.
* {forward}`TauCeti.Place.kaehlerResidueOfPerfectField`: the residue $`\operatorname{res}_P(\omega)`
  at a rational place of a function field over a perfect field, with no uniformizer in its
  signature.
* {forward}`TauCeti.Place.kaehlerResidueResidueField`: the residue
  $`\operatorname{res}_P(\omega) \in F_P` at a place with separable residue field, computed with a
  separating uniformizer.
* {forward}`TauCeti.Place.kaehlerTraceResidue`: its trace
  $`\operatorname{Tr}_{F_P/k} \operatorname{res}_P(\omega) \in k`.

## Main results

* {forward}`TauCeti.algHom_derivativeOfSeparating`: a $`k`-algebra map $`F \to A((X))` sending $`t`
  to $`X` carries $`dz/dt` to the formal derivative.
* {forward}`TauCeti.Place.D_ne_zero_of_ord_eq_one`: a uniformizer at a place with separable residue
  field has a nonzero differential.
* {forward}`TauCeti.Place.isSeparable_adjoin_of_ord_eq_one`: *every uniformizer at a place with
  separable residue field is separating*, when $`F / k` has a separating element.
* {forward}`TauCeti.Place.laurentSeriesExpansion_derivativeOfSeparating`: the Laurent expansion of
  $`dz/dt` in $`t` is the derivative of the Laurent expansion of $`z`.
* {forward}`TauCeti.Place.residue_eq_residue_mul_derivativeOfSeparating`: *the transformation
  formula* $`\operatorname{res}_{P,s}(z) = \operatorname{res}_{P,t}(z \cdot ds/dt)`.
* {forward}`TauCeti.Place.residue_derivativeOfSeparating`: $`\operatorname{res}_{P,t}(dy/dt) = 0`.
* {forward}`TauCeti.Place.laurentSeriesExpansionResidueField_derivativeOfSeparating`: at a place
  with separable residue field, the Laurent expansion of $`dz/dt` with coefficients in $`F_P` is the
  derivative of the Laurent expansion of $`z`.
* {forward}`TauCeti.Place.derivativeOfSeparating_mem_integers`: for a separating uniformizer $`t` at
  a place $`P` with separable residue field, $`dz/dt` is integral at $`P` whenever $`z` is.
* {forward}`TauCeti.Place.iterate_derivativeOfSeparating_sub_zsmul_mem_filtration`: if $`z` vanishes
  to order at least $`m`, then $`d^iz/dt^i \equiv m (m - 1) \cdots (m - i + 1) z / t^i` modulo order
  $`m - i + 1`.
* {forward}`TauCeti.Place.normalized_entry_sub_mem_filtration_one`: normalizing the $`i`-th iterated
  derivative of a nonzero $`f` by $`t^i / f` gives
  $`\operatorname{descPochhammer}_{\mathbb{Z}}(i)(\operatorname{ord}(f))` modulo the maximal ideal.
* {forward}`TauCeti.Place.kaehlerResidue_eq_kaehlerResidue`: the residue of a differential is
  independent of the uniformizer used to compute it.
* {forward}`TauCeti.Place.kaehlerResidue_D`: exact differentials have residue zero.
* {forward}`TauCeti.Place.kaehlerResidueOfPerfectField_smul_D`: over a perfect field,
  $`\operatorname{res}_P(z dt)` is $`\operatorname{res}_{P,t}(z)` for every prime element $`t`.
* {forward}`TauCeti.Place.residueResidueField_eq_residueResidueField_mul_derivativeOfSeparating`:
  the transformation formula at a place with separable residue field.
* {forward}`TauCeti.Place.kaehlerResidueResidueField_eq_kaehlerResidueResidueField` and
  {forward}`TauCeti.Place.kaehlerTraceResidue_eq_kaehlerTraceResidue`: there too, the residue of a
  differential is independent of the uniformizer used to compute it.
* {forward}`TauCeti.Place.kaehlerTraceResidue_eq_kaehlerResidue`: at a rational place the
  $`k`-valued residue is {forward}`TauCeti.Place.kaehlerResidue`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Section IV.2, Proposition 4.2.9 and Definition 4.2.10, and Remark 4.3.7.
-/

public section

open scoped LaurentSeries IntermediateField

open KaehlerDifferential

namespace TauCeti

/-- *Laurent expansions of derivatives.* Let {lean}`t` be a separating element of $`F / k` and let
$`e : F \to A((X))` be a {lean}`k`-algebra map into Laurent series over a {lean}`k`-algebra
{lean}`A` with $`e(t) = X`. Then {lean}`e` carries $`dz/dt` to the formal derivative of {lean}`e z`.
-/
theorem algHom_derivativeOfSeparating {k F A : Type*} [Field k] [Field F] [Algebra k F]
    [CommRing A] [Algebra k A] {t : F} (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    {e : F →ₐ[k] LaurentSeries A} (he : e t = HahnSeries.single 1 1) (z : F) :
    e (derivativeOfSeparating htr z) = LaurentSeries.derivative A (e z) := by
  -- `dz = (dz/dt) dt`, and the expansion of `t` has derivative `(X)' = 1`.
  rw [derivative_algHom_eq_mul_of_D_eq_smul (derivativeOfSeparating_smul_D htr z).symm, he]
  simp

namespace Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (P : Place k F) {s t : F} (hP : P.degree = 1) (ht : P.ord t = 1)

section Expansion

variable (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]

/-- *The Laurent expansion of a derivative.* At a rational place {lean}`P` at which the separating
element {lean}`t` has order one, the Laurent expansion in {lean}`t` of $`dz/dt` is the formal
derivative of the Laurent expansion of {lean}`z`. -/
theorem laurentSeriesExpansion_derivativeOfSeparating (z : F) :
    P.laurentSeriesExpansion hP ht (derivativeOfSeparating htr z) =
      LaurentSeries.derivative k (P.laurentSeriesExpansion hP ht z) :=
  algHom_derivativeOfSeparating htr (P.laurentSeriesExpansion_uniformizer hP ht) z

/-- *Stichtenoth's transformation formula*
$`\operatorname{res}_{P,s}(z) = \operatorname{res}_{P,t}(z \cdot ds/dt)` for two uniformizers
{lean}`s` and {lean}`t` at a rational place, with {lean}`t` separating (Proposition 4.2.9). -/
theorem residue_eq_residue_mul_derivativeOfSeparating (hs : P.ord s = 1) (z : F) :
    P.residue hP hs z = P.residue hP ht (z * derivativeOfSeparating htr s) :=
  P.residue_eq_residue_mul hP ht hs (P.laurentSeriesExpansion_derivativeOfSeparating hP ht htr s) z

/-- The derivative $`dy/dt` has residue zero with respect to {lean}`t`: the formal derivative of a
Laurent series has no $`T^{-1}` term. -/
@[simp]
theorem residue_derivativeOfSeparating (y : F) :
    P.residue hP ht (derivativeOfSeparating htr y) = 0 := by
  rw [residue_apply, laurentSeriesExpansion_derivativeOfSeparating, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff]
  simp

end Expansion

/-! ### Expansions with coefficients in the residue field -/

section ResidueField

variable [Algebra.IsSeparable k P.ResidueField] (htr : Transcendental k t)
  [Algebra.IsSeparable k⟮t⟯ F]

/-- *The Laurent expansion of a derivative, at a place of any degree.* At a place {lean}`P` whose
residue field is separable over {lean}`k`, with {lean}`t` separating and of order one at {lean}`P`,
the Laurent expansion in {lean}`t` of $`dz/dt`, with coefficients in the residue field, is the
formal derivative of the Laurent expansion of {lean}`z`. -/
theorem laurentSeriesExpansionResidueField_derivativeOfSeparating (z : F) :
    P.laurentSeriesExpansionResidueField ht (derivativeOfSeparating htr z) =
      LaurentSeries.derivative P.ResidueField (P.laurentSeriesExpansionResidueField ht z) :=
  algHom_derivativeOfSeparating htr (P.laurentSeriesExpansionResidueField_uniformizer ht) z

/-! ### Orders of derivatives -/

include ht in
/-- *The leading term of a derivative.* If {lean}`z` vanishes to order at least {lean}`m` at
{lean}`P`, then $`dz/dt \equiv m z / t` modulo functions vanishing to order at least {lean}`m`. This
holds in every characteristic. -/
theorem derivativeOfSeparating_sub_zsmul_mem_filtration {m : ℤ} {z : F}
    (hz : z ∈ P.filtration m) :
    derivativeOfSeparating htr z - m • (t⁻¹ * z) ∈ P.filtration m := by
  have hinv : (HahnSeries.single (1 : ℤ) (1 : P.ResidueField))⁻¹ = HahnSeries.single (-1) 1 :=
    inv_eq_of_mul_eq_one_right (by simp [HahnSeries.single_mul_single])
  rw [mem_filtration_iff, ← P.valuation_laurentSeriesExpansionResidueField ht, map_sub, map_zsmul,
    map_mul, map_inv₀, laurentSeriesExpansionResidueField_uniformizer,
    laurentSeriesExpansionResidueField_derivativeOfSeparating, hinv]
  apply LaurentSeries.valuation_derivative_sub_zsmul_single_mul_le
  rw [valuation_laurentSeriesExpansionResidueField]
  exact (P.mem_filtration_iff).mp hz

include ht in
/-- Differentiation with respect to a separating uniformizer preserves the valuation ring
at a place with separable residue field, in every characteristic. -/
theorem derivativeOfSeparating_mem_integers {z : F} (hz : z ∈ P.integers) :
    derivativeOfSeparating htr z ∈ P.integers := by
  have hz' : z ∈ P.filtration 0 := by
    simpa [P.mem_filtration_iff, P.mem_integers_iff] using hz
  have h := P.derivativeOfSeparating_sub_zsmul_mem_filtration ht htr hz'
  simpa [P.mem_filtration_iff, P.mem_integers_iff] using h

include ht in
/-- Differentiation with respect to a prime element lowers the order at {lean}`P` by at most one. -/
theorem derivativeOfSeparating_mem_filtration {m : ℤ} {z : F} (hz : z ∈ P.filtration m) :
    derivativeOfSeparating htr z ∈ P.filtration (m - 1) := by
  have ht' : t⁻¹ ∈ P.filtration (-1) := by
    simpa [ht] using P.mem_filtration_ord t⁻¹
  have h : m • (t⁻¹ * z) ∈ P.filtration (m - 1) :=
    zsmul_mem (by simpa [neg_add_eq_sub] using P.mul_mem_filtration ht' hz) m
  simpa using add_mem (P.filtration_antitone (by omega)
    (P.derivativeOfSeparating_sub_zsmul_mem_filtration ht htr hz)) h

include ht in
/-- The {lean}`i`-th derivative with respect to a prime element lowers the order at {lean}`P` by at
most {lean}`i`. -/
theorem iterate_derivativeOfSeparating_mem_filtration {m : ℤ} {z : F}
    (hz : z ∈ P.filtration m) (i : ℕ) :
    (⇑(derivativeOfSeparating htr))^[i] z ∈ P.filtration (m - i) := by
  induction i with
  | zero => simpa using hz
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simpa [sub_sub] using P.derivativeOfSeparating_mem_filtration ht htr ih

include ht in
/-- *The leading term of an iterated derivative.* If {lean}`z` vanishes to order at least {lean}`m`
at {lean}`P`, then $`d^iz/dt^i \equiv m (m - 1) \cdots (m - i + 1) z / t^i` modulo functions
vanishing to order at least $`m - i + 1`. The coefficient is the descending Pochhammer symbol
evaluated at {lean}`m`. -/
theorem iterate_derivativeOfSeparating_sub_zsmul_mem_filtration {m : ℤ} {z : F}
    (hz : z ∈ P.filtration m) (i : ℕ) :
    (⇑(derivativeOfSeparating htr))^[i] z - (descPochhammer ℤ i).eval m • (t⁻¹ ^ i * z) ∈
      P.filtration (m - i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hti : t⁻¹ ^ i ∈ P.filtration (-i) := by
      simpa [ht] using P.mem_filtration_ord (t⁻¹ ^ i)
    have hw : t⁻¹ ^ i * z ∈ P.filtration (m - i) := by
      convert P.mul_mem_filtration hti hz using 2
      ring
    have h1 := P.derivativeOfSeparating_mem_filtration ht htr ih
    have h2 := zsmul_mem (P.derivativeOfSeparating_sub_zsmul_mem_filtration ht htr hw)
      ((descPochhammer ℤ i).eval m)
    -- Differentiate the `i`-th congruence, and use the leading term of `d(t⁻ⁱ z)/dt`.
    have key : (⇑(derivativeOfSeparating htr))^[i + 1] z -
          (descPochhammer ℤ (i + 1)).eval m • (t⁻¹ ^ (i + 1) * z) =
        derivativeOfSeparating htr ((⇑(derivativeOfSeparating htr))^[i] z -
            (descPochhammer ℤ i).eval m • (t⁻¹ ^ i * z)) +
          (descPochhammer ℤ i).eval m • (derivativeOfSeparating htr (t⁻¹ ^ i * z) -
            (m - i : ℤ) • (t⁻¹ * (t⁻¹ ^ i * z))) := by
      rw [Function.iterate_succ_apply', descPochhammer_succ_eval, map_sub, map_zsmul]
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [key]
    refine add_mem (P.filtration_antitone ?_ h1) (P.filtration_antitone ?_ h2) <;> omega

include ht in
/-- Normalizing the entry of the Wronskian matrix of a nonzero function {lean}`f` by $`t^i / f`
gives the integer $`\operatorname{descPochhammer}_{\mathbb{Z}}(i)(\operatorname{ord}(f))`, up to the
maximal ideal of {lean}`P`. -/
theorem normalized_entry_sub_mem_filtration_one {f : F} (hf : f ≠ 0) (i : ℕ) :
    t ^ i * (f⁻¹ * (⇑(derivativeOfSeparating htr))^[i] f) -
      (((descPochhammer ℤ i).eval (P.ord f) : ℤ) : F) ∈ P.filtration 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hE := P.iterate_derivativeOfSeparating_sub_zsmul_mem_filtration ht htr
    (P.mem_filtration_ord f) i
  have hw : t ^ i * f⁻¹ ∈ P.filtration (i - P.ord f) := by
    convert P.mul_mem_filtration (P.mem_filtration_ord (t ^ i))
      (P.mem_filtration_ord f⁻¹) using 2
    simp [ht, sub_eq_add_neg]
  convert P.mul_mem_filtration hw hE using 1
  · congr 1
    omega
  · simp only [zsmul_eq_mul, inv_pow]
    field_simp

end ResidueField

/-! ### Separating uniformizers -/

section Separating

variable [Algebra.IsSeparable k P.ResidueField]

include ht in
/-- *A uniformizer has a nonzero differential.* At a place {lean}`P` whose residue field is
separable over {lean}`k`, an element {lean}`t` of order one at {lean}`P` has $`dt \ne 0` in
{lean}`Ω[F⁄k]`. Neither a perfect constant field nor a separating element is needed. -/
theorem D_ne_zero_of_ord_eq_one : D k F t ≠ 0 :=
  D_ne_zero_of_algHom_laurentSeries (P.laurentSeriesExpansionResidueField_uniformizer ht)

include ht in
/-- *Every uniformizer is separating* at a place {lean}`P` whose residue field is separable over
{lean}`k`, provided $`F / k` has some separating element {lean}`x`: an element {lean}`t` of order
one at {lean}`P` makes {lean}`F` separable over $`k(t)`. The element {lean}`t` is transcendental
over {lean}`k` by {name}`TauCeti.Place.transcendental_of_ord_ne_zero`.

Over a perfect constant field both hypotheses hold automatically; there
{name}`TauCeti.Place.transcendental_and_isSeparable_adjoin_of_ord_eq_one` gives the same conclusion.
-/
theorem isSeparable_adjoin_of_ord_eq_one (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] : Algebra.IsSeparable k⟮t⟯ F := by
  have := hF.essFiniteType
  have : Algebra.Transcendental k F := ⟨⟨x, hx⟩⟩
  exact (transcendental_and_isSeparable_adjoin_of_D_ne_zero
    (finrank_kaehlerDifferential_eq_one_of_separating hx) (P.D_ne_zero_of_ord_eq_one ht)).2

end Separating

/-! ### Residues of Kähler differentials -/

section Kaehler

variable (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]

/-- The *residue* $`\operatorname{res}_P(\omega)` of a Kähler differential $`\omega` at a rational
place {lean}`P` (Stichtenoth, Definition 4.2.10): writing $`\omega = z dt` for a separating
uniformizer {lean}`t` at {lean}`P`, it is the residue $`\operatorname{res}_{P,t}(z)`. It does not
depend on {lean}`t` ({forward}`TauCeti.Place.kaehlerResidue_eq_kaehlerResidue`). -/
noncomputable def kaehlerResidue : Ω[F⁄k] →ₗ[k] k :=
  P.residue hP ht ∘ₗ ((kaehlerBasisOfSeparating htr).coord ()).restrictScalars k

/-- The residue of {lean}`ω` is the residue of its coordinate $`\omega / dt` in the basis $`dt`. -/
theorem kaehlerResidue_apply (ω : Ω[F⁄k]) :
    P.kaehlerResidue hP ht htr ω = P.residue hP ht ((kaehlerBasisOfSeparating htr).coord () ω) :=
  (rfl)

/-- The residue of $`z dt` is $`\operatorname{res}_{P,t}(z)`. -/
@[simp]
theorem kaehlerResidue_smul_D (z : F) : P.kaehlerResidue hP ht htr (z • D k F t) =
    P.residue hP ht z := by
  simp [kaehlerResidue_apply]

/-- *Exact differentials have residue zero*: $`\operatorname{res}_P(dy) = 0`. -/
@[simp]
theorem kaehlerResidue_D (y : F) : P.kaehlerResidue hP ht htr (D k F y) = 0 := by
  rw [← derivativeOfSeparating_smul_D htr y, kaehlerResidue_smul_D,
    residue_derivativeOfSeparating]

/-- *The residue of a differential is well defined* (Stichtenoth, Definition 4.2.10): it does not
depend on the separating uniformizer used to compute it. -/
theorem kaehlerResidue_eq_kaehlerResidue (hs : P.ord s = 1) (hstr : Transcendental k s)
    [Algebra.IsSeparable k⟮s⟯ F] :
    P.kaehlerResidue hP hs hstr = P.kaehlerResidue hP ht htr := by
  -- Both sides are `F`-semilinear in `ω`, so it suffices to compare them on `ω = z ds`, where
  -- `z ds = (z · ds/dt) dt`.
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z : F, z • D k F s = ω :=
    ⟨(kaehlerBasisOfSeparating hstr).coord () ω, by
      simpa using (kaehlerBasisOfSeparating hstr).sum_repr ω⟩
  rw [kaehlerResidue_smul_D, ← derivativeOfSeparating_smul_D htr s, smul_smul,
    kaehlerResidue_smul_D, P.residue_eq_residue_mul_derivativeOfSeparating hP ht htr hs]

end Kaehler

/-! ### Residues of Kähler differentials over a perfect field -/

section PerfectField

variable [PerfectField k] (hF : IsFunctionField k F)

/-- The *residue* $`\operatorname{res}_P(\omega)` of a Kähler differential $`\omega` at a rational
place {lean}`P` of a function field over a perfect field (Stichtenoth, Definition 4.2.10). Over a
perfect field every prime element of {lean}`P` is separating
({name}`TauCeti.Place.transcendental_and_isSeparable_adjoin_of_ord_eq_one`), so this is
{name}`TauCeti.Place.kaehlerResidue` computed with some prime element; it does not depend on the
choice ({forward}`TauCeti.Place.kaehlerResidueOfPerfectField_eq_kaehlerResidue`). -/
noncomputable def kaehlerResidueOfPerfectField : Ω[F⁄k] →ₗ[k] k :=
  have ht := (P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅).choose_spec.1
  have hsep := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
  letI := hsep.2
  P.kaehlerResidue hP ht hsep.1

/-- Over a perfect field, the residue of a differential is {name}`TauCeti.Place.kaehlerResidue`
computed with any separating uniformizer. -/
theorem kaehlerResidueOfPerfectField_eq_kaehlerResidue (htr : Transcendental k t)
    [Algebra.IsSeparable k⟮t⟯ F] :
    P.kaehlerResidueOfPerfectField hP hF = P.kaehlerResidue hP ht htr :=
  -- The left side unfolds to `kaehlerResidue` at the prime element chosen in the definition.
  have ht' := (P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅).choose_spec.1
  have hsep := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht'
  letI := hsep.2
  P.kaehlerResidue_eq_kaehlerResidue hP ht htr ht' hsep.1

/-- Over a perfect field, the residue of $`z dt` is $`\operatorname{res}_{P,t}(z)` for every prime
element {lean}`t` of {lean}`P`. -/
theorem kaehlerResidueOfPerfectField_smul_D (z : F) :
    P.kaehlerResidueOfPerfectField hP hF (z • D k F t) = P.residue hP ht z := by
  have hsep := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
  let := hsep.2
  rw [P.kaehlerResidueOfPerfectField_eq_kaehlerResidue hP ht hF hsep.1, kaehlerResidue_smul_D]

/-- *Exact differentials have residue zero*: $`\operatorname{res}_P(dy) = 0`. -/
@[simp]
theorem kaehlerResidueOfPerfectField_D (y : F) :
    P.kaehlerResidueOfPerfectField hP hF (D k F y) = 0 := by
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have hsep := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
  let := hsep.2
  rw [P.kaehlerResidueOfPerfectField_eq_kaehlerResidue hP ht hF hsep.1, kaehlerResidue_D]

end PerfectField

/-! ### Places with separable residue field -/

section ResidueField

variable [Algebra.IsSeparable k P.ResidueField] (htr : Transcendental k t)
  [Algebra.IsSeparable k⟮t⟯ F]

/-- *Stichtenoth's transformation formula*
$`\operatorname{res}_{P,s}(z) = \operatorname{res}_{P,t}(z \cdot ds/dt)` at a place with separable
residue field, for two uniformizers {lean}`s` and {lean}`t` with {lean}`t` separating, the residues
taking values in $`F_P` (Proposition 4.2.9). -/
theorem residueResidueField_eq_residueResidueField_mul_derivativeOfSeparating
    (hs : P.ord s = 1) (z : F) :
    P.residueResidueField hs z = P.residueResidueField ht (z * derivativeOfSeparating htr s) :=
  P.residueResidueField_eq_residueResidueField_mul ht hs
    (P.laurentSeriesExpansionResidueField_derivativeOfSeparating ht htr s) z

/-- *The transformation formula for {lean}`k`-valued residues* at a place with separable residue
field:
$`\operatorname{Tr}_{F_P/k} \operatorname{res}_{P,s}(z) = \operatorname{Tr}_{F_P/k} \operatorname{res}_{P,t}(z \cdot ds/dt)`.
-/
theorem traceResidue_eq_traceResidue_mul_derivativeOfSeparating (hs : P.ord s = 1) (z : F) :
    P.traceResidue hs z = P.traceResidue ht (z * derivativeOfSeparating htr s) :=
  P.traceResidue_eq_traceResidue_mul ht hs
    (P.laurentSeriesExpansionResidueField_derivativeOfSeparating ht htr s) z

/-- The derivative $`dy/dt` has residue zero with respect to {lean}`t` at a place with separable
residue field: the formal derivative of a Laurent series has no $`T^{-1}` term. -/
@[simp]
theorem residueResidueField_derivativeOfSeparating (y : F) :
    P.residueResidueField ht (derivativeOfSeparating htr y) = 0 := by
  rw [residueResidueField_apply, laurentSeriesExpansionResidueField_derivativeOfSeparating,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

/-- The derivative $`dy/dt` has {lean}`k`-valued residue zero with respect to {lean}`t`. -/
@[simp]
theorem traceResidue_derivativeOfSeparating (y : F) :
    P.traceResidue ht (derivativeOfSeparating htr y) = 0 := by
  rw [traceResidue_apply, residueResidueField_derivativeOfSeparating, map_zero]

/-- The *residue* $`\operatorname{res}_P(\omega) \in F_P` of a Kähler differential $`\omega` at a
place with separable residue field (Stichtenoth, Definition 4.2.10 and Remark 4.3.7): writing
$`\omega = z dt` for a separating uniformizer {lean}`t` at {lean}`P`, it is the residue
$`\operatorname{res}_{P,t}(z)`. It does not depend on {lean}`t`
({forward}`TauCeti.Place.kaehlerResidueResidueField_eq_kaehlerResidueResidueField`). -/
noncomputable def kaehlerResidueResidueField : Ω[F⁄k] →ₗ[k] P.ResidueField :=
  P.residueResidueField ht ∘ₗ ((kaehlerBasisOfSeparating htr).coord ()).restrictScalars k

/-- The residue of {lean}`ω` is the residue of its coordinate $`\omega / dt` in the basis $`dt`. -/
theorem kaehlerResidueResidueField_apply (ω : Ω[F⁄k]) :
    P.kaehlerResidueResidueField ht htr ω =
      P.residueResidueField ht ((kaehlerBasisOfSeparating htr).coord () ω) :=
  (rfl)

/-- The residue of $`z dt` is $`\operatorname{res}_{P,t}(z)`. -/
@[simp]
theorem kaehlerResidueResidueField_smul_D (z : F) :
    P.kaehlerResidueResidueField ht htr (z • D k F t) = P.residueResidueField ht z := by
  simp [kaehlerResidueResidueField_apply]

/-- *Exact differentials have residue zero*: $`\operatorname{res}_P(dy) = 0`. -/
@[simp]
theorem kaehlerResidueResidueField_D (y : F) :
    P.kaehlerResidueResidueField ht htr (D k F y) = 0 := by
  rw [← derivativeOfSeparating_smul_D htr y, kaehlerResidueResidueField_smul_D,
    residueResidueField_derivativeOfSeparating]

/-- *The residue of a differential at a place with separable residue field is well defined*
(Stichtenoth, Definition 4.2.10): it does not depend on the separating uniformizer used to
compute it. -/
theorem kaehlerResidueResidueField_eq_kaehlerResidueResidueField (hs : P.ord s = 1)
    (hstr : Transcendental k s) [Algebra.IsSeparable k⟮s⟯ F] :
    P.kaehlerResidueResidueField hs hstr = P.kaehlerResidueResidueField ht htr := by
  -- Both sides are `F`-semilinear in `ω`, so it suffices to compare them on `ω = z ds`, where
  -- `z ds = (z · ds/dt) dt`.
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z : F, z • D k F s = ω :=
    ⟨(kaehlerBasisOfSeparating hstr).coord () ω, by
      simpa using (kaehlerBasisOfSeparating hstr).sum_repr ω⟩
  rw [kaehlerResidueResidueField_smul_D, ← derivativeOfSeparating_smul_D htr s, smul_smul,
    kaehlerResidueResidueField_smul_D,
    P.residueResidueField_eq_residueResidueField_mul_derivativeOfSeparating ht htr hs]

/-- The {lean}`k`-valued *residue* $`\operatorname{Tr}_{F_P/k} \operatorname{res}_P(\omega)` of a
Kähler differential $`\omega` at a place with separable residue field (Stichtenoth, Remark 4.3.7).
It does not depend on the separating uniformizer {lean}`t`
({forward}`TauCeti.Place.kaehlerTraceResidue_eq_kaehlerTraceResidue`), and at a rational place it is
{name}`TauCeti.Place.kaehlerResidue`
({forward}`TauCeti.Place.kaehlerTraceResidue_eq_kaehlerResidue`).
-/
noncomputable def kaehlerTraceResidue : Ω[F⁄k] →ₗ[k] k :=
  (Algebra.trace k P.ResidueField).comp (P.kaehlerResidueResidueField ht htr)

/-- The {lean}`k`-valued residue is the trace of the residue. -/
theorem kaehlerTraceResidue_apply (ω : Ω[F⁄k]) :
    P.kaehlerTraceResidue ht htr ω =
      Algebra.trace k P.ResidueField (P.kaehlerResidueResidueField ht htr ω) :=
  (rfl)

/-- The {lean}`k`-valued residue of $`z dt` is
$`\operatorname{Tr}_{F_P/k} \operatorname{res}_{P,t}(z)`. -/
@[simp]
theorem kaehlerTraceResidue_smul_D (z : F) :
    P.kaehlerTraceResidue ht htr (z • D k F t) = P.traceResidue ht z := by
  rw [kaehlerTraceResidue_apply, kaehlerResidueResidueField_smul_D, traceResidue_apply]

/-- *Exact differentials have {lean}`k`-valued residue zero.* -/
@[simp]
theorem kaehlerTraceResidue_D (y : F) : P.kaehlerTraceResidue ht htr (D k F y) = 0 := by
  rw [kaehlerTraceResidue_apply, kaehlerResidueResidueField_D, map_zero]

/-- *The {lean}`k`-valued residue of a differential is well defined*: it does not depend on the
separating uniformizer used to compute it. -/
theorem kaehlerTraceResidue_eq_kaehlerTraceResidue (hs : P.ord s = 1)
    (hstr : Transcendental k s) [Algebra.IsSeparable k⟮s⟯ F] :
    P.kaehlerTraceResidue hs hstr = P.kaehlerTraceResidue ht htr := by
  rw [kaehlerTraceResidue, kaehlerTraceResidue,
    P.kaehlerResidueResidueField_eq_kaehlerResidueResidueField ht htr hs hstr]

/-- At a rational place the {lean}`k`-valued residue of a differential is its residue
{name}`TauCeti.Place.kaehlerResidue`. -/
theorem kaehlerTraceResidue_eq_kaehlerResidue :
    P.kaehlerTraceResidue ht htr = P.kaehlerResidue hP ht htr :=
  LinearMap.ext fun ω ↦ by
    rw [kaehlerTraceResidue_apply, kaehlerResidueResidueField_apply, ← traceResidue_apply,
      traceResidue_eq_residue _ _ hP, kaehlerResidue_apply]

end ResidueField

end Place

end TauCeti
