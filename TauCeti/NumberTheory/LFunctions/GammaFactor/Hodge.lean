/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.Algebra.Order.Ring.Multiset
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Data.Multiset.Filter
import scripts.DocRoles

set_option doc.verso true

/-!
# Archimedean factors and root numbers of pure Hodge data

A regular weakly compatible system $`\mathcal{R}` of $`n`-dimensional representations of the
absolute Galois group of a number field $`F`, pure of weight $`w`, has at each embedding
$`\tau : F \to \mathbb{C}` a multiset $`H_{\tau}` of $`n` Hodge–Tate numbers, and purity says
$`H_{c\tau} = \{w - h : h \in H_{\tau}\}` for the complex conjugate embedding $`c\tau`. Barnet-Lamb,
Gee, Geraghty and Taylor attach to each infinite place $`v` of $`F` an archimedean factor $`L_v(s)`
and a root number $`\varepsilon_v`, depending only on these Hodge numbers, on $`w` and, at a real
place, on the sign $`\det \mathcal{R}(c_v) = \pm1` of complex conjugation. They complete the partial
L-function of $`\mathcal{R}` to $`\Lambda(s) = L(s) \prod_{v \mid \infty} L_v(s)`. This file defines
these factors.

With $`\Gamma_{\mathbb{R}}(s) = \pi^{-s/2} \Gamma(s/2)` and
$`\Gamma_{\mathbb{C}}(s) = 2 (2\pi)^{-s} \Gamma(s) = \Gamma_{\mathbb{R}}(s) \Gamma_{\mathbb{R}}(s + 1)`,
the displayed formulas are, at a complex place with embeddings $`\tau, \tau'`,

$`L_v(s) = \Gamma_{\mathbb{C}}(s - w/2)^n \prod_{h \in H_{\tau}, h < w/2} \Gamma_{\mathbb{C}}(s - h) / \Gamma_{\mathbb{C}}(s - w/2)`
$`\prod_{h \in H_{\tau}', h < w/2} \Gamma_{\mathbb{C}}(s - h) / \Gamma_{\mathbb{C}}(s - w/2)`,
$`\varepsilon_v = i^{\sum_{h \in H_{\tau}} |h - w/2| + \sum_{h \in H_{\tau}'} |h - w/2|}`,

and at a real place, with multiplicities $`d_\pm = n/2` for even $`n` and
$`d_\pm = (n \pm (-1)^{w/2 + (n-1)/2} \det \mathcal{R}(c_v)) / 2` for odd $`n` (then $`w` is even;
this sign corrects BLGGT's printed $`(-1)^{w/2}`, see below),

$`L_v(s) = \Gamma_{\mathbb{R}}(s - w/2)^{d_+} \Gamma_{\mathbb{R}}(s + 1 - w/2)^{d_-}`
$`\prod_{h \in H_{\tau}, h < w/2} \Gamma_{\mathbb{C}}(s - h) / \Gamma_{\mathbb{C}}(s - w/2)`,
$`\varepsilon_v = i^{d_- + \sum_{h \in H_{\tau}} |h - w/2|}`.

For odd $`n`, $`(-1)^{w/2} (d_+ - d_-)` is the eigenvalue of $`c_v` on the line of Hodge–Tate number
$`w/2`, which is $`tr \mathcal{R}(c_v)`. Each of the $`(n-1)/2` pairs $`\{h, w - h\}` with
$`h \ne w/2` spans a plane whose two lines $`c_v` swaps, contributing $`-1` to
$`\det \mathcal{R}(c_v)`; whence the factor $`(-1)^{(n-1)/2}`. For the adjoint of a weight-two
newform ($`n = 3`, $`w = 0`, $`\det = 1`) this gives
$`\Gamma_{\mathbb{R}}(s + 1) \Gamma_{\mathbb{C}}(s + 1)` and $`\varepsilon_{\infty} = 1`.

This sign departs from the cited source: BLGGT print
$`d_\pm = (n \pm (-1)^{w/2} \det \mathcal{R}(c_v)) / 2`. The extra factor $`(-1)^{(n-1)/2}` is a
correction justified by the trace argument above; the two formulas agree when $`n \equiv 1 \bmod 4`
and differ (swapping $`d_+` and $`d_-`) when $`n \equiv 3 \bmod 4`, as for the adjoint example,
where the printed form would give $`\Gamma_{\mathbb{R}}(s) \Gamma_{\mathbb{C}}(s + 1)`.

These quotients are meromorphic expressions: the powers of $`\Gamma_{\mathbb{C}}(s - w/2)` cancel.
Mathlib's {name}`Complex.Gammaℂ` takes the junk value $`0` at its poles, so evaluating the displayed
quotient literally is wrong exactly where $`\Gamma_{\mathbb{C}}(s - w/2) = 0`; for $`H = \{0, 1\}`,
$`w = 1` at $`s = 1/2` it gives $`0`, while the cancelled factor is
$`\Gamma_{\mathbb{C}}(1/2) \ne 0`. The definitions here are the cancelled products:

* at a complex place, $`L_v(s) = \prod_{h \in H_{\tau}} \Gamma_{\mathbb{C}}(s - \min(h, w - h))`
  ({forward}`TauCeti.LFunctions.complexPlaceGammaFactor`);
* at a real place, where purity makes $`H_{\tau}` symmetric under $`h \mapsto w - h`,
  $`L_v(s) = \Gamma_{\mathbb{R}}(s - w/2)^{d_+ - a} \Gamma_{\mathbb{R}}(s + 1 - w/2)^{d_- - a} \prod_{h \in H_{\tau}, 2h < w} \Gamma_{\mathbb{C}}(s - h)`
  with $`a = \#\{h \in H_{\tau} : 2h < w\}` ({forward}`TauCeti.LFunctions.realPlaceGammaFactor`).

They agree with the displayed quotients wherever $`\Gamma_{\mathbb{C}}(s - w/2) \ne 0`
({forward}`TauCeti.LFunctions.complexPlaceGammaFactor_eq_mul_prod_div` and
{forward}`TauCeti.LFunctions.realPlaceGammaFactor_eq_mul_prod_div`), and they have no zeros on the
half-plane $`\operatorname{Re} s > w/2`, which contains the half-plane
$`\operatorname{Re} s > 1 + w/2` where the Euler product of a pure system converges. The
half-integral sums $`\Sigma |h - w/2|` in the root numbers are integers for pure data; the root
numbers are defined through the integral exponents
{forward}`TauCeti.LFunctions.complexPlaceRootExponent` and
{forward}`TauCeti.LFunctions.realPlaceRootExponent`, which are identified with those sums.

The convention is BLGGT's: geometric Frobenius, and the cyclotomic character has Hodge–Tate number
$`-1`. Hodge multisets of regular algebraic weights are
{name (scope := "TauCeti.NumberTheory.AlgebraicWeight.Hodge")}`TauCeti.DominantWeight.hodgeMultiset`.

## Main definitions

* {forward}`TauCeti.LFunctions.realPlaceMultiplicityPos`,
  {forward}`TauCeti.LFunctions.realPlaceMultiplicityNeg`: the multiplicities $`d_\pm` at a real
  place.
* {forward}`TauCeti.LFunctions.complexPlaceGammaFactor`,
  {forward}`TauCeti.LFunctions.realPlaceGammaFactor`: the archimedean factors $`L_v(s)`.
* {forward}`TauCeti.LFunctions.complexPlaceRootNumber`,
  {forward}`TauCeti.LFunctions.realPlaceRootNumber`: the archimedean root numbers $`\varepsilon_v`.
* {forward}`TauCeti.LFunctions.archimedeanGammaFactor`,
  {forward}`TauCeti.LFunctions.archimedeanRootNumber`: their products over the infinite places of a
  number field.

## Main results

* {forward}`TauCeti.LFunctions.complexPlaceGammaFactor_eq_mul_prod_div` and
  {forward}`TauCeti.LFunctions.realPlaceGammaFactor_eq_mul_prod_div`: agreement with the displayed
  quotients away from the poles of $`\Gamma_{\mathbb{C}}(s - w/2)`.
* {forward}`TauCeti.LFunctions.complexPlaceGammaFactor_ne_zero`,
  {forward}`TauCeti.LFunctions.realPlaceGammaFactor_ne_zero`,
  {forward}`TauCeti.LFunctions.archimedeanGammaFactor_ne_zero`: nonvanishing on
  $`\operatorname{Re} s > w/2`.
* {forward}`TauCeti.LFunctions.cast_complexPlaceRootExponent`,
  {forward}`TauCeti.LFunctions.cast_realPlaceRootExponent`: the exponents of the root numbers are
  BLGGT's.
* {forward}`TauCeti.LFunctions.archimedeanGammaFactor_eq_prod_of_mk_eq`,
  {forward}`TauCeti.LFunctions.archimedeanRootNumber_eq_prod_of_mk_eq`: for pure Hodge data, the
  factor and root number at each place may be computed from any of its embeddings.

## References

* T. Barnet-Lamb, T. Gee, D. Geraghty and R. Taylor, _Potential automorphy and change of weight_,
  Ann. of Math. 179 (2014), §5.1 (arXiv version 4, pp. 63–64).
* J.-P. Serre, _Facteurs locaux des fonctions zêta des variétés algébriques_, Séminaire
  Delange–Pisot–Poitou 11 (1969/70), exposé 19, §3.
-/

public section

noncomputable section

open Complex NumberField

namespace TauCeti.LFunctions

/-! ### Multiplicities at a real place -/

/-- The multiplicity $`d_+` at a real place of a system of rank {lean}`n` and weight {lean}`w` whose
complex conjugation has determinant {lean}`δ`: $`n / 2` for even {lean}`n`, and
$`(n + (-1)^{w/2 + (n-1)/2} \delta) / 2` for odd {lean}`n`. Here $`(-1)^{(n-1)/2} \delta` is the
trace of complex conjugation, its eigenvalue on the line of Hodge–Tate number $`w / 2`. It is
meaningful only for even {lean}`w` when {lean}`n` is odd; this holds for pure data at a real place,
whose Hodge multiset, symmetric under $`h \mapsto w - h` and of odd cardinality, contains $`w / 2`.
Otherwise $`w / 2` is integer division.

BLGGT §5.1 print $`(n + (-1)^{w/2} \delta) / 2`; the extra factor $`(-1)^{(n-1)/2}` is a correction
justified by this trace argument, and the two formulas differ when $`n \equiv 3 \bmod 4`. -/
def realPlaceMultiplicityPos (n : ℕ) (w : ℤ) (δ : ℤˣ) : ℕ :=
  n / 2 + if Odd n ∧ (-1) ^ (w / 2 + (n / 2 : ℕ)) * δ = 1 then 1 else 0

/-- The multiplicity $`d_-` at a real place of a system of rank {lean}`n` and weight {lean}`w` whose
complex conjugation has determinant {lean}`δ`: $`n / 2` for even {lean}`n`, and
$`(n - (-1)^{w/2 + (n-1)/2} \delta) / 2` for odd {lean}`n`. It is meaningful only for even {lean}`w`
when {lean}`n` is odd, as for {name}`realPlaceMultiplicityPos`.

BLGGT §5.1 print $`(n - (-1)^{w/2} \delta) / 2`; the extra factor $`(-1)^{(n-1)/2}` is the same
trace-based correction as for {name}`realPlaceMultiplicityPos`, and the two formulas differ when
$`n \equiv 3 \bmod 4`. -/
def realPlaceMultiplicityNeg (n : ℕ) (w : ℤ) (δ : ℤˣ) : ℕ :=
  n / 2 + if Odd n ∧ (-1) ^ (w / 2 + (n / 2 : ℕ)) * δ ≠ 1 then 1 else 0

section Multiplicity

variable {n : ℕ}

theorem realPlaceMultiplicityPos_def (n : ℕ) (w : ℤ) (δ : ℤˣ) :
    realPlaceMultiplicityPos n w δ =
      n / 2 + if Odd n ∧ (-1) ^ (w / 2 + (n / 2 : ℕ)) * δ = 1 then 1 else 0 :=
  (rfl)

theorem realPlaceMultiplicityNeg_def (n : ℕ) (w : ℤ) (δ : ℤˣ) :
    realPlaceMultiplicityNeg n w δ =
      n / 2 + if Odd n ∧ (-1) ^ (w / 2 + (n / 2 : ℕ)) * δ ≠ 1 then 1 else 0 :=
  (rfl)

@[simp]
theorem realPlaceMultiplicityPos_add_realPlaceMultiplicityNeg (n : ℕ) (w : ℤ) (δ : ℤˣ) :
    realPlaceMultiplicityPos n w δ + realPlaceMultiplicityNeg n w δ = n := by
  rw [realPlaceMultiplicityPos_def, realPlaceMultiplicityNeg_def]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn
  · simp only [Nat.not_odd_iff_even.2 ⟨k, rfl⟩, false_and, ite_false]
    omega
  · generalize (-1) ^ (w / 2 + (n / 2 : ℕ)) * δ = ε
    obtain ⟨k, rfl⟩ := hn
    by_cases h : ε = 1 <;> simp [h] <;> omega

theorem realPlaceMultiplicityPos_of_even (hn : Even n) (w : ℤ) (δ : ℤˣ) :
    realPlaceMultiplicityPos n w δ = n / 2 := by
  simp [realPlaceMultiplicityPos_def, Nat.not_odd_iff_even.2 hn]

theorem realPlaceMultiplicityNeg_of_even (hn : Even n) (w : ℤ) (δ : ℤˣ) :
    realPlaceMultiplicityNeg n w δ = n / 2 := by
  simp [realPlaceMultiplicityNeg_def, Nat.not_odd_iff_even.2 hn]

/-- For odd {lean}`n`, $`2 d_+ = n + (-1)^{w/2 + (n-1)/2} \delta`. -/
theorem two_mul_realPlaceMultiplicityPos_of_odd (hn : Odd n) (w : ℤ) (δ : ℤˣ) :
    (2 * realPlaceMultiplicityPos n w δ : ℤ) =
      n + (((-1) ^ (w / 2 + (n / 2 : ℕ)) * δ : ℤˣ) : ℤ) := by
  rw [realPlaceMultiplicityPos_def]
  generalize (-1) ^ (w / 2 + (n / 2 : ℕ)) * δ = ε
  obtain ⟨k, rfl⟩ := hn
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> omega

/-- For odd {lean}`n`, $`2 d_- = n - (-1)^{w/2 + (n-1)/2} \delta`. -/
theorem two_mul_realPlaceMultiplicityNeg_of_odd (hn : Odd n) (w : ℤ) (δ : ℤˣ) :
    (2 * realPlaceMultiplicityNeg n w δ : ℤ) =
      n - (((-1) ^ (w / 2 + (n / 2 : ℕ)) * δ : ℤˣ) : ℤ) := by
  rw [realPlaceMultiplicityNeg_def]
  generalize (-1) ^ (w / 2 + (n / 2 : ℕ)) * δ = ε
  obtain ⟨k, rfl⟩ := hn
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> omega

theorem div_two_le_realPlaceMultiplicityPos (n : ℕ) (w : ℤ) (δ : ℤˣ) :
    n / 2 ≤ realPlaceMultiplicityPos n w δ :=
  Nat.le_add_right _ _

theorem div_two_le_realPlaceMultiplicityNeg (n : ℕ) (w : ℤ) (δ : ℤˣ) :
    n / 2 ≤ realPlaceMultiplicityNeg n w δ :=
  Nat.le_add_right _ _

variable {w : ℤ} {H : Multiset ℤ}

/-- If {lean}`H` is symmetric under $`h \mapsto w - h`, as purity forces at a real place, the number
of $`h \in H` below $`w / 2` is at most $`d_+`. -/
theorem countP_lt_le_realPlaceMultiplicityPos (δ : ℤˣ) (hH : H.map (w - ·) = H) :
    H.countP (2 * · < w) ≤ realPlaceMultiplicityPos (Multiset.card H) w δ :=
  le_trans (by have := H.two_mul_countP_lt_le_card_of_map_sub_eq hH; omega)
    (div_two_le_realPlaceMultiplicityPos _ w δ)

/-- If {lean}`H` is symmetric under $`h \mapsto w - h`, as purity forces at a real place, the number
of $`h \in H` below $`w / 2` is at most $`d_-`. -/
theorem countP_lt_le_realPlaceMultiplicityNeg (δ : ℤˣ) (hH : H.map (w - ·) = H) :
    H.countP (2 * · < w) ≤ realPlaceMultiplicityNeg (Multiset.card H) w δ :=
  le_trans (by have := H.two_mul_countP_lt_le_card_of_map_sub_eq hH; omega)
    (div_two_le_realPlaceMultiplicityNeg _ w δ)

end Multiplicity

/-! ### The archimedean factors -/

/-- The archimedean factor at a complex place of a system pure of weight {lean}`w`, whose Hodge
numbers at one of the two embeddings of the place form the multiset {lean}`H`:
$`L_v(s) = \prod_{h \in H} \Gamma_{\mathbb{C}}(s - \min(h, w - h))`.

This is the cancelled form of the quotient of BLGGT §5.1
({forward}`TauCeti.LFunctions.complexPlaceGammaFactor_eq_mul_prod_div`). By purity the Hodge numbers
at the conjugate embedding are $`w - H`, which gives the same factor
({forward}`TauCeti.LFunctions.complexPlaceGammaFactor_map_sub`). -/
def complexPlaceGammaFactor (w : ℤ) (H : Multiset ℤ) (s : ℂ) : ℂ :=
  (H.map fun h ↦ Gammaℂ (s - (min h (w - h) : ℤ))).prod

/-- The archimedean factor at a real place of a system pure of weight {lean}`w`, with Hodge numbers
{lean}`H` and complex conjugation of determinant {lean}`δ`:
$`L_v(s) = \Gamma_{\mathbb{R}}(s - w/2)^{d_+ - a} \Gamma_{\mathbb{R}}(s + 1 - w/2)^{d_- - a} \prod_{h \in H, 2h < w} \Gamma_{\mathbb{C}}(s - h)`,
where $`d_\pm` are {name}`realPlaceMultiplicityPos` and {name}`realPlaceMultiplicityNeg` and $`a` is
the number of $`h \in H` with $`2h < w`.

By purity {lean}`H` is symmetric under $`h \mapsto w - h`, so $`a \le d_\pm`
({name}`TauCeti.LFunctions.countP_lt_le_realPlaceMultiplicityPos` and
{name}`TauCeti.LFunctions.countP_lt_le_realPlaceMultiplicityNeg`), and this is the cancelled form of
the quotient of BLGGT §5.1 ({forward}`TauCeti.LFunctions.realPlaceGammaFactor_eq_mul_prod_div`). -/
def realPlaceGammaFactor (w : ℤ) (δ : ℤˣ) (H : Multiset ℤ) (s : ℂ) : ℂ :=
  Gammaℝ (s - w / 2) ^ (realPlaceMultiplicityPos (Multiset.card H) w δ - H.countP (2 * · < w)) *
    Gammaℝ (s + 1 - w / 2) ^
      (realPlaceMultiplicityNeg (Multiset.card H) w δ - H.countP (2 * · < w)) *
    ((H.filter (2 * · < w)).map fun h : ℤ ↦ Gammaℂ (s - h)).prod

section Factors

variable {H : Multiset ℤ} {s : ℂ}

theorem complexPlaceGammaFactor_def (w : ℤ) (H : Multiset ℤ) (s : ℂ) :
    complexPlaceGammaFactor w H s = (H.map fun h ↦ Gammaℂ (s - (min h (w - h) : ℤ))).prod :=
  (rfl)

theorem realPlaceGammaFactor_def (w : ℤ) (δ : ℤˣ) (H : Multiset ℤ) (s : ℂ) :
    realPlaceGammaFactor w δ H s =
      Gammaℝ (s - w / 2) ^ (realPlaceMultiplicityPos (Multiset.card H) w δ -
          H.countP (2 * · < w)) *
        Gammaℝ (s + 1 - w / 2) ^
          (realPlaceMultiplicityNeg (Multiset.card H) w δ - H.countP (2 * · < w)) *
        ((H.filter (2 * · < w)).map fun h : ℤ ↦ Gammaℂ (s - h)).prod :=
  (rfl)

@[simp]
theorem complexPlaceGammaFactor_zero (w : ℤ) (s : ℂ) : complexPlaceGammaFactor w 0 s = 1 := by
  simp [complexPlaceGammaFactor_def]

@[simp]
theorem complexPlaceGammaFactor_cons (w h : ℤ) (H : Multiset ℤ) (s : ℂ) :
    complexPlaceGammaFactor w (h ::ₘ H) s =
      Gammaℂ (s - (min h (w - h) : ℤ)) * complexPlaceGammaFactor w H s := by
  simp [complexPlaceGammaFactor_def]

/-- The factor of a direct sum of systems is the product of their factors. -/
theorem complexPlaceGammaFactor_add (w : ℤ) (H₁ H₂ : Multiset ℤ) (s : ℂ) :
    complexPlaceGammaFactor w (H₁ + H₂) s =
      complexPlaceGammaFactor w H₁ s * complexPlaceGammaFactor w H₂ s := by
  simp [complexPlaceGammaFactor_def]

/-- The two embeddings of a complex place give the same factor: replacing {lean}`H` by the Hodge
numbers $`w - H` of the conjugate embedding does not change it. -/
@[simp]
theorem complexPlaceGammaFactor_map_sub (w : ℤ) (H : Multiset ℤ) :
    complexPlaceGammaFactor w (H.map (w - ·)) = complexPlaceGammaFactor w H := by
  ext s
  simp [complexPlaceGammaFactor_def, Multiset.map_map, min_comm]

@[simp]
theorem realPlaceGammaFactor_zero (w : ℤ) (δ : ℤˣ) (s : ℂ) : realPlaceGammaFactor w δ 0 s = 1 := by
  simp [realPlaceGammaFactor_def, realPlaceMultiplicityPos_def, realPlaceMultiplicityNeg_def]

/-- *Agreement with BLGGT's quotient at a complex place.* Wherever
$`\Gamma_{\mathbb{C}}(s - w/2) \ne 0`, the factor is
$`\Gamma_{\mathbb{C}}(s - w/2)^n \prod_{h \in H, h < w/2} \Gamma_{\mathbb{C}}(s - h) / \Gamma_{\mathbb{C}}(s - w/2)`
times the same product over the Hodge numbers $`w - H` of the conjugate embedding, where $`n` is the
cardinality of {lean}`H`. -/
theorem complexPlaceGammaFactor_eq_mul_prod_div (w : ℤ) (H : Multiset ℤ)
    (hs : Gammaℂ (s - w / 2) ≠ 0) :
    complexPlaceGammaFactor w H s = Gammaℂ (s - w / 2) ^ Multiset.card H *
      ((H.filter (2 * · < w)).map fun h : ℤ ↦ Gammaℂ (s - h) / Gammaℂ (s - w / 2)).prod *
      (((H.map (w - ·)).filter (2 * · < w)).map fun h : ℤ ↦
        Gammaℂ (s - h) / Gammaℂ (s - w / 2)).prod := by
  induction H using Multiset.induction_on with
  | empty => simp
  | cons h H ih =>
    -- The new Hodge number `h` contributes `Γ_ℂ(s - min(h, w - h))` on the left, and on the
    -- right one factor `Γ_ℂ(s - w/2)`, divided out again if `h` or `w - h` lies below `w / 2`.
    rw [complexPlaceGammaFactor_cons, ih, Multiset.map_cons, Multiset.card_cons, pow_succ,
      Multiset.filter_cons, Multiset.filter_cons]
    rcases lt_trichotomy (2 * h) w with hh | hh | hh
    · simp only [hh, show ¬2 * (w - h) < w by omega, ↓reduceIte, min_eq_left (by omega : h ≤ w - h),
        Multiset.singleton_add, Multiset.map_cons, Multiset.prod_cons, zero_add]
      generalize Gammaℂ (s - w / 2) = G at hs ⊢
      field_simp
    · have hw : ((h : ℤ) : ℂ) = w / 2 := by rw [← hh]; push_cast; ring
      simp only [hh, lt_irrefl, show ¬2 * (w - h) < w by omega, ↓reduceIte,
        min_eq_left (by omega : h ≤ w - h), zero_add, hw]
      ring
    · simp only [hh.not_gt, show 2 * (w - h) < w by omega, ↓reduceIte,
        min_eq_right (by omega : w - h ≤ h), Multiset.singleton_add, Multiset.map_cons,
        Multiset.prod_cons, zero_add]
      generalize Gammaℂ (s - w / 2) = G at hs ⊢
      field_simp

/-- *Agreement with BLGGT's quotient at a real place.* If {lean}`H` is symmetric under
$`h \mapsto w - h`, as purity forces at a real place, then wherever
$`\Gamma_{\mathbb{C}}(s - w/2) \ne 0` the factor is
$`\Gamma_{\mathbb{R}}(s - w/2)^{d_+} \Gamma_{\mathbb{R}}(s + 1 - w/2)^{d_-} \prod_{h \in H, h < w/2} \Gamma_{\mathbb{C}}(s - h) / \Gamma_{\mathbb{C}}(s - w/2)`.
-/
theorem realPlaceGammaFactor_eq_mul_prod_div {w : ℤ} (δ : ℤˣ) (hH : H.map (w - ·) = H)
    (hs : Gammaℂ (s - w / 2) ≠ 0) :
    realPlaceGammaFactor w δ H s =
      Gammaℝ (s - w / 2) ^ realPlaceMultiplicityPos (Multiset.card H) w δ *
        Gammaℝ (s + 1 - w / 2) ^ realPlaceMultiplicityNeg (Multiset.card H) w δ *
        ((H.filter (2 * · < w)).map fun h : ℤ ↦ Gammaℂ (s - h) / Gammaℂ (s - w / 2)).prod := by
  -- The quotient product is `P / Γ_ℂ(s - w/2) ^ a`, with `P` the product of the `Γ_ℂ(s - h)`.
  have hq : ((H.filter (2 * · < w)).map fun h : ℤ ↦ Gammaℂ (s - h) / Gammaℂ (s - w / 2)).prod =
      ((H.filter (2 * · < w)).map fun h : ℤ ↦ Gammaℂ (s - h)).prod /
        Gammaℂ (s - w / 2) ^ H.countP (2 * · < w) := by
    simp only [Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate,
      Multiset.countP_eq_card_filter]
  -- `Γ_ℂ(s - w/2) = Γ_ℝ(s - w/2) Γ_ℝ(s + 1 - w/2)` cancels against `a` copies of each factor.
  have hG : Gammaℂ (s - w / 2) = Gammaℝ (s - w / 2) * Gammaℝ (s + 1 - w / 2) := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one, add_sub_right_comm]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (countP_lt_le_realPlaceMultiplicityPos δ hH)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (countP_lt_le_realPlaceMultiplicityNeg δ hH)
  rw [hG] at hs
  rw [realPlaceGammaFactor_def, hq, hG, hk, hl, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  generalize Gammaℝ (s - w / 2) = A, Gammaℝ (s + 1 - w / 2) = B at hs ⊢
  have hA0 := left_ne_zero_of_mul hs
  have hB0 := right_ne_zero_of_mul hs
  field_simp
  ring

/-- The factor at a complex place has no zeros on the half-plane $`\operatorname{Re} s > w / 2`. -/
theorem complexPlaceGammaFactor_ne_zero {w : ℤ} (H : Multiset ℤ) (hs : (w : ℝ) / 2 < s.re) :
    complexPlaceGammaFactor w H s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨h, -, hh⟩ := Multiset.mem_map.1 h0
  refine Gammaℂ_ne_zero_of_re_pos ?_ hh
  have : (2 * min h (w - h) : ℤ) ≤ w := by omega
  have : (2 * min h (w - h) : ℝ) ≤ w := by exact_mod_cast this
  simp only [sub_re, intCast_re]
  linarith

/-- The factor at a real place has no zeros on the half-plane $`\operatorname{Re} s > w / 2`. -/
theorem realPlaceGammaFactor_ne_zero {w : ℤ} (δ : ℤˣ) (H : Multiset ℤ)
    (hs : (w : ℝ) / 2 < s.re) : realPlaceGammaFactor w δ H s ≠ 0 := by
  rw [realPlaceGammaFactor_def]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos ?_))
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos ?_))) (Multiset.prod_ne_zero fun h0 ↦ ?_)
  · rw [sub_re, div_ofNat_re, intCast_re]
    linarith
  · rw [sub_re, add_re, one_re, div_ofNat_re, intCast_re]
    linarith
  · obtain ⟨h, hmem, hh⟩ := Multiset.mem_map.1 h0
    refine Gammaℂ_ne_zero_of_re_pos ?_ hh
    have : (2 * h : ℝ) < w := by exact_mod_cast (Multiset.of_mem_filter hmem)
    simp only [sub_re, intCast_re]
    linarith

end Factors

/-! ### Root numbers -/

/-- The exponent of the root number at a complex place: $`\Sigma_{h \in H} |2h - w|`. For Hodge
numbers {lean}`H` and $`w - H` at the two embeddings, it is BLGGT's
$`\Sigma_{h \in H} |h - w/2| + \Sigma_{h \in w - H} |h - w/2|`
({forward}`TauCeti.LFunctions.cast_complexPlaceRootExponent`). -/
def complexPlaceRootExponent (w : ℤ) (H : Multiset ℤ) : ℕ :=
  (H.map fun h ↦ (2 * h - w).natAbs).sum

/-- The exponent of the root number at a real place: $`d_- + \sum_{h \in H, 2h < w} (w - 2h)`. For
{lean}`H` symmetric under $`h \mapsto w - h` it is BLGGT's $`d_- + \sum_{h \in H} |h - w/2|`
({forward}`TauCeti.LFunctions.cast_realPlaceRootExponent`). -/
def realPlaceRootExponent (w : ℤ) (δ : ℤˣ) (H : Multiset ℤ) : ℕ :=
  realPlaceMultiplicityNeg (Multiset.card H) w δ +
    ((H.filter (2 * · < w)).map fun h ↦ (w - 2 * h).natAbs).sum

/-- The root number $`\varepsilon_v = i^e` at a complex place, $`e` being
{name}`complexPlaceRootExponent`. -/
def complexPlaceRootNumber (w : ℤ) (H : Multiset ℤ) : ℂ :=
  I ^ complexPlaceRootExponent w H

/-- The root number $`\varepsilon_v = i^e` at a real place, $`e` being
{name}`realPlaceRootExponent`. -/
def realPlaceRootNumber (w : ℤ) (δ : ℤˣ) (H : Multiset ℤ) : ℂ :=
  I ^ realPlaceRootExponent w δ H

section RootNumbers

variable {H : Multiset ℤ}

theorem complexPlaceRootExponent_def (w : ℤ) (H : Multiset ℤ) :
    complexPlaceRootExponent w H = (H.map fun h ↦ (2 * h - w).natAbs).sum :=
  (rfl)

theorem realPlaceRootExponent_def (w : ℤ) (δ : ℤˣ) (H : Multiset ℤ) :
    realPlaceRootExponent w δ H = realPlaceMultiplicityNeg (Multiset.card H) w δ +
      ((H.filter (2 * · < w)).map fun h ↦ (w - 2 * h).natAbs).sum :=
  (rfl)

theorem complexPlaceRootNumber_def (w : ℤ) (H : Multiset ℤ) :
    complexPlaceRootNumber w H = I ^ complexPlaceRootExponent w H :=
  (rfl)

theorem realPlaceRootNumber_def (w : ℤ) (δ : ℤˣ) (H : Multiset ℤ) :
    realPlaceRootNumber w δ H = I ^ realPlaceRootExponent w δ H :=
  (rfl)

@[simp]
theorem complexPlaceRootExponent_zero (w : ℤ) : complexPlaceRootExponent w 0 = 0 := by
  simp [complexPlaceRootExponent_def]

@[simp]
theorem complexPlaceRootExponent_cons (w h : ℤ) (H : Multiset ℤ) :
    complexPlaceRootExponent w (h ::ₘ H) = (2 * h - w).natAbs + complexPlaceRootExponent w H := by
  simp [complexPlaceRootExponent_def]

/-- The root-number exponent of a direct sum of systems is the sum of their exponents. -/
theorem complexPlaceRootExponent_add (w : ℤ) (H₁ H₂ : Multiset ℤ) :
    complexPlaceRootExponent w (H₁ + H₂) =
      complexPlaceRootExponent w H₁ + complexPlaceRootExponent w H₂ := by
  simp [complexPlaceRootExponent_def]

@[simp]
theorem complexPlaceRootNumber_zero (w : ℤ) : complexPlaceRootNumber w 0 = 1 := by
  simp [complexPlaceRootNumber_def]

@[simp]
theorem complexPlaceRootNumber_cons (w h : ℤ) (H : Multiset ℤ) :
    complexPlaceRootNumber w (h ::ₘ H) = I ^ (2 * h - w).natAbs * complexPlaceRootNumber w H := by
  simp [complexPlaceRootNumber_def, pow_add]

/-- The root number of a direct sum of systems is the product of their root numbers. -/
theorem complexPlaceRootNumber_add (w : ℤ) (H₁ H₂ : Multiset ℤ) :
    complexPlaceRootNumber w (H₁ + H₂) =
      complexPlaceRootNumber w H₁ * complexPlaceRootNumber w H₂ := by
  simp [complexPlaceRootNumber_def, complexPlaceRootExponent_add, pow_add]

@[simp]
theorem realPlaceRootExponent_zero (w : ℤ) (δ : ℤˣ) : realPlaceRootExponent w δ 0 = 0 := by
  simp [realPlaceRootExponent_def, realPlaceMultiplicityNeg_def]

@[simp]
theorem realPlaceRootNumber_zero (w : ℤ) (δ : ℤˣ) : realPlaceRootNumber w δ 0 = 1 := by
  simp [realPlaceRootNumber_def]

/-- The exponent of the root number at a complex place is BLGGT's
$`\Sigma_{h \in H} |h - w/2| + \Sigma_{h \in w - H} |h - w/2|`. -/
theorem cast_complexPlaceRootExponent (w : ℤ) (H : Multiset ℤ) :
    (complexPlaceRootExponent w H : ℚ) = (H.map fun h : ℤ ↦ |(h : ℚ) - w / 2|).sum +
      ((H.map (w - ·)).map fun h : ℤ ↦ |(h : ℚ) - w / 2|).sum := by
  rw [complexPlaceRootExponent_def, Nat.cast_multiset_sum, Multiset.map_map, Multiset.map_map,
    ← Multiset.sum_map_add]
  congr 1
  refine Multiset.map_congr rfl fun h _ ↦ ?_
  simp only [Function.comp_apply, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  rw [show (w : ℚ) - h - w / 2 = -(h - w / 2) by ring, abs_neg,
    show (2 : ℚ) * h - w = 2 * (h - w / 2) by ring, abs_mul, abs_two]
  ring

/-- If {lean}`H` is symmetric under $`h \mapsto w - h`, the exponent of the root number at a real
place is BLGGT's $`d_- + \sum_{h \in H} |h - w/2|`. -/
theorem cast_realPlaceRootExponent {w : ℤ} (δ : ℤˣ) (hH : H.map (w - ·) = H) :
    (realPlaceRootExponent w δ H : ℚ) = realPlaceMultiplicityNeg (Multiset.card H) w δ +
      (H.map fun h : ℤ ↦ |(h : ℚ) - w / 2|).sum := by
  rw [realPlaceRootExponent_def, Nat.cast_add, Multiset.sum_map_eq_filter_lt_add_filter_lt (2 * ·) w
    (fun h hh ↦ by rw [← hh]; push_cast; simp) H, Multiset.filter_lt_two_mul_of_map_sub_eq hH]
  simp only [Nat.cast_multiset_sum, Multiset.map_map, ← Multiset.sum_map_add]
  congr 2
  refine Multiset.map_congr rfl fun h hmem ↦ ?_
  have : (2 * h : ℚ) < w := by exact_mod_cast (Multiset.of_mem_filter hmem)
  simp only [Function.comp_apply, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat]
  rw [abs_of_pos (show (0 : ℚ) < w - 2 * h by linarith),
    abs_of_neg (show (h : ℚ) - w / 2 < 0 by linarith),
    abs_of_pos (show (0 : ℚ) < w - h - w / 2 by linarith)]
  ring

/-- The two embeddings of a complex place give the same root-number exponent. -/
@[simp]
theorem complexPlaceRootExponent_map_sub (w : ℤ) (H : Multiset ℤ) :
    complexPlaceRootExponent w (H.map (w - ·)) = complexPlaceRootExponent w H := by
  rw [complexPlaceRootExponent_def, complexPlaceRootExponent_def, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun h _ ↦ ?_)
  rw [Function.comp_apply, show 2 * (w - h) - w = -(2 * h - w) by ring, Int.natAbs_neg]

/-- The two embeddings of a complex place give the same root number. -/
@[simp]
theorem complexPlaceRootNumber_map_sub (w : ℤ) (H : Multiset ℤ) :
    complexPlaceRootNumber w (H.map (w - ·)) = complexPlaceRootNumber w H := by
  simp [complexPlaceRootNumber_def]

end RootNumbers

/-! ### The product over the infinite places of a number field -/

section NumberField

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- The archimedean factor $`\prod_{v \mid \infty} L_v(s)` of a system over the number field
{lean}`K`, pure of weight {lean}`w`, with Hodge numbers $`H \tau` at the embedding
$`\tau : K \to \mathbb{C}`, whose complex conjugation at the real place $`v` has determinant
$`\delta v`. The factor at $`v` is computed from the embedding {name}`InfinitePlace.embedding` of
$`v`; for pure Hodge data any embedding of $`v` gives the same value
({forward}`TauCeti.LFunctions.archimedeanGammaFactor_eq_prod_of_mk_eq`). -/
def archimedeanGammaFactor (w : ℤ) (H : (K →+* ℂ) → Multiset ℤ)
    (δ : {v : InfinitePlace K // v.IsReal} → ℤˣ) (s : ℂ) : ℂ :=
  ∏ v : InfinitePlace K, if hv : v.IsReal then realPlaceGammaFactor w (δ ⟨v, hv⟩) (H v.embedding) s
    else complexPlaceGammaFactor w (H v.embedding) s

open Classical in
/-- The archimedean root number $`\prod_{v \mid \infty} \varepsilon_v` of a system over the number
field {lean}`K`, pure of weight {lean}`w`, with Hodge numbers $`H \tau` at the embedding
$`\tau : K \to \mathbb{C}`, whose complex conjugation at the real place $`v` has determinant
$`\delta v`. As for {name}`archimedeanGammaFactor`, the root number at $`v` is computed from
{name}`InfinitePlace.embedding` of $`v`. -/
def archimedeanRootNumber (w : ℤ) (H : (K →+* ℂ) → Multiset ℤ)
    (δ : {v : InfinitePlace K // v.IsReal} → ℤˣ) : ℂ :=
  ∏ v : InfinitePlace K, if hv : v.IsReal then realPlaceRootNumber w (δ ⟨v, hv⟩) (H v.embedding)
    else complexPlaceRootNumber w (H v.embedding)

variable {w : ℤ} {H : (K →+* ℂ) → Multiset ℤ} {δ : {v : InfinitePlace K // v.IsReal} → ℤˣ}

open Classical in
theorem archimedeanGammaFactor_def (w : ℤ) (H : (K →+* ℂ) → Multiset ℤ)
    (δ : {v : InfinitePlace K // v.IsReal} → ℤˣ) (s : ℂ) :
    archimedeanGammaFactor w H δ s =
      ∏ v : InfinitePlace K,
        if hv : v.IsReal then realPlaceGammaFactor w (δ ⟨v, hv⟩) (H v.embedding) s
        else complexPlaceGammaFactor w (H v.embedding) s :=
  (rfl)

open Classical in
theorem archimedeanRootNumber_def (w : ℤ) (H : (K →+* ℂ) → Multiset ℤ)
    (δ : {v : InfinitePlace K // v.IsReal} → ℤˣ) :
    archimedeanRootNumber w H δ =
      ∏ v : InfinitePlace K, if hv : v.IsReal then realPlaceRootNumber w (δ ⟨v, hv⟩) (H v.embedding)
        else complexPlaceRootNumber w (H v.embedding) :=
  (rfl)

omit [NumberField K] in
/-- Under purity, an embedding {lean}`φ` of an infinite place $`v` has Hodge numbers equal to those
of the place's chosen embedding {lean}`(InfinitePlace.mk φ).embedding`, or reflected in $`w / 2` if
$`v` is complex. -/
private theorem hodge_embedding_eq
    (hH : ∀ φ, H (NumberField.ComplexEmbedding.conjugate φ) = (H φ).map (w - ·)) (φ : K →+* ℂ) :
    H (InfinitePlace.mk φ).embedding = H φ ∨
      (¬(InfinitePlace.mk φ).IsReal ∧ H (InfinitePlace.mk φ).embedding = (H φ).map (w - ·)) := by
  rcases InfinitePlace.embedding_mk_eq φ with h | h
  · exact .inl (congrArg H h)
  · by_cases hφ : (InfinitePlace.mk φ).IsReal
    · exact .inl (by rw [InfinitePlace.embedding_mk_eq_of_isReal
        (InfinitePlace.isReal_of_mk_isReal hφ)])
    · exact .inr ⟨hφ, by rw [h, hH]⟩

open Classical in
/-- *Independence of the chosen embeddings.* For pure Hodge data,
$`H(\operatorname{conj}(\varphi)) = w - H(\varphi)`, the archimedean factor may be computed from any
choice of an embedding $`e(v)` of each infinite place $`v`. -/
theorem archimedeanGammaFactor_eq_prod_of_mk_eq
    (hH : ∀ φ, H (NumberField.ComplexEmbedding.conjugate φ) = (H φ).map (w - ·))
    (e : InfinitePlace K → K →+* ℂ) (he : ∀ v, InfinitePlace.mk (e v) = v) (s : ℂ) :
    archimedeanGammaFactor w H δ s =
      ∏ v : InfinitePlace K, if hv : v.IsReal then realPlaceGammaFactor w (δ ⟨v, hv⟩) (H (e v)) s
        else complexPlaceGammaFactor w (H (e v)) s := by
  rw [archimedeanGammaFactor_def]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  obtain h | ⟨hv, h⟩ := hodge_embedding_eq hH (e v) <;> rw [he v] at h
  · rw [h]
  · rw [he v] at hv
    simp only [hv, ↓reduceDIte, h, complexPlaceGammaFactor_map_sub]

open Classical in
/-- *Independence of the chosen embeddings.* For pure Hodge data,
$`H(\operatorname{conj}(\varphi)) = w - H(\varphi)`, the archimedean root number may be computed
from any choice of an embedding $`e(v)` of each infinite place $`v`. -/
theorem archimedeanRootNumber_eq_prod_of_mk_eq
    (hH : ∀ φ, H (NumberField.ComplexEmbedding.conjugate φ) = (H φ).map (w - ·))
    (e : InfinitePlace K → K →+* ℂ) (he : ∀ v, InfinitePlace.mk (e v) = v) :
    archimedeanRootNumber w H δ =
      ∏ v : InfinitePlace K, if hv : v.IsReal then realPlaceRootNumber w (δ ⟨v, hv⟩) (H (e v))
        else complexPlaceRootNumber w (H (e v)) := by
  rw [archimedeanRootNumber_def]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  obtain h | ⟨hv, h⟩ := hodge_embedding_eq hH (e v) <;> rw [he v] at h
  · rw [h]
  · rw [he v] at hv
    simp only [hv, ↓reduceDIte, h, complexPlaceRootNumber_map_sub]

/-- The archimedean factor has no zeros on the half-plane $`\operatorname{Re} s > w / 2`. -/
theorem archimedeanGammaFactor_ne_zero (w : ℤ) (H : (K →+* ℂ) → Multiset ℤ)
    (δ : {v : InfinitePlace K // v.IsReal} → ℤˣ) {s : ℂ} (hs : (w : ℝ) / 2 < s.re) :
    archimedeanGammaFactor w H δ s ≠ 0 := by
  rw [archimedeanGammaFactor_def]
  refine Finset.prod_ne_zero_iff.2 fun v _ ↦ ?_
  split_ifs
  exacts [realPlaceGammaFactor_ne_zero _ _ hs, complexPlaceGammaFactor_ne_zero _ hs]

end NumberField

/-! ### Checks -/

section Checks

/-- The trivial character of `ℚ`: weight `0`, `H = {0}`, complex conjugation of determinant `1`.
Then `d_+ = 1`, `d_- = 0`, `L_∞ = Γ_ℝ` and `ε_∞ = 1`, the factor completing `ζ`. -/
example : realPlaceMultiplicityPos 1 0 1 = 1 ∧ realPlaceMultiplicityNeg 1 0 1 = 0 ∧
    realPlaceGammaFactor 0 1 {0} = Gammaℝ ∧ realPlaceRootNumber 0 1 {0} = 1 := by
  refine ⟨by decide, by decide, funext fun s ↦ ?_, ?_⟩
  · simp [realPlaceGammaFactor_def, Multiset.filter_singleton, Multiset.countP_eq_card_filter,
      realPlaceMultiplicityPos_def, realPlaceMultiplicityNeg_def]
  · simp [realPlaceRootNumber_def, realPlaceRootExponent_def, Multiset.filter_singleton,
      realPlaceMultiplicityNeg_def]

/-- The cyclotomic character of `ℚ` in BLGGT's convention: weight `-2`, `H = {-1}` and complex
conjugation of determinant `-1`. Then `d_+ = 1`, `L_∞(s) = Γ_ℝ(s + 1)` and `ε_∞ = 1`. -/
example : realPlaceMultiplicityPos 1 (-2) (-1) = 1 ∧
    realPlaceGammaFactor (-2) (-1) {-1} = (fun s ↦ Gammaℝ (s + 1)) ∧
    realPlaceRootNumber (-2) (-1) {-1} = 1 := by
  refine ⟨by decide, funext fun s ↦ ?_, ?_⟩
  · simp [realPlaceGammaFactor_def, Multiset.filter_singleton, Multiset.countP_eq_card_filter,
      realPlaceMultiplicityPos_def, realPlaceMultiplicityNeg_def]
  · simp [realPlaceRootNumber_def, realPlaceRootExponent_def, Multiset.filter_singleton,
      realPlaceMultiplicityNeg_def]

/-- A rank-one system of weight `0` whose complex conjugation has determinant `-1`:
`(d_+, d_-) = (0, 1)`, `L_∞(s) = Γ_ℝ(s + 1)` and `ε_∞ = i`. -/
example : realPlaceMultiplicityPos 1 0 (-1) = 0 ∧ realPlaceMultiplicityNeg 1 0 (-1) = 1 ∧
    realPlaceGammaFactor 0 (-1) {0} = (fun s ↦ Gammaℝ (s + 1)) ∧
    realPlaceRootNumber 0 (-1) {0} = I := by
  refine ⟨by decide, by decide, funext fun s ↦ ?_, ?_⟩
  · simp [realPlaceGammaFactor_def, Multiset.filter_singleton, Multiset.countP_eq_card_filter,
      realPlaceMultiplicityPos_def, realPlaceMultiplicityNeg_def]
  · simp [realPlaceRootNumber_def, realPlaceRootExponent_def, Multiset.filter_singleton,
      realPlaceMultiplicityNeg_def]

/-- The adjoint of a weight-two newform: rank `3`, weight `0`, `H = {-1, 0, 1}` and complex
conjugation of determinant `1` (its trace is `-1`). Then `(d_+, d_-) = (1, 2)`,
`L_∞(s) = Γ_ℝ(s + 1) Γ_ℂ(s + 1)` and `ε_∞ = i ^ (2 + 1 + 1) = 1`. -/
example : realPlaceMultiplicityPos 3 0 1 = 1 ∧ realPlaceMultiplicityNeg 3 0 1 = 2 ∧
    realPlaceGammaFactor 0 1 {-1, 0, 1} = (fun s ↦ Gammaℝ (s + 1) * Gammaℂ (s + 1)) ∧
    realPlaceRootNumber 0 1 {-1, 0, 1} = 1 := by
  refine ⟨by decide, by decide, funext fun s ↦ ?_, ?_⟩
  · simp [realPlaceGammaFactor_def, Multiset.filter_singleton, Multiset.countP_eq_card_filter,
      realPlaceMultiplicityPos_def, realPlaceMultiplicityNeg_def, Nat.odd_iff]
  · simp [realPlaceRootNumber_def, realPlaceRootExponent_def, Multiset.filter_singleton,
      realPlaceMultiplicityNeg_def, Nat.odd_iff]

/-- `H¹` of an elliptic curve over `ℚ`: weight `1` and `H = {0, 1}`. Then `d_± = 1`,
`L_∞ = Γ_ℂ` and `ε_∞ = i ^ (1 + 1/2 + 1/2) = -1`. -/
example (δ : ℤˣ) : realPlaceMultiplicityPos 2 1 δ = 1 ∧ realPlaceMultiplicityNeg 2 1 δ = 1 ∧
    realPlaceGammaFactor 1 δ {0, 1} = Gammaℂ ∧ realPlaceRootNumber 1 δ {0, 1} = -1 := by
  refine ⟨realPlaceMultiplicityPos_of_even even_two 1 δ,
    realPlaceMultiplicityNeg_of_even even_two 1 δ, funext fun s ↦ ?_, ?_⟩
  · simp [realPlaceGammaFactor_def, Multiset.filter_singleton, Multiset.countP_eq_card_filter,
      realPlaceMultiplicityPos_of_even even_two,
      realPlaceMultiplicityNeg_of_even even_two]
  · simp [realPlaceRootNumber_def, realPlaceRootExponent_def, Multiset.filter_singleton,
      realPlaceMultiplicityNeg_of_even even_two]

/-- At `s = 1/2`, for `H = {0, 1}` and `w = 1`, BLGGT's displayed quotient evaluated with Mathlib's
total gamma functions is `0`, because `Γ_ℂ(0)` takes the junk value `0`; the cancelled factor
`Γ_ℂ(1/2)` is nonzero. So the quotient agrees with the factor only off the poles of
`Γ_ℂ(s - w/2)`. -/
example (δ : ℤˣ) :
    Gammaℝ (1 / 2 - 1 / 2) * Gammaℝ (1 / 2 + 1 - 1 / 2) *
        (Gammaℂ (1 / 2 - 0) / Gammaℂ (1 / 2 - 1 / 2)) = 0 ∧
      realPlaceGammaFactor 1 δ {0, 1} (1 / 2) ≠ 0 := by
  have h0 : Gammaℂ 0 = 0 := by simp [Gammaℂ_def]
  refine ⟨by rw [show (1 / 2 : ℂ) - 1 / 2 = 0 by ring, h0, div_zero, mul_zero], ?_⟩
  have hE : realPlaceGammaFactor 1 δ {0, 1} = Gammaℂ := funext fun s ↦ by
    simp [realPlaceGammaFactor_def, Multiset.filter_singleton, Multiset.countP_eq_card_filter,
      realPlaceMultiplicityPos_of_even even_two, realPlaceMultiplicityNeg_of_even even_two]
  rw [hE]
  exact Gammaℂ_ne_zero_of_re_pos (by norm_num)

/-- A complex place with `H = {0}` and weight `0` has `L_v = Γ_ℂ` and `ε_v = 1`; with
`H = {0, 1}` and weight `1` it has `L_v = Γ_ℂ²` and `ε_v = -1`. -/
example : complexPlaceGammaFactor 0 {0} = Gammaℂ ∧ complexPlaceRootNumber 0 {0} = 1 ∧
    complexPlaceGammaFactor 1 {0, 1} = Gammaℂ ^ 2 ∧ complexPlaceRootNumber 1 {0, 1} = -1 := by
  refine ⟨funext fun s ↦ ?_, ?_, funext fun s ↦ ?_, ?_⟩
  · simp [complexPlaceGammaFactor_def]
  · simp [complexPlaceRootNumber_def, complexPlaceRootExponent_def]
  · simp [complexPlaceGammaFactor_def, sq]
  · simp [complexPlaceRootNumber_def, complexPlaceRootExponent_def]

/-- Rank zero: the empty Hodge multisets give factor and root number `1`. -/
example (w : ℤ) (δ : ℤˣ) (s : ℂ) :
    complexPlaceGammaFactor w 0 s = 1 ∧ complexPlaceRootNumber w 0 = 1 ∧
      realPlaceGammaFactor w δ 0 s = 1 ∧ realPlaceRootNumber w δ 0 = 1 := by
  simp

end Checks

end TauCeti.LFunctions
