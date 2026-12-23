/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Complex
public import TauCeti.Analysis.Complex.AppellHumbert.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.LinearAlgebra.Complex.Determinant
import Mathlib.Algebra.Ring.Int.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Appell–Humbert data of a lattice in $`\mathbb{C}`

Let $`\Lambda \subset \mathbb{C}` be a lattice with covolume $`A = \operatorname{covolume}(\Lambda)`
({name}`ZLattice.covolume`), the area of $`\mathbb{C} / \Lambda`. Its *Hermitian form*
({forward}`ZLattice.hermitianForm`) is $`H(z, u) = z \bar{u} / A`, complex linear in $`z` and
conjugate linear in $`u`. Its imaginary part $`E(u, v) = \operatorname{Im}(u \overline{v}) / A` is
integer valued on $`\Lambda \times \Lambda` ({forward}`ZLattice.exists_im_hermitianForm_eq_intCast`)
and $`\pm1` on every $`\mathbb{Z}`-basis of $`\Lambda`
({forward}`ZLattice.im_hermitianForm_basis_eq_one_or_eq_neg_one`), and the diagonal of $`H` is
$`H(u, u) = |u|^2 / A` ({forward}`ZLattice.hermitianForm_self`).

An *Appell–Humbert multiplier* for $`H` ({forward}`ZLattice.IsAppellHumbertMultiplier`) is a map
$`\chi : \Lambda \to U(1)` with $`\chi (l + m) = (-1)^E (l, m) \chi (l) \chi (m)`; with $`H` it
forms an Appell–Humbert datum {forward}`ZLattice.appellHumbertData` applied to Λ, χ and hχ, whose
form is $`B(l, z) = (\pi / A) \overline{l} z` and whose Riemann form is $`E`. The theta functions of
degree $`m` and the twisted translations of degree $`m` are those of the datum
{forward}`ZLattice.appellHumbertData` applied to Λ, χ and hχ, scaled by m, that is,
{name}`TauCeti.AppellHumbertData.thetaSpace` of $`m \cdot D` and
{name}`TauCeti.AppellHumbertData.twistedTranslate` of $`m \cdot D` by $`y`, and the automorphy
factor of degree $`m` is $`\chi(l)^m \exp(m \pi (z \overline{l} + |l|^2 / 2) / A)`
({forward}`ZLattice.factor_nsmul_appellHumbertData`).

The sign $`\varepsilon (l)`, equal to $`1` for $`l \in 2\Lambda` and to $`-1` otherwise
({forward}`ZLattice.sigmaSign`), is an Appell–Humbert multiplier
({forward}`ZLattice.isAppellHumbertMultiplier_sigmaSign`). It is the sign in the quasi-periodicity
$`\sigma (z + l) = \varepsilon (l) \exp (\eta (l) (z + l / 2)) \sigma (z)` of the Weierstrass sigma
function
({name (scope := "TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma")}`PeriodPair.weierstrassSigma_add_coe_of_div_two_mem`
and
{name (scope := "TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma")}`PeriodPair.weierstrassSigma_add_coe_of_div_two_notMem`).
The datum {forward}`ZLattice.sigmaSignData` of $`\Lambda`, of $`(H, \varepsilon)`, is that of the
reduced sigma function $`\sigma(z) \exp(-s_2 z^2 / 2)`, for a suitable constant $`s_2` of
$`\Lambda`, which is a theta function of degree one for it
({name (scope := "TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma")}`PeriodPair.reducedSigma_mem_thetaSpace_sigmaSignData`,
in the file of the reduced sigma function).

The area of $`\Lambda` is Mathlib's Lebesgue covolume {name}`ZLattice.covolume` of Λ, which for a
$`\mathbb{Z}`-basis $`a, b` is $`|\operatorname{Im}(\bar{a} b)|`
({name}`ZLattice.covolume_eq_abs_im`); no separate notion of area is introduced. The statements are
for any lattice $`\Lambda` in $`\mathbb{C}` (a discrete $`\mathbb{Z}`-submodule spanning
$`\mathbb{C}` over $`\mathbb{R}`); for a period pair $`L` they apply to {name}`PeriodPair.lattice`
of $`L`.

## Conventions

Following {name}`TauCeti.AppellHumbertData.ofHermitian`, the Hermitian form is complex linear in the
first variable and the Riemann form is $`E = \operatorname{Im} H`, so
$`E(u, v) = \operatorname{Im}(u \overline{v}) / A`. This is the negative of the form
$`\operatorname{Im}(\bar{u} v) / A` of the convention in which the Hermitian form is complex linear
in the second variable, under which positivity reads $`E(u, i u) > 0`; here it reads
$`E(i u, u) > 0` ({forward}`ZLattice.riemannForm_appellHumbertData_I_mul_self_pos`). The form $`B`
of the datum, and hence the theta functions, are the same in both conventions.

## Main declarations

* {forward}`ZLattice.hermitianForm`: the Hermitian form $`H(z, u) = z \bar{u} / A` of a lattice in
  $`\mathbb{C}`.
* {forward}`ZLattice.exists_im_hermitianForm_eq_intCast`: $`\operatorname{Im} H` is integral on
  $`\Lambda`.
* {forward}`ZLattice.mem_of_forall_im_hermitianForm_eq_intCast`: $`\Lambda` is self-dual for
  $`\operatorname{Im} H`.
* {forward}`ZLattice.im_hermitianForm_basis_eq_one_or_eq_neg_one`: $`\operatorname{Im} H = \pm1` on
  a basis.
* {forward}`ZLattice.IsAppellHumbertMultiplier`, {forward}`ZLattice.appellHumbertData`:
  Appell–Humbert multipliers for $`H` and their data.
* {forward}`ZLattice.isPositive_appellHumbertData`: the Riemann form of $`(H, \chi)` is positive.
* {forward}`ZLattice.sigmaSign`, {forward}`ZLattice.isAppellHumbertMultiplier_sigmaSign`,
  {forward}`ZLattice.sigmaSignData`: the sign $`\varepsilon`, squaring to $`1`
  ({forward}`ZLattice.sigmaSign_sq`), and the datum $`(H, \varepsilon)`, whose semicharacter, form,
  Riemann form and factor are {tactic}`simp` lemmas ({forward}`ZLattice.semichar_sigmaSignData`,
  {forward}`ZLattice.form_sigmaSignData_apply`, {forward}`ZLattice.riemannForm_sigmaSignData_apply`,
  {forward}`ZLattice.factor_sigmaSignData`).
* {forward}`ZLattice.norm_twistedTranslate_appellHumbertData_apply_zero`,
  {forward}`ZLattice.norm_twistedTranslate_sigmaSignData_apply_zero`: the norm of a twisted
  translate at $`0` is $`\|(T_u f)(0)\| = \exp(-\pi \|u\|^2 / (2 A)) \|f(u)\|`.
* {forward}`ZLattice.form_nsmul_appellHumbertData_mul_of_covolume_eq`,
  {forward}`ZLattice.twistedTranslate_nsmul_appellHumbertData_comp_mul_of_covolume_eq`: if
  $`\|a\|^2 A = N A'`, then pulling back the degree-$`n` form of $`\Lambda'` along $`z \mapsto a z`
  gives the degree-$`n N` form of $`\Lambda`, and twisted translations commute with pullback
  $`z \mapsto g(a z)`.

## Provenance

{forward}`ZLattice.hermitianForm`, {forward}`ZLattice.sigmaSign`,
{forward}`ZLattice.isAppellHumbertMultiplier_sigmaSign`,
{forward}`ZLattice.riemannForm_appellHumbertData_apply`, and
{forward}`ZLattice.im_hermitianForm_basis_eq_one_or_eq_neg_one` are adapted from the source's
Hermitian form of a period pair, its sign function, its Appell–Humbert lemma for the Hermitian form,
its formula for the Riemann form of the Hermitian form and its lemma that the Riemann form of the
periods is a sign (file [src/Lib/CM/Sigma/Basic.lean][Basic]) in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). There the objects are attached to a period pair and the area is
$`|\operatorname{Im}(\overline{\omega_1} \omega_2)|`; here they are attached to the lattice, with
the area its covolume. The isogenies of that file are in
{module}`TauCeti.Algebra.Module.ZLattice.Complex`.
{forward}`ZLattice.mem_of_forall_im_hermitianForm_eq_intCast` is adapted from the source's lemma on
the Riemann form of multiples of the periods and the second half of the proof of
[addSubgroupOf_dualLattice_nsmul_eq_range][Basic-198], in the same file.
{forward}`ZLattice.twistedTranslate_nsmul_appellHumbertData_comp_mul_of_covolume_eq` is adapted from
the source's lemma on twisted translation composed with an isogeny of CM lattices in
[grh/src/Lib/CM/Sigma/ThetaSections.lean][ThetaSections] of the same repository and commit,
generalized from CM lattices to arbitrary lattices in $`\mathbb{C}`.

## References

* A. Weil, _Elliptic Functions according to Eisenstein and Kronecker_, Springer, 1976.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, Springer,
  1994, I.5.
* C. Birkenhake, H. Lange, _Complex Abelian Varieties_, 2nd ed., Springer, 2004, Chapter 2.

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/Basic.lean
[Basic-198]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/Basic.lean#L198
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
-/

public section

open Complex Module
open scoped Real ComplexConjugate Pointwise

namespace ZLattice

variable (Λ : Submodule ℤ ℂ)

/-! ### The Hermitian form of a lattice -/

/-- The *Hermitian form* $`H(z, u) = z \bar{u} / A` of a lattice {lean}`Λ` in $`\mathbb{C}` of
covolume $`A`, complex linear in $`z` and conjugate linear in $`u`. In the Appell–Humbert datum of
{lean}`Λ` it gives the form $`B(l, z) = \pi H(z, l) = (\pi / A) \overline{l} z`. -/
noncomputable def hermitianForm : ℂ →L[ℂ] ℂ →L⋆[ℂ] ℂ :=
  ((covolume Λ)⁻¹ : ℂ) • innerSLFlip ℂ

/-- The defining formula $`H(z, u) = z \bar{u} / A`. -/
@[simp]
theorem hermitianForm_apply (z u : ℂ) : hermitianForm Λ z u = z * conj u / covolume Λ := by
  simp [hermitianForm, innerSLFlip_apply_apply, div_eq_inv_mul]

/-- The Hermitian form of a lattice is Hermitian: $`\operatorname{conj}(H(z, u)) = H(u, z)`. -/
theorem conj_hermitianForm (z u : ℂ) : conj (hermitianForm Λ z u) = hermitianForm Λ u z := by
  simp [hermitianForm_apply, mul_comm]

/-- The imaginary part $`E(u, v) = \operatorname{Im}(u \overline{v}) / A` of the Hermitian form. -/
theorem im_hermitianForm (u v : ℂ) :
    (hermitianForm Λ u v).im = (u * conj v).im / covolume Λ := by
  rw [hermitianForm_apply, div_ofReal_im]

/-- The diagonal of the Hermitian form of a lattice is $`H(u, u) = |u|^2 / A`. -/
theorem hermitianForm_self (u : ℂ) : hermitianForm Λ u u = (‖u‖ ^ 2 / covolume Λ : ℝ) := by
  rw [hermitianForm_apply, mul_conj', ofReal_div]
  push_cast
  ring

/-- If scaling the source by {lean}`a` gives covolume {lean}`r` times the target covolume, pulling
back the target's normalized Hermitian form along multiplication by {lean}`a` gives {lean}`r` times
the source form. -/
theorem hermitianForm_mul_of_covolume_eq {L M : Submodule ℤ ℂ} {a : ℂ} {r : ℝ}
    (hL : covolume L ≠ 0) (hM : covolume M ≠ 0)
    (hvol : ‖a‖ ^ 2 * covolume L = r * covolume M) (u v : ℂ) :
    hermitianForm M (a * u) (a * v) = (r : ℂ) * hermitianForm L u v := by
  have hdiv : ‖a‖ ^ 2 / covolume M = r / covolume L := (div_eq_div_iff hM hL).mpr hvol
  have h₁ : a * u * conj (a * v) = (‖a‖ ^ 2 : ℂ) * (u * conj v) := by
    rw [map_mul, ← mul_conj']
    ring
  have h₂ : (‖a‖ ^ 2 : ℂ) / (covolume M : ℂ) = (r : ℂ) / (covolume L : ℂ) := by
    exact_mod_cast hdiv
  calc
    hermitianForm M (a * u) (a * v) = ((‖a‖ ^ 2 : ℂ) / covolume M) * (u * conj v) := by
      rw [hermitianForm_apply, h₁, mul_div_right_comm]
    _ = (r : ℂ) * hermitianForm L u v := by rw [h₂, hermitianForm_apply]; ring

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- $`\operatorname{Im} H (b 0, b 1) = \pm1` for every $`\mathbb{Z}`-basis {lean}`b` of the lattice.
-/
theorem im_hermitianForm_basis_eq_one_or_eq_neg_one (b : Basis (Fin 2) ℤ Λ) :
    (hermitianForm Λ (b 0) (b 1)).im = 1 ∨ (hermitianForm Λ (b 0) (b 1)).im = -1 := by
  -- The numerator `Im (b 0 conj (b 1))` and the covolume `|Im (conj (b 0) b 1)|` agree up to sign.
  have hA := covolume_eq_abs_im Λ b
  have hpos := covolume_pos Λ
  rw [im_hermitianForm, TauCeti.im_mul_conj_eq_neg_im_conj_mul, hA]
  rw [hA] at hpos
  rcases abs_cases (conj (b 0 : ℂ) * b 1).im with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hpos ⊢
  · exact Or.inr (by rw [neg_div, div_self hpos.ne'])
  · exact Or.inl (div_self hpos.ne')

/-- In the coordinates of a period pair,
$`E(a \omega_1 + b \omega_2, c \omega_1 + d \omega_2) = \pm(a d - b c)`. -/
private theorem im_hermitianForm_periods (L : PeriodPair) (a b c d : ℤ) :
    (hermitianForm L.lattice (a * L.ω₁ + b * L.ω₂) (c * L.ω₁ + d * L.ω₂)).im = (a * d - b * c : ℤ) ∨
      (hermitianForm L.lattice (a * L.ω₁ + b * L.ω₂) (c * L.ω₁ + d * L.ω₂)).im =
        (-(a * d - b * c) : ℤ) := by
  have h := TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add (ω₁ := L.ω₁) (ω₂ := L.ω₂) a b c d
  push_cast at h
  -- `E` scales by the determinant `a d - b c` under the change of basis.
  have hscale : (hermitianForm L.lattice (a * L.ω₁ + b * L.ω₂) (c * L.ω₁ + d * L.ω₂)).im =
      (a * d - b * c : ℤ) * (hermitianForm L.lattice L.ω₁ L.ω₂).im := by
    rw [im_hermitianForm, im_hermitianForm, TauCeti.im_mul_conj_eq_neg_im_conj_mul,
      TauCeti.im_mul_conj_eq_neg_im_conj_mul, h]
    push_cast
    ring
  rcases im_hermitianForm_basis_eq_one_or_eq_neg_one L.lattice L.latticeBasis with hk | hk <;>
    rw [PeriodPair.latticeBasis_zero, PeriodPair.latticeBasis_one] at hk <;> rw [hscale, hk]
  · exact Or.inl (mul_one _)
  · exact Or.inr (by push_cast; ring)

/-- *The imaginary part of $`H` is integral on {lean}`Λ`.* -/
theorem exists_im_hermitianForm_eq_intCast (l m : Λ) :
    ∃ n : ℤ, (hermitianForm Λ l m).im = n := by
  obtain ⟨L, rfl⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ
  obtain ⟨a, b, hl⟩ := PeriodPair.mem_lattice.mp l.property
  obtain ⟨c, d, hm⟩ := PeriodPair.mem_lattice.mp m.property
  rw [← hl, ← hm]
  rcases im_hermitianForm_periods L a b c d with h | h <;> exact ⟨_, h⟩

variable {Λ} in
/-- *A lattice is self-dual for its Riemann form*: a point $`x \in \mathbb{C}` with
$`E (x, l) \in \mathbb{Z}` for every $`l \in \Lambda` lies in {lean}`Λ`. -/
theorem mem_of_forall_im_hermitianForm_eq_intCast {x : ℂ}
    (hx : ∀ l ∈ Λ, ∃ n : ℤ, (hermitianForm Λ x l).im = n) : x ∈ Λ := by
  -- With `E (ω₁, ω₂) = k = ±1`, `k x = E (x, ω₂) ω₁ - E (x, ω₁) ω₂`.
  obtain ⟨L, rfl⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ
  obtain ⟨p, hp⟩ := hx _ L.ω₁_mem_lattice
  obtain ⟨q, hq⟩ := hx _ L.ω₂_mem_lattice
  have key : ((hermitianForm L.lattice L.ω₁ L.ω₂).im : ℂ) * x =
      (hermitianForm L.lattice x L.ω₂).im * L.ω₁ - (hermitianForm L.lattice x L.ω₁).im * L.ω₂ := by
    simp only [im_hermitianForm, ofReal_div]
    linear_combination ((covolume L.lattice : ℂ))⁻¹ * TauCeti.im_mul_conj_mul L.ω₁ L.ω₂ x
  rw [hp, hq] at key
  push_cast at key
  have hk := im_hermitianForm_basis_eq_one_or_eq_neg_one L.lattice L.latticeBasis
  simp only [PeriodPair.latticeBasis_zero, PeriodPair.latticeBasis_one] at hk
  refine PeriodPair.mem_lattice.mpr ?_
  rcases hk with hk | hk <;> simp only [hk, ofReal_one, ofReal_neg, one_mul, neg_one_mul] at key
  · exact ⟨q, -p, by push_cast; linear_combination -key⟩
  · exact ⟨-q, p, by push_cast; linear_combination key⟩

/-! ### Appell–Humbert multipliers -/

/-- An *Appell–Humbert multiplier* for the Hermitian form $`H` of a lattice {lean}`Λ` in
$`\mathbb{C}`: a map $`\chi : \Lambda \to U(1)` with
$`\chi (l + m) = (-1)^E (l, m) \chi (l) \chi (m)`, where $`E = \operatorname{Im} H` is integer
valued on {lean}`Λ`. These are the semicharacters {lean}`χ` for which $`(H, \chi)` is an
Appell–Humbert datum ({forward}`ZLattice.appellHumbertData`). -/
abbrev IsAppellHumbertMultiplier (χ : Λ → Circle) : Prop :=
  ∀ (l m : Λ) (n : ℤ), (hermitianForm Λ l m).im = n → (χ (l + m) : ℂ) = (-1) ^ n * χ l * χ m

/-- The *Appell–Humbert datum* $`(H, \chi)` of a lattice {lean}`Λ` in $`\mathbb{C}` and an
Appell–Humbert multiplier {lean}`χ` for its Hermitian form. Its form is
$`B(l, z) = (\pi / A) \overline{l} z` ({forward}`ZLattice.form_appellHumbertData_apply`) and its
Riemann form is $`E(u, v) = \operatorname{Im}(u \overline{v}) / A`
({forward}`ZLattice.riemannForm_appellHumbertData_apply`). The theta functions of degree $`m` for
{lean}`χ` are {name}`TauCeti.AppellHumbertData.thetaSpace` of $`m` times
{forward}`ZLattice.appellHumbertData` applied to Λ, χ and hχ. -/
noncomputable def appellHumbertData (χ : Λ → Circle) (hχ : IsAppellHumbertMultiplier Λ χ) :
    TauCeti.AppellHumbertData Λ :=
  .ofHermitian (hermitianForm Λ) (conj_hermitianForm Λ) (exists_im_hermitianForm_eq_intCast Λ)
    χ hχ

variable {Λ} {χ : Λ → Circle} (hχ : IsAppellHumbertMultiplier Λ χ)

/-- The form of the Appell–Humbert datum of a lattice is $`B(l, z) = (\pi / A) \overline{l} z`. -/
@[simp]
theorem form_appellHumbertData_apply (l z : ℂ) :
    (appellHumbertData Λ χ hχ).form l z = π / covolume Λ * (conj l * z) := by
  rw [appellHumbertData, TauCeti.AppellHumbertData.form_ofHermitian_apply, hermitianForm_apply]
  ring

/-- The semicharacter of the Appell–Humbert datum of a lattice is the multiplier {lean}`χ`. -/
@[simp]
theorem semichar_appellHumbertData : (appellHumbertData Λ χ hχ).semichar = χ := by
  rw [appellHumbertData, TauCeti.AppellHumbertData.semichar_ofHermitian]

/-- The Riemann form of the Appell–Humbert datum of a lattice is
$`E(u, v) = \operatorname{Im}(u \overline{v}) / A`. -/
@[simp]
theorem riemannForm_appellHumbertData_apply (u v : ℂ) :
    (appellHumbertData Λ χ hχ).riemannForm u v = (u * conj v).im / covolume Λ := by
  rw [appellHumbertData, TauCeti.AppellHumbertData.riemannForm_ofHermitian_apply,
    im_hermitianForm]

/-- *The Riemann form is positive*: $`E(i u, u) = |u|^2 / A > 0` for $`u \ne 0`. -/
theorem riemannForm_appellHumbertData_I_mul_self_pos {u : ℂ} (hu : u ≠ 0) :
    0 < (appellHumbertData Λ χ hχ).riemannForm (I * u) u := by
  simp only [riemannForm_appellHumbertData_apply, mul_assoc, mul_conj', ← ofReal_pow, I_mul_im,
    ofReal_re]
  exact div_pos (by positivity) (covolume_pos Λ)

/-- The Riemann form $`E = \operatorname{Im} H` of the Appell–Humbert datum $`(H, \chi)` of a
lattice is positive. -/
theorem isPositive_appellHumbertData : (appellHumbertData Λ χ hχ).IsPositive :=
  (TauCeti.AppellHumbertData.isPositive_iff _).mpr fun _ hu ↦ by
    simpa [smul_eq_mul] using riemannForm_appellHumbertData_I_mul_self_pos hχ hu

/-- The Riemann form of the Appell–Humbert datum of a lattice is $`\pm1` on every
$`\mathbb{Z}`-basis. -/
theorem riemannForm_appellHumbertData_basis_eq_one_or_eq_neg_one (b : Basis (Fin 2) ℤ Λ) :
    (appellHumbertData Λ χ hχ).riemannForm (b 0) (b 1) = 1 ∨
      (appellHumbertData Λ χ hχ).riemannForm (b 0) (b 1) = -1 := by
  simpa only [appellHumbertData, TauCeti.AppellHumbertData.riemannForm_ofHermitian_apply] using
    im_hermitianForm_basis_eq_one_or_eq_neg_one Λ b

/-- The factor of automorphy of the Appell–Humbert datum of a lattice is
$`e_l(z) = \chi(l) \exp(\pi (z \overline{l} + |l|^2 / 2) / A)`. -/
@[simp]
theorem factor_appellHumbertData (l : Λ) (z : ℂ) :
    (appellHumbertData Λ χ hχ).factor l z =
      χ l * exp (π * (z * conj (l : ℂ) + ‖(l : ℂ)‖ ^ 2 / 2) / covolume Λ) := by
  rw [appellHumbertData, TauCeti.AppellHumbertData.factor_ofHermitian, hermitianForm_apply,
    hermitianForm_apply, mul_conj']
  congr 2
  ring

/-- *The factor of automorphy of degree {lean}`m`*: for the datum $`m \cdot (H, \chi)`,
$`e_l(z) = \chi(l)^m \exp(m \pi (z \overline{l} + |l|^2 / 2) / A)`. -/
theorem factor_nsmul_appellHumbertData (m : ℕ) (l : Λ) (z : ℂ) :
    (m • appellHumbertData Λ χ hχ).factor l z =
      χ l ^ m * exp (m * π * (z * conj (l : ℂ) + ‖(l : ℂ)‖ ^ 2 / 2) / covolume Λ) := by
  rw [TauCeti.AppellHumbertData.factor_nsmul, factor_appellHumbertData, mul_pow,
    ← exp_natCast_mul]
  congr 2
  ring

/-- *The theta functions of degree {lean}`m`* for an Appell–Humbert multiplier {lean}`χ`: the entire
{lean}`f` with $`f(z + l) = \chi(l)^m \exp(m \pi (z \overline{l} + |l|^2 / 2) / A) f(z)` for
$`l \in \Lambda`. -/
theorem mem_thetaSpace_nsmul_appellHumbertData_iff (m : ℕ) {f : ℂ → ℂ} :
    f ∈ (m • appellHumbertData Λ χ hχ).thetaSpace ↔ Differentiable ℂ f ∧ ∀ (l : Λ) (z : ℂ),
      f (z + l) =
        χ l ^ m * exp (m * π * (z * conj (l : ℂ) + ‖(l : ℂ)‖ ^ 2 / 2) / covolume Λ) * f z := by
  simp only [TauCeti.AppellHumbertData.mem_thetaSpace_iff, factor_nsmul_appellHumbertData]

/-! ### The sign $`\varepsilon` -/

variable (Λ) in
open Classical in
/-- The sign $`\varepsilon (l)` of a lattice {lean}`Λ` in $`\mathbb{C}`: $`1` if $`l \in 2\Lambda`,
that is $`l / 2 \in \Lambda`, and $`-1` otherwise. It is an Appell–Humbert multiplier
({forward}`ZLattice.isAppellHumbertMultiplier_sigmaSign`), and it is the sign in the transformation
law of the (reduced) sigma function of {lean}`Λ`. -/
noncomputable def sigmaSign (l : Λ) : Circle :=
  if (l : ℂ) / 2 ∈ Λ then 1 else -1

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- $`\varepsilon (l) = 1` for $`l \in 2\Lambda`. -/
theorem sigmaSign_of_div_two_mem {l : Λ} (hl : (l : ℂ) / 2 ∈ Λ) : sigmaSign Λ l = 1 := by
  classical
  simp [sigmaSign, hl]

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- $`\varepsilon (l) = -1` for $`l \notin 2\Lambda`. -/
theorem sigmaSign_of_div_two_notMem {l : Λ} (hl : (l : ℂ) / 2 ∉ Λ) : sigmaSign Λ l = -1 := by
  classical
  simp [sigmaSign, hl]

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- $`\varepsilon` is even: $`\varepsilon (-l) = \varepsilon (l)`. -/
@[simp]
theorem sigmaSign_neg (l : Λ) : sigmaSign Λ (-l) = sigmaSign Λ l := by
  classical
  simp [sigmaSign, neg_div]

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The value of $`\varepsilon` as a complex number. -/
theorem coe_sigmaSign (l : Λ) :
    (sigmaSign Λ l : ℂ) = (open Classical in if (l : ℂ) / 2 ∈ Λ then 1 else -1) := by
  classical
  unfold sigmaSign
  split_ifs <;> simp

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The sign $`\varepsilon` squares to $`1`: $`\varepsilon (l)^2 = 1`. -/
@[simp]
theorem sigmaSign_sq (l : Λ) : sigmaSign Λ l ^ 2 = 1 := by
  classical
  unfold sigmaSign
  split_ifs <;> simp

variable (Λ) in
/-- *The sign $`\varepsilon` is an Appell–Humbert multiplier*:
$`\varepsilon (l + m) = (-1)^E (l, m) \varepsilon (l) \varepsilon (m)` for $`l, m \in \Lambda`. -/
theorem isAppellHumbertMultiplier_sigmaSign : IsAppellHumbertMultiplier Λ (sigmaSign Λ) := by
  -- In coordinates `l = a ω₁ + b ω₂`, `m = c ω₁ + d ω₂` for a basis, `E (l, m) = ±(a d - b c)` and
  -- `ε` depends only on the parities of the coordinates, so the law is a parity check.
  intro l m n hn
  obtain ⟨L, rfl⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ
  obtain ⟨a, b, hl⟩ := PeriodPair.mem_lattice.mp l.property
  obtain ⟨c, d, hm⟩ := PeriodPair.mem_lattice.mp m.property
  have hlm : ((l + m : L.lattice) : ℂ) = (a + c : ℤ) * L.ω₁ + (b + d : ℤ) * L.ω₂ := by
    rw [Submodule.coe_add, ← hl, ← hm]
    push_cast
    ring
  -- `n = ±(a d - b c)`, so `n` has the parity of `a d - b c`.
  have hn' : Even n ↔ Even (a * d - b * c) := by
    rw [← hl, ← hm] at hn
    rcases im_hermitianForm_periods L a b c d with h | h <;>
      obtain rfl := Int.cast_injective (α := ℝ) (hn.symm.trans h)
    · rfl
    · exact even_neg
  simp only [coe_sigmaSign, hlm, ← hl, ← hm, PeriodPair.div_two_mem_lattice_iff,
    neg_one_zpow_eq_ite]
  grind [Int.even_add, Int.even_sub]

variable (Λ) in
/-- The *Appell–Humbert datum $`(H, \varepsilon)`* of a lattice {lean}`Λ` in $`\mathbb{C}`: the
datum of the reduced sigma function $`\sigma(z) \exp(-s_2 z^2 / 2)` of {lean}`Λ`, which is a theta
function of degree one for it
({name (scope := "TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma")}`PeriodPair.reducedSigma_mem_thetaSpace_sigmaSignData`).
-/
noncomputable def sigmaSignData : TauCeti.AppellHumbertData Λ :=
  appellHumbertData Λ (sigmaSign Λ) (isAppellHumbertMultiplier_sigmaSign Λ)

variable (Λ) in
/-- The datum $`(H, \varepsilon)` is the Appell–Humbert datum of {lean}`Λ` for the multiplier
$`\varepsilon`. -/
theorem sigmaSignData_def : sigmaSignData Λ =
    appellHumbertData Λ (sigmaSign Λ) (isAppellHumbertMultiplier_sigmaSign Λ) := by
  rw [sigmaSignData]

variable (Λ) in
/-- The Riemann form of the sigma-sign datum $`(H, \varepsilon)` is positive. -/
theorem isPositive_sigmaSignData : (sigmaSignData Λ).IsPositive := by
  rw [sigmaSignData_def]
  exact isPositive_appellHumbertData _

variable (Λ) in
/-- The semicharacter of the datum $`(H, \varepsilon)` is the sign $`\varepsilon`. -/
@[simp]
theorem semichar_sigmaSignData : (sigmaSignData Λ).semichar = sigmaSign Λ := by
  rw [sigmaSignData_def, semichar_appellHumbertData]

/-- The semicharacter $`\varepsilon` of the datum $`(H, \varepsilon)` squares to $`1`. -/
theorem semichar_sigmaSignData_sq (l : Λ) : (sigmaSignData Λ).semichar l ^ 2 = 1 := by
  rw [semichar_sigmaSignData, sigmaSign_sq]

open TauCeti.AppellHumbertData in
/-- In the translated sigma datum at a half-period {lean}`t`, the semicharacter at {lean}`l` is the
product of the sigma signs at $`2t` and $`2t + l`. -/
theorem semichar_sigmaSignData_add_ofAddChar_riemannChar {t : ℂ} (ht : 2 * t ∈ Λ) (l : Λ) :
    (sigmaSignData Λ + ofAddChar ((sigmaSignData Λ).riemannChar t)).semichar l =
      sigmaSign Λ ⟨2 * t, ht⟩ * sigmaSign Λ (⟨2 * t, ht⟩ + l) := by
  let D := sigmaSignData Λ
  let w : Λ := ⟨2 * t, ht⟩
  have he : π * D.riemannForm w l = 2 * π * D.riemannForm t l := by
    simp only [w, two_mul, map_add, LinearMap.add_apply]
    ring
  have hsq : sigmaSign Λ w * sigmaSign Λ w = 1 := by
    simpa only [pow_two] using sigmaSign_sq w
  have hadd : sigmaSign Λ (w + l) =
      Circle.exp (2 * π * D.riemannForm t l) * sigmaSign Λ w * sigmaSign Λ l := by
    simpa only [he, D, semichar_sigmaSignData] using D.semichar_add_eq_circleExp_mul w l
  simp only [semichar_add, Pi.mul_apply, semichar_ofAddChar, semichar_sigmaSignData,
    riemannChar_apply]
  calc
    _ = (sigmaSign Λ w * sigmaSign Λ w) *
        (sigmaSign Λ l * Circle.exp (2 * π * D.riemannForm t l)) := by rw [hsq, one_mul]
    _ = sigmaSign Λ w * sigmaSign Λ (w + l) := by rw [hadd]; ac_rfl

variable (Λ) in
/-- The form of the datum $`(H, \varepsilon)` is $`B(l, z) = (\pi / A) \overline{l} z`. -/
@[simp]
theorem form_sigmaSignData_apply (l z : ℂ) :
    (sigmaSignData Λ).form l z = π / covolume Λ * (conj l * z) := by
  rw [sigmaSignData_def, form_appellHumbertData_apply]

variable (Λ) in
/-- The Riemann form of the datum $`(H, \varepsilon)` is
$`E(u, v) = \operatorname{Im}(u \overline{v}) / A`. -/
@[simp]
theorem riemannForm_sigmaSignData_apply (u v : ℂ) :
    (sigmaSignData Λ).riemannForm u v = (u * conj v).im / covolume Λ := by
  rw [sigmaSignData_def, riemannForm_appellHumbertData_apply]

variable (Λ) in
/-- The factor of automorphy of the datum $`(H, \varepsilon)` is
$`e_l(z) = \varepsilon(l) \exp(\pi (z \overline{l} + |l|^2 / 2) / A)`. -/
@[simp]
theorem factor_sigmaSignData (l : Λ) (z : ℂ) :
    (sigmaSignData Λ).factor l z =
      sigmaSign Λ l * exp (π * (z * conj (l : ℂ) + ‖(l : ℂ)‖ ^ 2 / 2) / covolume Λ) := by
  rw [sigmaSignData_def, factor_appellHumbertData]

/-! ### Norms of twisted translates -/

variable (Λ) in
/-- Explicit norm of the twisted translate by {lean}`u` evaluated at $`0` for a plane lattice
Appell–Humbert datum:
$`\|(T_u f)(0)\| = \exp(-\pi \|u\|^2 / (2 \operatorname{covolume}(\Lambda))) \cdot \|f(u)\|`. -/
theorem norm_twistedTranslate_appellHumbertData_apply_zero (f : ℂ → ℂ) (u : ℂ) :
    ‖(appellHumbertData Λ χ hχ).twistedTranslate u f 0‖ =
      Real.exp (-(π * ‖u‖ ^ 2 / (2 * covolume Λ))) * ‖f u‖ := by
  have hform : (appellHumbertData Λ χ hχ).form u u =
      ((π * ‖u‖ ^ 2 / covolume Λ : ℝ) : ℂ) := by
    rw [form_appellHumbertData_apply, Complex.conj_mul', ← Complex.ofReal_pow]
    push_cast
    ring
  simp only [TauCeti.AppellHumbertData.twistedTranslate_apply, map_zero, zero_add, hform,
    norm_mul, Complex.norm_exp]
  congr 2
  rw [neg_re, div_ofNat_re, ofReal_re]
  ring

variable (Λ) in
/-- Explicit norm of the twisted translate by {lean}`u` evaluated at $`0` for the datum
$`(H, \varepsilon)`:
$`\|(T_u f)(0)\| = \exp(-\pi \|u\|^2 / (2 \operatorname{covolume}(\Lambda))) \cdot \|f(u)\|`. -/
theorem norm_twistedTranslate_sigmaSignData_apply_zero (f : ℂ → ℂ) (u : ℂ) :
    ‖(sigmaSignData Λ).twistedTranslate u f 0‖ =
      Real.exp (-(π * ‖u‖ ^ 2 / (2 * covolume Λ))) * ‖f u‖ := by
  rw [sigmaSignData_def, norm_twistedTranslate_appellHumbertData_apply_zero]


/-! ### Pullback along multiplication maps -/

section Pullback

variable {Λ Λ' : Submodule ℤ ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ] [DiscreteTopology Λ']
  [IsZLattice ℝ Λ'] {χ : Λ → Circle} {ψ : Λ' → Circle}

/-- If $`\|a\|^2 \operatorname{covolume}(\Lambda) = N \operatorname{covolume}(\Lambda')`, the
degree-$`n \cdot N` form for {lean}`Λ` is the pullback along $`z \mapsto a \cdot z` of the
degree-{lean}`n` form for {lean}`Λ'`, independently of the multipliers. -/
theorem form_nsmul_appellHumbertData_mul_of_covolume_eq {a : ℂ} {N : ℕ}
    (hχ : IsAppellHumbertMultiplier Λ χ) (hψ : IsAppellHumbertMultiplier Λ' ψ)
    (hcov : ‖a‖ ^ 2 * covolume Λ = N * covolume Λ') (n : ℕ) (v w : ℂ) :
    ((n * N) • appellHumbertData Λ χ hχ).form v w =
      (n • appellHumbertData Λ' ψ hψ).form (a * v) (a * w) := by
  have hH := hermitianForm_mul_of_covolume_eq (covolume_pos Λ).ne' (covolume_pos Λ').ne' hcov w v
  simp only [ofReal_natCast] at hH
  simp only [TauCeti.AppellHumbertData.form_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_apply, smul_eq_mul, form_appellHumbertData_apply, Nat.cast_mul]
  calc
    _ = (n : ℂ) * π * ((N : ℂ) * hermitianForm Λ w v) := by rw [hermitianForm_apply]; ring
    _ = _ := by rw [← hH, hermitianForm_apply]; ring

/-- Twisted translation commutes with pullback {lean}`fun z ↦ g (a * z)` when
$`\|a\|^2 \operatorname{covolume}(\Lambda) = N \operatorname{covolume}(\Lambda')`. -/
theorem twistedTranslate_nsmul_appellHumbertData_comp_mul_of_covolume_eq {a : ℂ} {N : ℕ}
    (hχ : IsAppellHumbertMultiplier Λ χ) (hψ : IsAppellHumbertMultiplier Λ' ψ)
    (hcov : ‖a‖ ^ 2 * covolume Λ = N * covolume Λ') (n : ℕ) (g : ℂ → ℂ) (u : ℂ) :
    ((n * N) • appellHumbertData Λ χ hχ).twistedTranslate u (fun z ↦ g (a * z)) =
      fun z ↦ (n • appellHumbertData Λ' ψ hψ).twistedTranslate (a * u) g (a * z) := by
  funext z
  simp only [TauCeti.AppellHumbertData.twistedTranslate_apply,
    form_nsmul_appellHumbertData_mul_of_covolume_eq hχ hψ hcov, mul_add]

end Pullback

end ZLattice
