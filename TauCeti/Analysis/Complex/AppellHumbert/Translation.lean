/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Basic
public import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted translations of theta functions

Let $`D = (B, \chi)` be an Appell–Humbert datum for a subgroup $`L` of a complex normed space $`V`,
with Riemann form $`E` ({name}`TauCeti.AppellHumbertData`). The *twisted translation* by $`a \in V`
({forward}`TauCeti.AppellHumbertData.twistedTranslate`) is the complex linear map on functions
$`V \to \mathbb{C}`

$`(T_a f) (z) = \exp (-(B (a, z) + B (a, a) / 2)) f (z + a)`.

For instance $`(T_{u + u} f) (-u) = f (u)`
({forward}`TauCeti.AppellHumbertData.twistedTranslate_add_self_apply_neg`).

When $`V` is finite-dimensional and $`L` is a full lattice, it is the analytic form of the pull-back
along the translation $`t_a` of the torus $`V / L`. The geometric interpretations below assume these
classical hypotheses; the analytic definitions and results do not require them. It maps the theta
functions of $`D` to those of the datum whose semicharacter is twisted by the unitary character
$`\exp(2\pi i E(a, \cdot))` of $`L`
({forward}`TauCeti.AppellHumbertData.twistedTranslate_mem_thetaSpace`). This is the statement
$`t_a^* L(H, \alpha) \cong L(H, \alpha \cdot \exp(2\pi i E(a, \cdot)))` at the level of theta
functions; line bundles on the torus are not formalized here. The twisted data are the sums
$`D + \operatorname{ofAddChar}(\psi)` with the topologically trivial data
{forward}`TauCeti.AppellHumbertData.ofAddChar` ψ, $`B = 0` and semicharacter a character $`\psi` of
$`L`. The theta functions of $`\operatorname{ofAddChar}(\psi)` are the entire maps with
$`f (z + l) = \psi (l) f (z)` ({forward}`TauCeti.AppellHumbertData.mem_thetaSpace_ofAddChar_iff`),
the holomorphic sections of the flat unitary line bundle of $`\psi` studied in
{module -checked}`TauCeti.Analysis.Complex.QuasiPeriodic.Basic`. The twist is trivial exactly when
$`a` lies in the dual of $`L` for $`E`
({forward}`TauCeti.AppellHumbertData.riemannChar_eq_one_iff`), and then $`T_a` preserves the theta
functions of $`D`
({forward}`TauCeti.AppellHumbertData.twistedTranslate_mem_thetaSpace_of_mem_dualSubmodule`). On a
theta function, translation by $`l \in L` is multiplication by $`\chi (l)`
({forward}`TauCeti.AppellHumbertData.twistedTranslate_eq_smul_of_mem_thetaSpace`); at a torsion
point $`u`, if $`\chi^2 = 1`, changing $`u` by $`l \in L` multiplies $`T_u f` by a root of unity, so
it preserves the norms of its values under any ring homomorphism from $`\mathbb{C}` to a normed
field ({forward}`TauCeti.AppellHumbertData.norm_map_twistedTranslate_add_of_mem_thetaSpace`).

The twisted translations satisfy the Heisenberg relations:
$`T_u T_v = \exp(-\pi i E(u, v)) T_{u + v}`
({forward}`TauCeti.AppellHumbertData.twistedTranslate_twistedTranslate`), so two of them commute up
to the phase $`\exp(2\pi i E(v, u))`
({forward}`TauCeti.AppellHumbertData.twistedTranslate_twistedTranslate_eq_smul_swap`). They are
compatible with products and powers of theta functions. A translate $`T_a f` of a theta function is
an eigenvector of every $`T_l`, $`l \in L`
({forward}`TauCeti.AppellHumbertData.twistedTranslate_twistedTranslate_eq_smul_of_mem_thetaSpace`),
and $`(T_a f) (-z) = (T_{-a} (f \circ -)) (z)`
({forward}`TauCeti.AppellHumbertData.twistedTranslate_neg_comp_neg`,
{forward}`TauCeti.AppellHumbertData.normalizedTranslate_neg_comp_neg`); if $`\chi^2 = 1`, the
reflection $`z \mapsto f (-z)` of a theta function is one
({forward}`TauCeti.AppellHumbertData.comp_neg_mem_thetaSpace`). For $`a` in the dual $`L^\perp` of
$`L`, the restriction $`U_a` of $`T_a` to the theta functions of $`D`
({forward}`TauCeti.AppellHumbertData.twistedTranslateEnd`) satisfies the same relations as
endomorphisms.

*Normalised translations.* For a complex linear endomorphism $`b` of $`V`, the normalised
translation $`N_x = \chi_b (x)^{-1} T_x` ({forward}`TauCeti.AppellHumbertData.normalizedTranslate`)
divides $`T_x` by the canonical multiplier $`\chi_b(x) = \exp(\pi i E(x, b(x)))`. If
$`E(b(u), w) + E(u, b(w)) = E(u, w)`, they satisfy the Heisenberg law
$`N_x N_y = \exp(2\pi i E(y, b(x))) N_{x + y}`
({forward}`TauCeti.AppellHumbertData.normalizedTranslate_normalizedTranslate`), and the theta
functions of the datum $`(B, \chi_b)` of {name}`TauCeti.AppellHumbertData.ofCanonicalSemichar` are
the entire functions fixed by every $`N_l`, $`l \in L`
({forward}`TauCeti.AppellHumbertData.mem_thetaSpace_ofCanonicalSemichar_iff`). The Riemann form here
is $`E = \operatorname{Im} H`. With the opposite convention
$`E_B (u, v) = \operatorname{Im} (B (u, v) - B (v, u)) / 2\pi = -E (u, v)`, used for instance for
the canonical factors of Birkenhake–Lange, Section 3.1, the multiplier $`\exp(\pi i E_B(b(x), x))`
is $`\exp(\pi i E(x, b(x)))`, and the phase $`\exp(2\pi i E_B(b(x), y))` is
$`\exp(2\pi i E(y, b(x)))`. If $`b` satisfies $`E(b(u), w) + E(u, b(w)) = E(u, w)` and $`E(b(l), m)`
is an integer for $`l, m \in L` (for instance if $`b` maps $`L` into itself), then the Heisenberg
phase vanishes on $`L`: $`N_l N_m = N_{l + m}` for $`l, m \in L`
({forward}`TauCeti.AppellHumbertData.normalizedTranslate_normalizedTranslate_of_mem`). If instead
$`b(a)` lies in the dual of $`L` and $`y - a \in L`, then $`N_y f = N_a f` for every $`f` fixed by
$`N_{y - a}` ({forward}`TauCeti.AppellHumbertData.normalizedTranslate_eq_of_sub_mem`). For every
$`b`, the normalised translations are injective
({forward}`TauCeti.AppellHumbertData.normalizedTranslate_injective`) and, like the twisted
translations ({forward}`TauCeti.AppellHumbertData.differentiable_twistedTranslate`), preserve entire
functions ({forward}`TauCeti.AppellHumbertData.differentiable_normalizedTranslate`). If the
semicharacter of $`D` is the canonical multiplier $`\chi_b` on $`L`, an entire function on which
each $`N_l`, $`l \in L`, acts by $`\psi (l)` for a unitary character $`\psi` of $`L` is a theta
function of $`D + \operatorname{ofAddChar}(\psi)`
({forward}`TauCeti.AppellHumbertData.mem_thetaSpace_add_ofAddChar_of_normalizedTranslate`).

## Main declarations

* {forward}`TauCeti.AppellHumbertData.twistedTranslate`: the twisted translation $`T_a`.
* {forward}`TauCeti.AppellHumbertData.ofAddChar`: the datum $`(0, \psi)` of a unitary character
  $`\psi` of $`L`.
* {forward}`TauCeti.AppellHumbertData.riemannChar`: the character $`\exp(2\pi i E(a, \cdot))` of
  $`L`.
* {forward}`TauCeti.AppellHumbertData.twistedTranslate_twistedTranslate`,
  {forward}`TauCeti.AppellHumbertData.twistedTranslate_twistedTranslate_eq_smul_swap`:
  the Heisenberg relations.
* {forward}`TauCeti.AppellHumbertData.twistedTranslate_mem_thetaSpace`: translation twists the
  semicharacter by $`\exp(2\pi i E(a, \cdot))`.
* {forward}`TauCeti.AppellHumbertData.twistedTranslateEnd`: the twisted translation by
  $`a \in L^\perp` as an endomorphism of the theta functions.
* {forward}`TauCeti.AppellHumbertData.normalizedTranslate`: the normalised translation $`N_x`, and
  its Heisenberg law {forward}`TauCeti.AppellHumbertData.normalizedTranslate_normalizedTranslate`.
* {forward}`TauCeti.AppellHumbertData.normalizedTranslate_zero`,
  {forward}`TauCeti.AppellHumbertData.normalizedTranslate_normalizedTranslate_of_mem`,
  {forward}`TauCeti.AppellHumbertData.normalizedTranslate_eq_of_sub_mem`,
  {forward}`TauCeti.AppellHumbertData.normalizedTranslate_injective`,
  {forward}`TauCeti.AppellHumbertData.differentiable_twistedTranslate`,
  {forward}`TauCeti.AppellHumbertData.differentiable_normalizedTranslate`.
* {forward}`TauCeti.AppellHumbertData.mem_thetaSpace_add_ofAddChar_of_normalizedTranslate`:
  eigenfunctions of the normalised translations are theta functions of a twisted datum.

## Provenance

{forward}`TauCeti.AppellHumbertData.twistedTranslate` and its lemmas are adapted from
New.RealComplexForm.thetaShift, New.thetaShift\_apply\_apply, New.differentiable\_thetaShift,
New.thetaShift\_zero, New.thetaShift\_mul, New.thetaShift\_pow, New.thetaShift\_of\_mem,
New.IsAppellHumbert.thetaShift\_thetaShift, New.IsAppellHumbert.thetaShift\_comm,
New.IsAppellHumbert.thetaShift\_add\_eq\_smul\_of\_mem, New.IsAppellHumbert.thetaShift\_mem,
New.IsAppellHumbert.thetaShift\_mem\_of\_mem\_dualLattice and New.IsAppellHumbert.mul\_riemannPhase
(file [src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean][AppellHumbertData]) in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). The phases are restated for the Riemann form $`E = \operatorname{Im} H`, the
negative of the source's. The description of the twist through the data
{forward}`TauCeti.AppellHumbertData.ofAddChar` of characters and the characterization
{forward}`TauCeti.AppellHumbertData.riemannChar_eq_one_iff` are new here.
{forward}`TauCeti.AppellHumbertData.normalizedTranslate`,
{forward}`TauCeti.AppellHumbertData.normalizedTranslate_normalizedTranslate` and
{forward}`TauCeti.AppellHumbertData.mem_thetaSpace_ofCanonicalSemichar_iff` are adapted from
New.ThetaTori.normalizedShift, New.IsAppellHumbert.normalizedShift\_normalizedShift and
New.ThetaTori.mem\_thetaSpace\_iff\_normalizedShift, and
{forward}`TauCeti.AppellHumbertData.twistedTranslateEnd` from the endomorphisms of
New.IsAppellHumbert.linearIndependent\_thetaShiftEnd\_out (file
[src/Lib/Shimura/ComplexTheta/DimensionFormula.lean][DimensionFormula]), and
{forward}`TauCeti.AppellHumbertData.twistedTranslate_mul_twistedTranslate_sub_mem_thetaSpace` from
the proof of [New.ThetaTori.bddAbove\_of\_mem\_sizes][TorsionSizes-274] (file
[src/Lib/Shimura/GoodReduction/TorsionSizes.lean][TorsionSizes]), and
{forward}`TauCeti.AppellHumbertData.deriv_twistedTranslate_comp_mul_ne_zero` from
New.CMLattice.deriv\_twistedTranslate\_theta\_comp\_mul\_ne\_zero (file
[grh/src/Lib/CM/Sigma/ThetaSections.lean][ThetaSections], generalized to
{name}`TauCeti.AppellHumbertData`), at the same commit.
{forward}`TauCeti.AppellHumbertData.twistedTranslate_add_two_mul_nsmul_of_mem_thetaSpace` and
{forward}`TauCeti.AppellHumbertData.twistedTranslate_comp_zsmul_mem_thetaSpace` are adapted and
generalized from New.CMLattice.twistedTranslate\_theta\_add\_two\_mul,
New.CMLattice.twistedTranslate\_theta\_eq\_of\_isIntegral, and
New.CMLattice.twistedTranslate\_theta\_comp\_intCast\_mul\_mem, and
{forward}`TauCeti.AppellHumbertData.twistedTranslate_add_self_apply_neg` from
New.CMLattice.twistedTranslate\_add\_self\_apply\_neg (file
[grh/src/Lib/CM/ConjugateCurve.lean][ConjugateCurve]), at the same commit.

## References

* C. Birkenhake, H. Lange, _Complex Abelian Varieties_, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 2 (the translates $`t_v^* L(H, \alpha)`) and Section 3.1 (canonical factors).
* D. Mumford, _Abelian Varieties_, Tata Institute of Fundamental Research, 1970, Chapter I, §2
  (line bundles on a complex torus) and Chapter IV, §23 (the theta group).

[AppellHumbertData]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[DimensionFormula]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ComplexTheta/DimensionFormula.lean
[TorsionSizes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/GoodReduction/TorsionSizes.lean
[TorsionSizes-274]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/GoodReduction/TorsionSizes.lean#L274
[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
[ConjugateCurve]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/ConjugateCurve.lean
-/

public section

open Complex
open scoped Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D D' : AppellHumbertData L)

/-! ### Data of unitary characters -/

/-- The topologically trivial Appell–Humbert datum $`(0, \psi)` of a unitary character {lean}`ψ` of
{lean}`L`; its factor of automorphy is $`\psi (l)`
({forward}`TauCeti.AppellHumbertData.factor_ofAddChar`). -/
noncomputable def ofAddChar (ψ : AddChar L Circle) : AppellHumbertData L where
  form := 0
  re_form_comm _ _ := rfl
  semichar := ψ
  semichar_add_eq_circleExp_mul_mul l m := by simp [AddChar.map_add_eq_mul]

/-- The form of the datum of a character is $`0`. -/
@[simp]
theorem form_ofAddChar (ψ : AddChar L Circle) : (ofAddChar ψ).form = 0 := (rfl)

/-- Twisting an Appell–Humbert datum by a unitary character does not change its form. -/
@[simp high]
theorem form_add_ofAddChar (D : AppellHumbertData L) (ψ : AddChar L Circle) :
    (D + ofAddChar ψ).form = D.form := by
  rw [form_add, form_ofAddChar]
  ext u v
  simp only [_root_.add_apply, _root_.zero_apply]
  exact add_zero _

/-- The semicharacter of the datum of a character {lean}`ψ` is {lean}`ψ`. -/
@[simp]
theorem semichar_ofAddChar (ψ : AddChar L Circle) : (ofAddChar ψ).semichar = ψ := (rfl)

/-- The factor of automorphy of the datum of a character {lean}`ψ` is {lean}`ψ (l)`. -/
@[simp]
theorem factor_ofAddChar (ψ : AddChar L Circle) (l : L) (z : V) :
    (ofAddChar ψ).factor l z = ψ l := by
  simp [factor_def]

/-- The theta functions of the datum of a character {lean}`ψ` are the entire maps with
$`f (z + l) = \psi (l) f (z)`. -/
theorem mem_thetaSpace_ofAddChar_iff (ψ : AddChar L Circle) {f : V → ℂ} :
    f ∈ (ofAddChar ψ).thetaSpace ↔
      Differentiable ℂ f ∧ ∀ (l : L) (z : V), f (z + l) = ψ l * f z := by
  simp [mem_thetaSpace_iff]

/-- The Riemann form of the datum of a character is $`0`. -/
@[simp]
theorem riemannForm_ofAddChar (ψ : AddChar L Circle) : (ofAddChar ψ).riemannForm = 0 := by
  ext u v
  simp [riemannForm_apply]

/-- The datum of the trivial character is the zero datum. -/
@[simp]
theorem ofAddChar_one : ofAddChar (1 : AddChar L Circle) = 0 :=
  AppellHumbertData.ext rfl rfl

/-- Multiplying unitary characters adds their Appell–Humbert data. -/
@[simp]
theorem ofAddChar_mul (ψ φ : AddChar L Circle) :
    ofAddChar (ψ * φ) = ofAddChar ψ + ofAddChar φ := by
  apply AppellHumbertData.ext
  · simpa only [form_ofAddChar] using (form_add_ofAddChar (ofAddChar ψ) φ).symm
  · ext l
    rfl

/-- Raising a unitary character to a natural power scales its Appell–Humbert datum. -/
@[simp]
theorem ofAddChar_pow (ψ : AddChar L Circle) (n : ℕ) :
    ofAddChar (ψ ^ n) = n • ofAddChar ψ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ofAddChar_mul, ih, succ_nsmul]

/-- The unitary character $`l \mapsto \exp(2\pi i E(a, l))` of {lean}`L`, for $`a \in V` and the
Riemann form $`E` of {lean}`D`. -/
noncomputable def riemannChar (a : V) : AddChar L Circle :=
  Real.fourierChar.compAddMonoidHom
    ((D.riemannForm a).toAddMonoidHom.comp L.subtype.toAddMonoidHom)

/-- The defining formula of {name}`TauCeti.AppellHumbertData.riemannChar`. -/
@[simp]
theorem riemannChar_apply (a : V) (l : L) :
    D.riemannChar a l = Circle.exp (2 * π * D.riemannForm a l) := (rfl)

/-- The Riemann character of the zero vector is trivial. -/
@[simp]
theorem riemannChar_zero : D.riemannChar 0 = 1 := by
  ext l
  simp

/-- Adding translation vectors multiplies their Riemann characters. -/
@[simp]
theorem riemannChar_add (a b : V) : D.riemannChar (a + b) = D.riemannChar a * D.riemannChar b := by
  ext l
  simp [mul_add, Circle.exp_add]

/-- Negating a translation vector inverts its Riemann character. -/
@[simp]
theorem riemannChar_neg (a : V) : D.riemannChar (-a) = (D.riemannChar a)⁻¹ := by
  ext l
  simp [mul_neg, Circle.exp_neg]

/-- The Riemann character of a lattice vector $`l : L` is trivial. -/
@[simp]
theorem riemannChar_coe (l : L) : D.riemannChar l = 1 :=
  AddChar.ext _ _ fun l' ↦ D.circleExp_two_pi_mul_riemannForm_eq_one l l'

/-- The Riemann character of an element $`a \in L` is trivial. -/
theorem riemannChar_eq_one_of_mem {a : V} (ha : a ∈ L) : D.riemannChar a = 1 :=
  D.riemannChar_coe ⟨a, ha⟩

/-- Scaling the translation vector by $`n : \mathbb{Z}` is the same as scaling the lattice vector:
$`\exp(2\pi i E(n \cdot a, l)) = \exp(2\pi i E(a, n \cdot l))`. -/
theorem riemannChar_zsmul_apply (n : ℤ) (a : V) (l : L) :
    D.riemannChar (n • a) l = D.riemannChar a (n • l) := by
  simp only [riemannChar_apply, AddSubgroupClass.coe_zsmul, map_zsmul, LinearMap.smul_apply]

/-- If $`n \cdot a \in L`, then every value of the Riemann character at {lean}`a` is an {lean}`n`-th
root of unity. -/
theorem riemannChar_apply_pow_eq_one_of_nsmul_mem {n : ℕ} {a : V} (ha : n • a ∈ L) (l : L) :
    D.riemannChar a l ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simpa [D.riemannChar_eq_one_of_mem ha] using (D.riemannChar_zsmul_apply n a l).symm

/-- The Riemann character of $`n \cdot D` at {lean}`a` is the Riemann character of {lean}`D` at
$`n \cdot a`. -/
@[simp]
theorem riemannChar_nsmul (n : ℕ) (a : V) : (n • D).riemannChar a = D.riemannChar (n • a) := by
  ext l
  simp [map_nsmul]

/-- The character $`\exp(2\pi i E(a, \cdot))` is trivial exactly when {lean}`a` lies in the dual of
{lean}`L` for the Riemann form $`E`. -/
theorem riemannChar_eq_one_iff {a : V} :
    D.riemannChar a = 1 ↔ a ∈ D.riemannForm.dualSubmodule L := by
  simp only [AddChar.ext_iff, riemannChar_apply, _root_.one_apply,
    LinearMap.BilinForm.mem_dualSubmodule,     Submodule.mem_one, Circle.exp_eq_one, Subtype.forall]
  refine forall₂_congr fun l _ ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · simp only [algebraMap_int_eq, eq_intCast]
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  · simp only [algebraMap_int_eq, eq_intCast] at hn
    rw [← hn]
    ring

/-- For $`a \in L^\perp` and $`l \in L`, the pairing phase $`\exp(2\pi i E(a, l))` equals $`1`. -/
theorem exp_riemannForm_eq_one_of_mem_dualSubmodule {a l : V}
    (ha : a ∈ D.riemannForm.dualSubmodule L) (hl : l ∈ L) :
    Circle.exp (2 * π * D.riemannForm a l) = 1 := by
  rw [riemannForm_eq_form_riemannForm] at ha ⊢
  exact D.form.circleExp_riemannForm_eq_one_of_mem_dualSubmodule ha hl

/-! ### Twisted translations -/

/-- The *twisted translation* by $`a \in V`, the complex linear map on functions $`V \to \mathbb{C}`
given by $`(T_a f) (z) = \exp (-(B (a, z) + B (a, a) / 2)) f (z + a)`. -/
noncomputable def twistedTranslate (a : V) : (V → ℂ) →ₗ[ℂ] V → ℂ where
  toFun f z := exp (-(D.form a z + D.form a a / 2)) * f (z + a)
  map_add' f g := by
    ext z
    simp [mul_add]
  map_smul' c f := by
    ext z
    simp [mul_left_comm]

/-- The defining formula of the twisted translation. -/
@[simp]
theorem twistedTranslate_apply (a : V) (f : V → ℂ) (z : V) :
    D.twistedTranslate a f z = exp (-(D.form a z + D.form a a / 2)) * f (z + a) := (rfl)

/-- The twisted translate $`T_a f` vanishes at {lean}`z` exactly when {lean}`f` vanishes at
$`z + a`. -/
theorem twistedTranslate_apply_eq_zero_iff (a : V) (f : V → ℂ) (z : V) :
    D.twistedTranslate a f z = 0 ↔ f (z + a) = 0 := by
  simp [exp_ne_zero]

/-- The twisted translate of any {lean}`f` by $`u + u` takes the value of {lean}`f` at {lean}`u` at
the point $`-u`. -/
theorem twistedTranslate_add_self_apply_neg (f : V → ℂ) (u : V) :
    D.twistedTranslate (u + u) f (-u) = f u := by
  have harg : -u + (u + u) = u := by abel
  have hexp : D.form (u + u) (-u) + D.form (u + u) (u + u) / 2 = 0 := by
    simp only [map_add, map_neg, _root_.add_apply]
    ring
  rw [twistedTranslate_apply, harg, hexp, neg_zero, exp_zero, one_mul]

/-- The twisted translations only depend on the form: data on two lattices with the same form have
the same twisted translations. -/
theorem twistedTranslate_eq_of_form_eq {L' : Submodule ℤ V} {D' : AppellHumbertData L'}
    (h : D.form = D'.form) (a : V) : D.twistedTranslate a = D'.twistedTranslate a := by
  ext f z
  simp [h]

/-- Twisting {lean}`D` by a unitary character does not change its twisted translations. -/
@[simp]
theorem twistedTranslate_add_ofAddChar (ψ : AddChar L Circle) (a : V) :
    (D + ofAddChar ψ).twistedTranslate a = D.twistedTranslate a :=
  (D + ofAddChar ψ).twistedTranslate_eq_of_form_eq (form_add_ofAddChar D ψ) a

/-- The twisted translation by $`0` is the identity. -/
@[simp]
theorem twistedTranslate_zero (f : V → ℂ) : D.twistedTranslate 0 f = f := by
  ext z
  simp [twistedTranslate_apply]

/-- *Composition of twisted translations*: $`T_u T_v = \exp(-\pi i E(u, v)) T_{u + v}`. -/
theorem twistedTranslate_twistedTranslate (u v : V) (f : V → ℂ) :
    D.twistedTranslate u (D.twistedTranslate v f) =
      exp (-(π * I * D.riemannForm u v)) • D.twistedTranslate (u + v) f := by
  ext z
  have h_exp : -(D.form u z + D.form u u / 2) + -(D.form v (z + u) + D.form v v / 2) =
      -(π * I * D.riemannForm u v) + -(D.form (u + v) z + D.form (u + v) (u + v) / 2) := by
    simp only [map_add, _root_.add_apply]
    linear_combination (-1 / 2 : ℂ) * D.form_sub_form u v
  simp only [twistedTranslate_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← exp_add, h_exp, exp_add, add_assoc]
  ring

/-- The twisted translation by $`-u` is a left inverse of the twisted translation by {lean}`u`. -/
@[simp]
theorem twistedTranslate_neg_twistedTranslate (u : V) (f : V → ℂ) :
    D.twistedTranslate (-u) (D.twistedTranslate u f) = f := by
  simp [twistedTranslate_twistedTranslate]

/-- The twisted translation by $`-u` is a right inverse of the twisted translation by {lean}`u`. -/
@[simp]
theorem twistedTranslate_twistedTranslate_neg (u : V) (f : V → ℂ) :
    D.twistedTranslate u (D.twistedTranslate (-u) f) = f := by
  simpa using D.twistedTranslate_neg_twistedTranslate (-u) f

/-- The twisted translate by $`-a` of $`z \mapsto f (-z)` is the twisted translate by {lean}`a` of
{lean}`f`, evaluated at $`-z`. -/
theorem twistedTranslate_neg_comp_neg (a : V) (f : V → ℂ) (z : V) :
    D.twistedTranslate (-a) (fun w ↦ f (-w)) z = D.twistedTranslate a f (-z) := by
  simp [add_comm]

/-- *The Heisenberg commutation relation*: two twisted translations commute up to the phase
$`\exp(2\pi i E(v, u))`. -/
theorem twistedTranslate_twistedTranslate_eq_smul_swap (u v : V) (f : V → ℂ) :
    D.twistedTranslate u (D.twistedTranslate v f) =
      (Circle.exp (2 * π * D.riemannForm v u) : ℂ) •
        D.twistedTranslate v (D.twistedTranslate u f) := by
  rw [D.twistedTranslate_twistedTranslate, D.twistedTranslate_twistedTranslate v u, add_comm v u,
    smul_smul, Circle.coe_exp, ← exp_add, D.riemannForm_swap v u]
  congr 2
  push_cast
  ring

/-- Twisted translation is compatible with products: the translate of {lean}`f * g` for the sum of
two data is the product of the translates. -/
theorem twistedTranslate_mul (u : V) (f g : V → ℂ) :
    (D + D').twistedTranslate u (f * g) = D.twistedTranslate u f * D'.twistedTranslate u g := by
  ext z
  simp only [twistedTranslate_apply, form_add, _root_.add_apply, Pi.mul_apply, add_div]
  have h_exp : -(D.form u z + D'.form u z + (D.form u u / 2 + D'.form u u / 2)) =
      -(D.form u z + D.form u u / 2) + -(D'.form u z + D'.form u u / 2) := by ring
  rw [h_exp, exp_add]
  ring

/-- Twisted translation is compatible with powers: the translate of $`f^n` for $`n \cdot D` is the
{lean}`n`-th power of the translate. -/
theorem twistedTranslate_pow (u : V) (f : V → ℂ) (n : ℕ) :
    (n • D).twistedTranslate u (f ^ n) = D.twistedTranslate u f ^ n := by
  ext z
  simp only [twistedTranslate_apply, form_nsmul, _root_.smul_apply, nsmul_eq_mul, Pi.pow_apply,
    mul_pow, ← exp_natCast_mul]
  congr 2
  ring

variable {D} {f : V → ℂ}

/-- On a theta function, the twisted translation by $`l \in L` is multiplication by $`\chi (l)`. -/
theorem twistedTranslate_eq_smul_of_mem_thetaSpace (hf : f ∈ D.thetaSpace) (l : L) :
    D.twistedTranslate l f = (D.semichar l : ℂ) • f := by
  ext z
  rw [twistedTranslate_apply, apply_add_of_mem_thetaSpace hf, factor_def, Pi.smul_apply,
    smul_eq_mul, exp_neg]
  field_simp

/-- *A translate of a theta function is an eigenvector of the translations by periods*: for a
theta function {lean}`f` of {lean}`D`, $`l \in L` and $`a \in V`,
$`T_l(T_a f) = \exp(2\pi i E(a, l)) \chi(l) \cdot T_a f`. -/
theorem twistedTranslate_twistedTranslate_eq_smul_of_mem_thetaSpace (hf : f ∈ D.thetaSpace)
    (l : L) (a : V) :
    D.twistedTranslate l (D.twistedTranslate a f) =
      ((D.riemannChar a l : ℂ) * D.semichar l) • D.twistedTranslate a f := by
  rw [D.twistedTranslate_twistedTranslate_eq_smul_swap,
    twistedTranslate_eq_smul_of_mem_thetaSpace hf]
  simp [smul_smul, riemannChar_apply]

/-- *Symmetric theta functions.* If the semicharacter of {lean}`D` has square $`1`, then
$`z \mapsto f (-z)` is a theta function of {lean}`D` for every theta function {lean}`f` of
{lean}`D`. -/
theorem comp_neg_mem_thetaSpace (hχ : ∀ l : L, D.semichar l ^ 2 = 1) (hf : f ∈ D.thetaSpace) :
    (fun z ↦ f (-z)) ∈ D.thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr
    ⟨(differentiable_of_mem_thetaSpace hf).comp differentiable_id.neg, fun l z ↦ ?_⟩
  have hχ' : D.semichar (-l) = D.semichar l := by
    rw [semichar_apply_neg]
    exact inv_eq_of_mul_eq_one_right (by rw [← sq, hχ])
  have h := apply_add_of_mem_thetaSpace hf (-l) (-z)
  rw [factor_def, hχ'] at h
  rw [neg_add, factor_def]
  simpa using h

/-- On a theta function, changing {lean}`u` by $`l \in L` changes the twisted translation by
{lean}`u` by the scalar $`\exp(\pi i E(u, l)) \chi(l)`. -/
theorem twistedTranslate_add_eq_smul_of_mem_thetaSpace (hf : f ∈ D.thetaSpace) (u : V) (l : L) :
    D.twistedTranslate (u + l) f =
      (exp (π * I * D.riemannForm u l) * D.semichar l) • D.twistedTranslate u f := by
  have h := D.twistedTranslate_twistedTranslate u l f
  rw [twistedTranslate_eq_smul_of_mem_thetaSpace hf, map_smul] at h
  rw [mul_smul, h, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

/-- At a torsion point {lean}`u` ($`n \cdot u \in L` with $`n \ne 0`), if $`\chi^2 = 1`, then
changing {lean}`u` by $`l \in L` does not change the norm of the image of $`(T_u f) (z)` under a
ring homomorphism {lean}`ι : ℂ →+* K` into a normed field, for a theta function {lean}`f`: the
scalar $`\exp(\pi i E(u, l)) \chi(l)` of
{name}`TauCeti.AppellHumbertData.twistedTranslate_add_eq_smul_of_mem_thetaSpace` is a root of unity.
-/
theorem norm_map_twistedTranslate_add_of_mem_thetaSpace {K : Type*} [NormedField K]
    (hf : f ∈ D.thetaSpace) (hχ : ∀ l : L, D.semichar l ^ 2 = 1) (ι : ℂ →+* K) {u : V} {n : ℕ}
    (hn : n ≠ 0) (hnu : n • u ∈ L) (l : L) (z : V) :
    ‖ι (D.twistedTranslate (u + l) f z)‖ = ‖ι (D.twistedTranslate u f z)‖ := by
  rw [twistedTranslate_add_eq_smul_of_mem_thetaSpace hf u l, Pi.smul_apply, smul_eq_mul, map_mul,
    norm_mul]
  obtain ⟨m, hm⟩ := D.exists_riemannForm_eq_intCast ⟨n • u, hnu⟩ l
  have hE : (n : ℂ) * (D.riemannForm u l : ℂ) = m := by
    rw [Submodule.coe_mk, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at hm
    exact_mod_cast hm
  have hexp : ((2 * n : ℕ) : ℂ) * (π * I * D.riemannForm u l) = m * (2 * π * I) := by
    push_cast
    linear_combination 2 * π * I * hE
  have hpow : (exp (π * I * D.riemannForm u l) * D.semichar l) ^ (2 * n) = 1 := by
    rw [mul_pow, ← exp_natCast_mul, hexp, exp_int_mul_two_pi_mul_I, pow_mul, ← Circle.coe_pow,
      hχ l]
    simp
  have h1 : ‖ι (exp (π * I * D.riemannForm u l) * D.semichar l)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero hn)).mp
      (by rw [← norm_pow, ← map_pow, hpow, map_one, norm_one])
  rw [h1, one_mul]

/-- *Translation twists the semicharacter*: the twisted translate by $`a \in V` of a theta function
of {lean}`D` is a theta function of the datum {lean}`D + ofAddChar (D.riemannChar a)`, whose
semicharacter is $`\chi \cdot \exp(2\pi i E(a, \cdot))`. -/
theorem twistedTranslate_mem_thetaSpace (hf : f ∈ D.thetaSpace) (a : V) :
    D.twistedTranslate a f ∈ (D + ofAddChar (D.riemannChar a)).thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨?_, fun l z ↦ ?_⟩
  · have hdiff := differentiable_of_mem_thetaSpace hf
    have : Differentiable ℂ fun z ↦ exp (-(D.form a z + D.form a a / 2)) := by fun_prop
    exact this.mul (hdiff.comp (differentiable_id.add_const a))
  -- The exponents differ by `B (l, a) - B (a, l) = 2πi E (a, l)`.
  have h_exp : -(D.form a (z + l) + D.form a a / 2) + (D.form l (z + a) + D.form l l / 2) =
      (2 * π * D.riemannForm a l : ℝ) * I + (D.form l z + D.form l l / 2) +
        -(D.form a z + D.form a a / 2) := by
    simp only [map_add]
    push_cast
    linear_combination D.form_sub_form a l
  rw [factor_add, factor_ofAddChar, riemannChar_apply, twistedTranslate_apply,
    twistedTranslate_apply, add_right_comm z (l : V) a,
    apply_add_of_mem_thetaSpace hf l (z + a), factor_def, factor_def, Circle.coe_exp]
  calc _ = D.semichar l * exp (-(D.form a (z + l) + D.form a a / 2) +
        (D.form l (z + a) + D.form l l / 2)) * f (z + a) := by
        rw [exp_add (-(D.form a (z + l) + D.form a a / 2))]
        ring
    _ = _ := by
        rw [h_exp, exp_add, exp_add]
        ring

/-- For {lean}`a` in the dual of {lean}`L` for the Riemann form, the twisted translation by
{lean}`a` preserves the theta functions of {lean}`D`. -/
theorem twistedTranslate_mem_thetaSpace_of_mem_dualSubmodule {a : V}
    (ha : a ∈ D.riemannForm.dualSubmodule L) (hf : f ∈ D.thetaSpace) :
    D.twistedTranslate a f ∈ D.thetaSpace := by
  simpa [(D.riemannChar_eq_one_iff).mpr ha] using twistedTranslate_mem_thetaSpace hf a

/-- If {lean}`f ∈ D.thetaSpace`, $`N \cdot u \in L`, and $`l \in L` with
{lean}`D.semichar l ^ 2 = 1`, then shifting the twisted translation parameter by
$`(2 \cdot N) \cdot l` leaves {lean}`D.twistedTranslate u f` unchanged. -/
theorem twistedTranslate_add_two_mul_nsmul_of_mem_thetaSpace (hf : f ∈ D.thetaSpace)
    {N : ℕ} {u : V} (hNu : N • u ∈ L) {l : L} (hχ : D.semichar l ^ 2 = 1) :
    D.twistedTranslate (u + (2 * N) • (l : V)) f = D.twistedTranslate u f := by
  set m : L := (2 * N) • l
  have hm : (m : V) = (2 * N) • (l : V) := by simp [m]
  have hsem : D.semichar m = 1 := by
    rw [D.semichar_apply_nsmul, pow_mul, hχ, one_pow]
  have hphase : exp ((π : ℂ) * I * (D.riemannForm u m : ℂ)) = 1 := by
    have hE : D.riemannForm u m = 2 * D.riemannForm (N • u) l := by
      simp [hm, ← Nat.cast_smul_eq_nsmul ℝ, map_smul]
      ring
    obtain ⟨k, hk⟩ := D.exists_riemannForm_eq_intCast ⟨N • u, hNu⟩ l
    rw [hE, hk, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  rw [← hm, twistedTranslate_add_eq_smul_of_mem_thetaSpace hf u m]
  simp [hphase, hsem]

/-- If the semicharacter of {lean}`D` has square $`1`, {lean}`f ∈ D.thetaSpace`, and
$`n \cdot u \in L` ($`n : \mathbb{Z}`), then the integer dilation
{lean}`fun z : V ↦ D.twistedTranslate u f (n • z)` is a theta function of {lean}`n.natAbs ^ 2 • D`.
-/
theorem twistedTranslate_comp_zsmul_mem_thetaSpace (hf : f ∈ D.thetaSpace)
    (hχ : ∀ l : L, D.semichar l ^ 2 = 1) {n : ℤ} {u : V} (hnu : n • u ∈ L) :
    (fun z : V ↦ D.twistedTranslate u f (n • z)) ∈ (n.natAbs ^ 2 • D).thetaSpace := by
  set Dtu := D + ofAddChar (D.riemannChar u)
  have hmem : D.twistedTranslate u f ∈ Dtu.thetaSpace := twistedTranslate_mem_thetaSpace hf u
  have hdiff : Differentiable ℂ (fun z : V ↦ D.twistedTranslate u f (n • z)) := by
    have h1 := differentiable_of_mem_thetaSpace hmem
    have h2 : (fun z : V ↦ D.twistedTranslate u f (n • z)) =
        (D.twistedTranslate u f) ∘ fun z : V ↦ (n : ℂ) • z :=
      funext fun z ↦ by simp [Int.cast_smul_eq_zsmul]
    rw [h2]
    exact h1.comp (differentiable_id.const_smul (n : ℂ))
  refine (mem_thetaSpace_iff _).mpr ⟨hdiff, fun l z ↦ ?_⟩
  have hlaw := apply_add_of_mem_thetaSpace hmem (n • l) (n • z)
  rw [smul_add, ← AddSubgroupClass.coe_zsmul, hlaw]
  congr 1
  have hform (v w : V) : (n.natAbs ^ 2 • D).form v w = Dtu.form (n • v) (n • w) := by
    have hD : D.form (n • v) (n • w) = (n : ℂ) ^ 2 * D.form v w := by
      have hv : n • v = (n : ℝ) • v := (Int.cast_smul_eq_zsmul ℝ n v).symm
      have hw : n • w = (n : ℂ) • w := (Int.cast_smul_eq_zsmul ℂ n w).symm
      simp [hv, hw, map_smul]
      ring
    have hsq : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
      rw [← Int.cast_pow, ← Int.natAbs_sq]
      norm_cast
    simp only [form_nsmul, Dtu, form_add_ofAddChar, FunLike.coe_smul, Pi.smul_apply, hD]
    simp only [nsmul_eq_mul, hsq]
  have hrcu : D.riemannChar u (n • l) = 1 := by
    rw [← D.riemannChar_zsmul_apply, D.riemannChar_eq_one_of_mem hnu, _root_.one_apply]
  have hsem : D.semichar (n • l) = D.semichar l ^ (n.natAbs ^ 2) :=
    D.semichar_apply_zsmul_eq_pow_natAbs_sq (hχ l) n
  simp only [factor_def, semichar_nsmul, Pi.pow_apply, hform, Dtu, semichar_add, semichar_ofAddChar,
    Pi.mul_apply, hrcu, hsem, mul_one, Circle.coe_pow, AddSubgroupClass.coe_zsmul]

variable (D) in
/-- The *twisted translation* $`U_a` by {lean}`a` in the dual $`L^\perp` of {lean}`L` for the
Riemann form, as an endomorphism of the space of theta functions. -/
noncomputable def twistedTranslateEnd (a : D.riemannForm.dualSubmodule L) :
    Module.End ℂ D.thetaSpace :=
  (D.twistedTranslate a).restrict fun _ hf ↦
    twistedTranslate_mem_thetaSpace_of_mem_dualSubmodule a.property hf

/-- On a theta function, {name}`TauCeti.AppellHumbertData.twistedTranslateEnd` is the twisted
translation. -/
@[simp]
theorem coe_twistedTranslateEnd_apply (a : D.riemannForm.dualSubmodule L) (f : D.thetaSpace) :
    (D.twistedTranslateEnd a f : V → ℂ) = D.twistedTranslate a f := (rfl)

variable (D) in
/-- The twisted translation by $`0` of theta functions is the identity. -/
@[simp]
theorem twistedTranslateEnd_zero : D.twistedTranslateEnd 0 = 1 :=
  LinearMap.ext fun f ↦ Subtype.ext (by
    rw [coe_twistedTranslateEnd_apply, ZeroMemClass.coe_zero, twistedTranslate_zero,
      one_apply_eq_self])

/-- *Composition of twisted translations of theta functions*:
$`U_a U_b = \exp(-\pi i E(a, b)) U_{a + b}`. -/
theorem twistedTranslateEnd_mul (a b : D.riemannForm.dualSubmodule L) :
    D.twistedTranslateEnd a * D.twistedTranslateEnd b =
      exp (-(π * I * D.riemannForm a b)) • D.twistedTranslateEnd (a + b) :=
  LinearMap.ext fun f ↦ Subtype.ext (by
    rw [mul_apply_eq_comp, coe_twistedTranslateEnd_apply, coe_twistedTranslateEnd_apply,
      LinearMap.smul_apply, Submodule.coe_smul, coe_twistedTranslateEnd_apply,
      Submodule.coe_add, D.twistedTranslate_twistedTranslate])

/-- $`U_{-a}` is a left inverse of $`U_a` on the theta functions. -/
@[simp]
theorem twistedTranslateEnd_neg_mul (a : D.riemannForm.dualSubmodule L) :
    D.twistedTranslateEnd (-a) * D.twistedTranslateEnd a = 1 :=
  LinearMap.ext fun f ↦ Subtype.ext (by simp)

/-- $`U_{-a}` is a right inverse of $`U_a` on the theta functions. -/
@[simp]
theorem twistedTranslateEnd_mul_neg (a : D.riemannForm.dualSubmodule L) :
    D.twistedTranslateEnd a * D.twistedTranslateEnd (-a) = 1 :=
  LinearMap.ext fun f ↦ Subtype.ext (by simp)

/-! ### Normalised translations -/

variable (D) in
/-- The *normalised translation* $`N_x = \chi_b (x)^{-1} T_x` by $`x \in V`: the twisted translation
divided by the canonical multiplier $`\chi_b(x) = \exp(\pi i E(x, b(x)))` of a complex linear map
{lean}`b`. -/
noncomputable def normalizedTranslate (b : V →L[ℂ] V) (x : V) : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (Circle.exp (π * D.riemannForm x (b x)) : ℂ)⁻¹ • D.twistedTranslate x

/-- The defining formula of the normalised translation. -/
@[simp]
theorem normalizedTranslate_apply (b : V →L[ℂ] V) (x : V) (f : V → ℂ) :
    D.normalizedTranslate b x f = (Circle.exp (π * D.riemannForm x (b x)) : ℂ)⁻¹ •
      D.twistedTranslate x f := (rfl)

/-- *Commutation law of the normalised translations*:
$`N_u(N_v f) = \exp(2\pi i E(v, u)) \cdot N_v(N_u f)`. -/
theorem normalizedTranslate_normalizedTranslate_eq_smul_swap (b : V →L[ℂ] V) (u v : V)
    (f : V → ℂ) :
    D.normalizedTranslate b u (D.normalizedTranslate b v f) =
      (Circle.exp (2 * π * D.riemannForm v u) : ℂ) •
        D.normalizedTranslate b v (D.normalizedTranslate b u f) := by
  simp only [normalizedTranslate_apply, map_smul, smul_smul,
    D.twistedTranslate_twistedTranslate_eq_smul_swap u v f]
  -- Both sides scale the same function; the scalars agree by commutativity.
  congr 1
  ring

/-- Two normalised translations commute whenever $`\exp(2\pi i E(v, u)) = 1`. -/
theorem normalizedTranslate_comm_of_exp_riemannForm_eq_one (b : V →L[ℂ] V) {u v : V}
    (hE : Circle.exp (2 * π * D.riemannForm v u) = 1) (f : V → ℂ) :
    D.normalizedTranslate b u (D.normalizedTranslate b v f) =
      D.normalizedTranslate b v (D.normalizedTranslate b u f) := by
  rw [D.normalizedTranslate_normalizedTranslate_eq_smul_swap, hE, Circle.coe_one, one_smul]

/-- A linear map {lean}`T` that commutes with {lean}`D.normalizedTranslate b x` on {lean}`f` also
commutes with {lean}`D.twistedTranslate x` on {lean}`f`. -/
theorem twistedTranslate_comm_of_normalizedTranslate_comm (b : V →L[ℂ] V) (x : V)
    {T : (V → ℂ) →ₗ[ℂ] V → ℂ} {f : V → ℂ}
    (hcomm : T (D.normalizedTranslate b x f) = D.normalizedTranslate b x (T f)) :
    D.twistedTranslate x (T f) = T (D.twistedTranslate x f) := by
  simp only [normalizedTranslate_apply, map_smul] at hcomm
  exact (smul_right_injective (V → ℂ) (inv_ne_zero (Circle.coe_ne_zero _)) hcomm).symm

/-- The normalised translation by $`0` is the identity, for every {lean}`b`; {tactic}`simp` reduces
it. -/
theorem normalizedTranslate_zero (b : V →L[ℂ] V) (f : V → ℂ) :
    D.normalizedTranslate b 0 f = f := by
  simp

/-- The normalised translate by $`-a` of $`z \mapsto f (-z)` is the normalised translate by
{lean}`a` of {lean}`f`, evaluated at $`-z`: the canonical multiplier
$`\chi_b(a) = \exp(\pi i E(a, b(a)))` is even in {lean}`a`. -/
theorem normalizedTranslate_neg_comp_neg (b : V →L[ℂ] V) (a : V) (f : V → ℂ) (z : V) :
    D.normalizedTranslate b (-a) (fun w ↦ f (-w)) z = D.normalizedTranslate b a f (-z) := by
  simp [twistedTranslate_neg_comp_neg, -twistedTranslate_apply]

/-- *The Heisenberg law of the normalised translations*: if
$`E(b(u), w) + E(u, b(w)) = E(u, w)`, then $`N_x N_y = \exp(2\pi i E(y, b(x))) N_{x + y}`. -/
theorem normalizedTranslate_normalizedTranslate {b : V →L[ℂ] V}
    (hadj : ∀ u w, D.riemannForm (b u) w + D.riemannForm u (b w) = D.riemannForm u w)
    (x y : V) (f : V → ℂ) :
    D.normalizedTranslate b x (D.normalizedTranslate b y f) =
      (Circle.exp (2 * π * D.riemannForm y (b x)) : ℂ) • D.normalizedTranslate b (x + y) f := by
  -- The multipliers at `x`, `y` and `x + y` contribute `exp (πi (E (x, b y) + E (y, b x)))`.
  have h_exp : D.riemannForm (x + y) (b (x + y)) = D.riemannForm x (b x) +
      D.riemannForm y (b y) + 2 * D.riemannForm x (b y) - D.riemannForm x y := by
    have h1 := hadj x y
    simp only [map_add, LinearMap.add_apply]
    rw [D.riemannForm_swap (b x) y]
    linarith
  have h_phase : D.riemannForm y (b x) = D.riemannForm x (b y) - D.riemannForm x y := by
    have h1 := hadj x y
    rw [D.riemannForm_swap (b x) y]
    linarith
  simp only [normalizedTranslate_apply, map_smul, smul_smul,
    D.twistedTranslate_twistedTranslate x y f]
  congr 1
  rw [h_exp, h_phase]
  simp only [Circle.coe_exp, ← exp_neg, ← exp_add]
  congr 1
  push_cast
  ring

/-- If $`E(b(u), w) + E(u, b(w)) = E(u, w)` and $`E(b(l), m)` is an integer for $`l, m \in L` (for
instance if {lean}`b` maps {lean}`L` into itself), the normalised translations by points of
{lean}`L` compose without a phase: $`N_x N_y = N_{x + y}` for $`x, y \in L`. -/
theorem normalizedTranslate_normalizedTranslate_of_mem {b : V →L[ℂ] V}
    (hadj : ∀ u w, D.riemannForm (b u) w + D.riemannForm u (b w) = D.riemannForm u w)
    (hint : ∀ l m : L, ∃ n : ℤ, D.riemannForm (b l) m = n) {x y : V} (hx : x ∈ L) (hy : y ∈ L)
    (f : V → ℂ) :
    D.normalizedTranslate b x (D.normalizedTranslate b y f) =
      D.normalizedTranslate b (x + y) f := by
  obtain ⟨n, hn⟩ := hint ⟨x, hx⟩ ⟨y, hy⟩
  -- The phase is `exp (2πi E (y, b x)) = exp (-2πi E (b x, y))`, with `E (b x, y) = n`.
  have h1 : Circle.exp (2 * π * D.riemannForm y (b x)) = 1 := by
    rw [D.riemannForm_swap, hn, ← Int.cast_neg]
    exact Circle.exp_two_pi_mul_int (-n)
  rw [D.normalizedTranslate_normalizedTranslate hadj, h1, Circle.coe_one, one_smul]

/-- If $`E(b(u), w) + E(u, b(w)) = E(u, w)`, {lean}`b a` lies in the dual of {lean}`L`,
$`y - a \in L` and {lean}`f` is fixed by $`N_{y - a}`, then $`N_y f = N_a f`: by the Heisenberg law
$`N_a N_{y - a} = \exp(2\pi i E(y - a, b(a))) N_y`, and the phase is $`1`. -/
theorem normalizedTranslate_eq_of_sub_mem {b : V →L[ℂ] V}
    (hadj : ∀ u w, D.riemannForm (b u) w + D.riemannForm u (b w) = D.riemannForm u w)
    {a y : V} (ha : b a ∈ D.riemannForm.dualSubmodule L) (hy : y - a ∈ L) {f : V → ℂ}
    (hf : D.normalizedTranslate b (y - a) f = f) :
    D.normalizedTranslate b y f = D.normalizedTranslate b a f := by
  -- the phase is `exp (2πi E (y - a, b a)) = exp (2πi E (b a, y - a))⁻¹ = 1`
  have hphase : Circle.exp (2 * π * D.riemannForm (y - a) (b a)) = 1 := by
    rw [D.riemannForm_swap, mul_neg, Circle.exp_neg,
      D.exp_riemannForm_eq_one_of_mem_dualSubmodule ha hy, inv_one]
  have hcomp := D.normalizedTranslate_normalizedTranslate hadj a (y - a) f
  rw [hf, hphase, add_sub_cancel, Circle.coe_one, one_smul] at hcomp
  exact hcomp.symm

/-- The normalised translations are injective: $`N_x` is a nonzero multiple of $`T_x`, and
$`T_{-x}` is a left inverse of $`T_x`. -/
theorem normalizedTranslate_injective (b : V →L[ℂ] V) (x : V) :
    Function.Injective (D.normalizedTranslate b x) := by
  intro f g hfg
  simp only [normalizedTranslate_apply] at hfg
  have h := congrArg (D.twistedTranslate (-x))
    (smul_right_injective _ (inv_ne_zero (Circle.coe_ne_zero _)) hfg)
  simpa only [twistedTranslate_neg_twistedTranslate] using h

/-- Twisted translates of entire functions are entire. -/
theorem differentiable_twistedTranslate (a : V) {f : V → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (D.twistedTranslate a f) := by
  have h : D.twistedTranslate a f = fun z ↦ exp (-(D.form a z + D.form a a / 2)) * f (z + a) :=
    funext (D.twistedTranslate_apply a f)
  rw [h]
  fun_prop

/-- Normalised translates of entire functions are entire. -/
theorem differentiable_normalizedTranslate (b : V →L[ℂ] V) (x : V) {f : V → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (D.normalizedTranslate b x f) := by
  rw [normalizedTranslate_apply]
  exact (differentiable_twistedTranslate x hf).const_smul _

/-- *Eigenfunctions of the normalised translations are theta functions.* If the semicharacter of
{lean}`D` is the canonical multiplier $`\chi_b(l) = \exp(\pi i E(l, b(l)))` on {lean}`L`, an entire
function {lean}`f` with $`N_l f = \psi (l) f` for every $`l \in L` and a unitary character {lean}`ψ`
of {lean}`L` is a theta function of the datum {lean}`D + ofAddChar ψ` twisted by {lean}`ψ`. -/
theorem mem_thetaSpace_add_ofAddChar_of_normalizedTranslate {b : V →L[ℂ] V}
    (hsc : ∀ l : L, D.semichar l = Circle.exp (π * D.riemannForm l (b l)))
    {ψ : AddChar L Circle} {f : V → ℂ} (hf : Differentiable ℂ f)
    (hψ : ∀ l : L, D.normalizedTranslate b l f = (ψ l : ℂ) • f) :
    f ∈ (D + ofAddChar ψ).thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨hf, fun l z ↦ ?_⟩
  have hz := congrFun (hψ l) z
  rw [normalizedTranslate_apply, Pi.smul_apply, Pi.smul_apply, twistedTranslate_apply,
    smul_eq_mul, smul_eq_mul, exp_neg, ← hsc] at hz
  rw [factor_add, factor_ofAddChar, factor_def]
  have he := exp_ne_zero (D.form l z + D.form l l / 2)
  have hc := Circle.coe_ne_zero (D.semichar l)
  generalize exp (D.form l z + D.form l l / 2) = e at he hz ⊢
  field_simp at hz
  linear_combination hz

section CanonicalSemichar

variable (B : V →L[ℝ] V →L[ℂ] ℂ) (hB : ∀ u v, (B u v).re = (B v u).re) (b : V →L[ℂ] V)
  (hadj : ∀ u w, (B w (b u) - B (b u) w).im / (2 * π) + (B (b w) u - B u (b w)).im / (2 * π) =
    (B w u - B u w).im / (2 * π))
  (hint : ∀ l m : L, ∃ k : ℤ, (B m (b l) - B (b l) m).im / (2 * π) = k)

/-- The theta functions of $`(B, \chi_b)` are the entire functions fixed by the normalised
translations $`N_l`, $`l \in L`. -/
theorem mem_thetaSpace_ofCanonicalSemichar_iff {f : V → ℂ} :
    f ∈ (ofCanonicalSemichar B hB b hadj hint).thetaSpace ↔ Differentiable ℂ f ∧
      ∀ l : L, (ofCanonicalSemichar B hB b hadj hint).normalizedTranslate b l f = f := by
  set D' := ofCanonicalSemichar B hB b hadj hint
  have hsc (l : L) : (D'.semichar l : ℂ) = Circle.exp (π * D'.riemannForm l (b l)) := by
    rw [semichar_ofCanonicalSemichar_eq_circleExp]
  rw [mem_thetaSpace_iff]
  refine and_congr_right fun hd ↦ ⟨fun h l ↦ funext fun z ↦ ?_, fun h l z ↦ ?_⟩
  · rw [normalizedTranslate_apply, Pi.smul_apply, twistedTranslate_apply, h l z, factor_def,
      smul_eq_mul, exp_neg, ← hsc]
    have he := exp_ne_zero (D'.form l z + D'.form l l / 2)
    have hc := Circle.coe_ne_zero (D'.semichar l)
    generalize exp (D'.form l z + D'.form l l / 2) = e at he ⊢
    field_simp
  · have h' := D'.mem_thetaSpace_add_ofAddChar_of_normalizedTranslate (ψ := 1)
      (semichar_ofCanonicalSemichar_eq_circleExp B hB b hadj hint) hd fun l ↦ by
        rw [h l, one_apply, Circle.coe_one, one_smul]
    rw [ofAddChar_one, add_zero] at h'
    exact ((mem_thetaSpace_iff _).mp h').2 l z

end CanonicalSemichar

/-- If {lean}`D` and {lean}`D'` are Appell–Humbert data and $`u_0, t \in V` satisfy
{lean}`D.riemannForm u₀ = D'.riemannForm t`, then the product of twisted translates
{lean}`D'.twistedTranslate (u₀ - t) f * (D - D').twistedTranslate u₀ g` lies in
{lean}`D.thetaSpace`. -/
theorem twistedTranslate_mul_twistedTranslate_sub_mem_thetaSpace
    {D D' : AppellHumbertData L} {f g : V → ℂ} (hf : f ∈ D'.thetaSpace)
    (hg : g ∈ (D - D').thetaSpace) {u₀ t : V}
    (hu₀ : ∀ y : V, D.riemannForm u₀ y = D'.riemannForm t y) :
    D'.twistedTranslate (u₀ - t) f * (D - D').twistedTranslate u₀ g ∈ D.thetaSpace := by
  have h_char : D'.riemannChar (u₀ - t) * (D - D').riemannChar u₀ = 1 := by
    ext l
    simp only [mul_apply, riemannChar_apply, one_apply, ← Circle.exp_add, ← mul_add, map_sub,
      LinearMap.sub_apply]
    have h0 : D'.riemannForm u₀ l - D'.riemannForm t l +
        (D.riemannForm u₀ l - D'.riemannForm u₀ l) = 0 := by
      linarith [hu₀ l]
    rw [h0, mul_zero, Circle.exp_zero]
  have h1 := mul_mem_thetaSpace_add (twistedTranslate_mem_thetaSpace hf (u₀ - t))
    (twistedTranslate_mem_thetaSpace hg u₀)
  have h_eq : D' + ofAddChar (D'.riemannChar (u₀ - t)) +
      ((D - D') + ofAddChar ((D - D').riemannChar u₀)) = D := by
    rw [add_add_add_comm, add_sub_cancel, ← ofAddChar_mul, h_char, ofAddChar_one, add_zero]
  rwa [h_eq] at h1

end TauCeti.AppellHumbertData

namespace TauCeti.AppellHumbertData

/-- Scaling by $`a \ne 0` and twisted translation by {lean}`u` preserve simplicity of zeros: if
{lean}`D.twistedTranslate u g (a * z) = 0` and {lean}`deriv g (a * z + u) ≠ 0`, then
{lean}`fun w : ℂ ↦ D.twistedTranslate u g (a * w)` has a nonzero derivative at {lean}`z`. -/
theorem deriv_twistedTranslate_comp_mul_ne_zero {L : Submodule ℤ ℂ} (D : AppellHumbertData L)
    (u : ℂ) {g : ℂ → ℂ} {a z : ℂ} (ha : a ≠ 0) (hz : D.twistedTranslate u g (a * z) = 0)
    (hg' : deriv g (a * z + u) ≠ 0) :
    deriv (fun w : ℂ ↦ D.twistedTranslate u g (a * w)) z ≠ 0 := by
  let e : ℂ → ℂ := fun w : ℂ ↦ exp (-(D.form u w + D.form u u / 2))
  have hT : D.twistedTranslate u g = fun w : ℂ ↦ e w * g (w + u) :=
    funext fun w ↦ by simp [e, twistedTranslate_apply]
  have hg0 : g (a * z + u) = 0 := by
    simpa [hT, e, exp_ne_zero] using hz
  have he_diff : DifferentiableAt ℂ e (a * z) := by
    dsimp only [e]
    fun_prop
  have hg_diff : DifferentiableAt ℂ (fun w : ℂ ↦ g (w + u)) (a * z) :=
    (differentiableAt_of_deriv_ne_zero hg').comp (a * z) (differentiableAt_id.add_const u)
  rw [deriv_comp_mul_left, hT, deriv_fun_mul he_diff hg_diff, hg0, mul_zero, zero_add,
    deriv_comp_add_const]
  exact smul_ne_zero ha (mul_ne_zero (exp_ne_zero _) hg')

end TauCeti.AppellHumbertData
