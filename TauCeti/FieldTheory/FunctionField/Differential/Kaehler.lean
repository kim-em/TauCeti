/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.RingTheory.Kaehler.BaseChange
public import TauCeti.RingTheory.Kaehler.FormallyEtale
public import TauCeti.RingTheory.Kaehler.Separable
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.FieldTheory.RatFunc.Kaehler
import scripts.DocRoles

set_option doc.verso true

/-!
# One-dimensionality of the Kähler differentials of a function field

Let $`k` be a field and $`F` a field extension of $`k` containing an element $`x` that is
transcendental over $`k` and _separating_, meaning that $`F` is separable algebraic over the
subfield $`k(x)` it generates. This file proves that the module of Kähler differentials
$`\Omega[F/k]` is then one-dimensional over $`F`, with basis the differential $`d x`; every
differential is $`(dy/dx) \cdot dx` for a unique scalar.

An algebraic function field of one variable with a separating element is the motivating case:
there $`F` is moreover finite over $`k(x)`, which the basis construction does not need. Separability
is not cosmetic — it is what the base-change argument runs on — so the general basis results carry
it as a hypothesis. For a one-variable function field over a perfect field, the final theorem also
proves the converse: $`x` is separating exactly when $`d x` is nonzero.

Over an arbitrary field the one-dimensionality characterizes separable generation: an algebraic
function field has $`\dim_F \Omega[F/k] = 1` exactly when it has a separating element, and otherwise
$`\dim_F \Omega[F/k] \ge 2`. Here $`\Omega[F/k]` differs from Stichtenoth's differential module,
which sets $`d t = 0` for every non-separating $`t` and is one-dimensional by construction; the two
agree only under separable generation. A function field containing an element outside $`k` with a
$`p`-power in $`k` has no separating element, so its Kähler differentials have dimension at least
two.

The proof is the base-change route: $`k(x)/k` is a localization of the polynomial ring, whose
differentials are free of rank one on $`d X`, and $`F/k(x)` is separable, hence formally étale
({name}`Algebra.FormallyEtale.of_isSeparable`), so $`\Omega[F/k]` is the base change of
$`\Omega[k(x)/k]` along $`k(x) \to F` by
{name}`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`.

## Main results

* {forward}`TauCeti.finrank_kaehlerDifferential_eq_one_of_separating`: $`\dim_F \Omega[F/k] = 1`.
* {forward}`TauCeti.kaehlerBasisOfSeparating`: $`d x` is a basis of $`\Omega[F/k]`.
* {forward}`TauCeti.kaehlerBasisOfSeparating_coord_change`: changing from $`d x` to $`d y`
  multiplies the coordinate of a differential by $`dx/dy`.
* {forward}`TauCeti.derivativeOfSeparating`: differentiation $`y \mapsto dy/dx` with respect to
  $`x`, as a $`k`-derivation of $`F`, with {forward}`TauCeti.derivativeOfSeparating_smul_D` the
  identity $`d y = (dy/dx) \cdot dx` and {forward}`TauCeti.eq_derivativeOfSeparating` its
  uniqueness.
* {forward}`TauCeti.derivativeOfSeparating_eq_zero_iff`: differentiation kills exactly the constants
  of an exact characteristic-zero function field.
* {forward}`Derivation.apply_eq_derivativeOfSeparating_smul`: the chain rule
  $`D y = (dy/dx) \cdot D x` for every derivation $`D` of $`F` over $`k`.
* {forward}`TauCeti.derivativeOfSeparating_algebraMap`: $`dy/dx` is stable under extension of
  scalars $`F / k \to F' / k'`.
* {forward}`TauCeti.IsFunctionField.isSeparable_adjoin_iff_D_ne_zero`: the differential criterion
  for a fixed parameter over a perfect field.
* {name}`TauCeti.nontrivial_kaehlerDifferential`, {name}`TauCeti.finrank_kaehlerDifferential_pos`:
  an essentially finite type field extension that is not algebraic has nonzero Kähler differentials.
* {forward}`TauCeti.transcendental_and_isSeparable_adjoin_of_D_ne_zero`: when
  $`\dim_F \Omega[F/k] = 1`, every element with nonzero differential is separating.
* {forward}`TauCeti.finrank_kaehlerDifferential_eq_one_iff`: $`\dim_F \Omega[F/k] = 1` exactly
  when an essentially finite type transcendental extension $`F / k` has a separating element.
* {forward}`TauCeti.two_le_finrank_kaehlerDifferential_iff`: without a separating element,
  $`\dim_F \Omega[F/k] \ge 2`; {forward}`TauCeti.two_le_finrank_kaehlerDifferential_of_pow_mem`
  produces this from an element outside the image of the base field $`k` with a $`p`-power in it.

## References

The result is Stichtenoth, _Algebraic Function Fields and Codes_, second edition, GTM 254,
§IV.1: the differential module of a function field with a separating element $`x` is
one-dimensional with basis $`dx`. The proof here is not his — he builds a differential module by
hand from derivations, whereas this file reads the statement off Mathlib's base-change theory of
Kähler differentials.

The characteristic-zero constant-field criterion is used in the Wronskian treatment of
Weierstrass points in D. M. Goldschmidt, _Algebraic Functions and Projective Curves_, GTM 215,
Springer, 2003.
-/

public section

noncomputable section

namespace TauCeti

open Module Polynomial KaehlerDifferential

open scoped IntermediateField nonZeroDivisors

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {x : F}

/-- The differentials of {lean}`F` over {lean}`k` are free of rank one on $`d x`, for {lean}`x` a
separating element. This is the whole content of the file; the public statements below are read off
it. -/
private theorem exists_basis_unit_D (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    ∃ b : Basis Unit F Ω[F⁄k], b () = D k F x := by
  -- Realize the rational function field inside `F` along `X ↦ x`, and let `F` carry the
  -- resulting `RatFunc k`-algebra structure; it is separable, hence formally étale.
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  refine ⟨kaehlerBasisOfFormallyEtale k (RatFunc k) F (kaehlerBasisRatFunc k), ?_⟩
  rw [kaehlerBasisOfFormallyEtale_apply, kaehlerBasisRatFunc_apply, KaehlerDifferential.map_D,
    algebraMap_ratFuncAlgebraOfTranscendental_X]

section Separating

variable [Algebra.IsSeparable k⟮x⟯ F] (hx : Transcendental k x)
include hx

/-- The differential of a separating element is nonzero. -/
theorem D_ne_zero_of_separating : D k F x ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_unit_D hx
  exact hb ▸ b.ne_zero ()

/-- *The Kähler differentials of a separably generated extension of transcendence degree one are
one-dimensional*: if {lean}`x` is transcendental over {lean}`k` and {lean}`F` is separable over
$`k(x)`, then {lean}`Ω[F⁄k]` is a one-dimensional {lean}`F`-vector space. -/
theorem finrank_kaehlerDifferential_eq_one_of_separating : finrank F Ω[F⁄k] = 1 := by
  obtain ⟨b, -⟩ := exists_basis_unit_D hx
  simpa using finrank_eq_card_basis b

/-- The differential $`d x` of a separating element {lean}`x` is a basis of {lean}`Ω[F⁄k]`; its
coordinate function sends $`d y` to the derivative $`dy/dx`. -/
def kaehlerBasisOfSeparating (hx : Transcendental k x) : Basis Unit F Ω[F⁄k] :=
  FiniteDimensional.basisSingleton Unit
    (finrank_kaehlerDifferential_eq_one_of_separating hx) (D k F x) (D_ne_zero_of_separating hx)

@[simp]
theorem kaehlerBasisOfSeparating_apply (i : Unit) : kaehlerBasisOfSeparating hx i = D k F x :=
  FiniteDimensional.basisSingleton_apply _ _ _ _ i

/-- The differential of a separating element spans all of {lean}`Ω[F⁄k]`. -/
theorem span_D_eq_top_of_separating : Submodule.span F {D k F x} = ⊤ := by
  have h := (kaehlerBasisOfSeparating hx).span_eq
  rwa [Set.range_unique, kaehlerBasisOfSeparating_apply] at h

/-- *Differentiation with respect to a separating element* {lean}`x`: the {lean}`k`-derivation of
{lean}`F` sending $`y` to the coordinate $`dy/dx` of $`d y` in the basis $`d x`. Its derivation
structure supplies the sum and product rules and the vanishing on {lean}`k`. -/
def derivativeOfSeparating (hx : Transcendental k x) : Derivation k F F :=
  ((kaehlerBasisOfSeparating hx).coord ()).compDer (D k F)

/-- The defining property of $`dy/dx`: it is the coordinate of $`d y` in the basis $`d x`. -/
@[simp]
theorem derivativeOfSeparating_smul_D (y : F) :
    derivativeOfSeparating hx y • D k F x = D k F y := by
  simpa [derivativeOfSeparating] using (kaehlerBasisOfSeparating hx).sum_repr (D k F y)

/-- The coordinate of $`d y` in the basis $`d x` is $`dy/dx`. -/
@[simp]
theorem kaehlerBasisOfSeparating_repr_D (y : F) :
    (kaehlerBasisOfSeparating hx).repr (D k F y) () = derivativeOfSeparating hx y := by
  simp [derivativeOfSeparating]

/-- The coordinate of a differential in the basis $`d y` is its coordinate in the basis
$`d x` times $`dx/dy`. -/
theorem kaehlerBasisOfSeparating_coord_change {y : F} [Algebra.IsSeparable k⟮y⟯ F]
    (hy : Transcendental k y) (η : Ω[F⁄k]) :
    (kaehlerBasisOfSeparating hy).coord () η =
      (kaehlerBasisOfSeparating hx).coord () η * derivativeOfSeparating hy x := by
  have hη : (kaehlerBasisOfSeparating hx).coord () η • D k F x = η := by
    simpa only [Fintype.sum_unique, kaehlerBasisOfSeparating_apply, Basis.coord_apply] using
      (kaehlerBasisOfSeparating hx).sum_repr η
  calc
    _ = (kaehlerBasisOfSeparating hy).coord ()
        ((kaehlerBasisOfSeparating hx).coord () η • D k F x) := congrArg _ hη.symm
    _ = _ := by
      simp only [map_smul, Basis.coord_apply, kaehlerBasisOfSeparating_repr_D, smul_eq_mul]

/-- $`dy/dx` is the only scalar taking $`d x` to $`d y`. -/
theorem eq_derivativeOfSeparating (y c : F) (hc : c • D k F x = D k F y) :
    c = derivativeOfSeparating hx y :=
  smul_left_injective F (D_ne_zero_of_separating hx)
    (hc.trans (derivativeOfSeparating_smul_D hx y).symm)

@[simp]
theorem derivativeOfSeparating_self : derivativeOfSeparating hx x = 1 :=
  (eq_derivativeOfSeparating hx x 1 (one_smul _ _)).symm

/-- *The chain rule for a separating element*: every {lean}`k`-derivation {name}`D` of {lean}`F`
into an {lean}`F`-module satisfies $`D y = (dy/dx) \cdot D x`. In particular a derivation is
determined by its value at {lean}`x`. -/
theorem _root_.Derivation.apply_eq_derivativeOfSeparating_smul {M : Type*} [AddCommGroup M]
    [Module F M] [Module k M] [IsScalarTower k F M] (D : Derivation k F M) (y : F) :
    D y = derivativeOfSeparating hx y • D x := by
  rw [← D.liftKaehlerDifferential_comp_D, ← derivativeOfSeparating_smul_D hx y,
    LinearMap.map_smul, D.liftKaehlerDifferential_comp_D]

/-- Differentiating with respect to a translate $`x - a` of a separating element is differentiating
with respect to {lean}`x`. -/
theorem derivativeOfSeparating_sub_algebraMap {a : k}
    (hxa : Transcendental k (x - algebraMap k F a)) [Algebra.IsSeparable k⟮x - algebraMap k F a⟯ F]
    (y : F) : derivativeOfSeparating hxa y = derivativeOfSeparating hx y := by
  have h1 : derivativeOfSeparating hxa x = 1 := by
    have h := derivativeOfSeparating_self hxa
    rwa [map_sub, Derivation.map_algebraMap, sub_zero] at h
  rw [(derivativeOfSeparating hxa).apply_eq_derivativeOfSeparating_smul hx y, h1, smul_eq_mul,
    mul_one]

/-- The derivative of a separating element {lean}`y` with respect to a separating element {lean}`x`
is nonzero. -/
theorem derivativeOfSeparating_ne_zero {y : F} [Algebra.IsSeparable k⟮y⟯ F] :
    derivativeOfSeparating hx y ≠ 0 := fun h ↦ by
  have hy : Transcendental k y := fun hya ↦ hx <| by
    have : Algebra.IsAlgebraic k k⟮y⟯ := IntermediateField.isAlgebraic_adjoin_simple hya.isIntegral
    have : Algebra.IsAlgebraic k F := Algebra.IsAlgebraic.trans (R := k) (S := k⟮y⟯) (A := F)
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hD := derivativeOfSeparating_smul_D hx y
  rw [h, zero_smul] at hD
  exact D_ne_zero_of_separating hy hD.symm

end Separating

section ExtendScalars

variable {k' F' : Type*} [Field k'] [Field F'] [SMul k k'] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- *Derivatives are stable under extension of scalars*: if {lean}`x` is separating for $`F / k` and
its image is separating for $`F' / k'`, then differentiating with respect to {lean}`x` commutes with
$`F \to F'`: $`dy/dx` computed in {lean}`F'` is the image of $`dy/dx` computed in {lean}`F`. -/
theorem derivativeOfSeparating_algebraMap {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (hx' : Transcendental k' (algebraMap F F' x))
    [Algebra.IsSeparable k'⟮algebraMap F F' x⟯ F'] (y : F) :
    derivativeOfSeparating hx' (algebraMap F F' y) =
      algebraMap F F' (derivativeOfSeparating hx y) := by
  -- `y ↦ dy/dx` in `F'` restricts to a `k`-derivation `F → F'`, so the chain rule for `x` applies
  -- to it.
  have h := (((derivativeOfSeparating hx').restrictScalars k).compAlgebraMap F)
    |>.apply_eq_derivativeOfSeparating_smul hx y
  simp only [Derivation.compAlgebraMap_apply, Derivation.restrictScalars_apply,
    derivativeOfSeparating_self] at h
  rw [h, Algebra.smul_def, mul_one]

end ExtendScalars

/-- Differentiation with respect to a separating element kills exactly the constants of
an exact characteristic-zero function field. -/
@[simp]
theorem derivativeOfSeparating_eq_zero_iff [CharZero k] [Algebra.IsSeparable k⟮x⟯ F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hx : Transcendental k x) (y : F) :
    derivativeOfSeparating hx y = 0 ↔ ∃ a : k, algebraMap k F a = y := by
  constructor
  · intro hy
    by_cases halg : IsAlgebraic k y
    · let _ := hex
      exact IsIntegrallyClosedIn.isIntegral_iff.mp halg.isIntegral
    · let _ := hF.finiteDimensional_adjoin halg
      have hDy : D k F y = 0 := by
        rw [← derivativeOfSeparating_smul_D hx y, hy, zero_smul]
      exact False.elim (D_ne_zero_of_separating halg hDy)
  · rintro ⟨a, rfl⟩
    exact (derivativeOfSeparating hx).map_algebraMap a

section TranscendentalDimension

variable [Algebra.EssFiniteType k F] [Algebra.Transcendental k F]

/-- *An element with nonzero differential is separating* when the Kähler differentials are
one-dimensional: if $`\dim_F \Omega[F/k] = 1` and $`d y \ne 0`, then {lean}`y` is transcendental
over {lean}`k` and $`F / k(y)` is separable. -/
theorem transcendental_and_isSeparable_adjoin_of_D_ne_zero (h : finrank F Ω[F⁄k] = 1) {y : F}
    (hy : D k F y ≠ 0) : Transcendental k y ∧ Algebra.IsSeparable k⟮y⟯ F := by
  -- The nonzero differential makes `k(y)` a separating subfield. Algebraicity of `y` would
  -- then make `F / k` algebraic as well, contradicting transcendence.
  have : Algebra.EssFiniteType k⟮y⟯ F := .of_comp k k⟮y⟯ F
  have := isSeparable_of_finrank_kaehlerDifferential_eq_one h
    (y := IntermediateField.AdjoinSimple.gen k y) (by simpa using hy)
  exact ⟨transcendental_of_isAlgebraic_adjoin, this⟩

/-- *The Kähler differentials of an essentially finite type transcendental field extension
are one-dimensional exactly when it admits a single separating element*:
$`\dim_F \Omega[F/k] = 1` if and only if
some $`x` transcendental over {lean}`k` makes $`F / k(x)` separable. -/
theorem finrank_kaehlerDifferential_eq_one_iff :
    finrank F Ω[F⁄k] = 1 ↔ ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, _⟩ ↦ finrank_kaehlerDifferential_eq_one_of_separating hx⟩
  -- Some `d y` is nonzero, and such a `y` is separating.
  obtain ⟨y, hy⟩ : ∃ y : F, D k F y ≠ 0 := by
    by_contra! H
    have := nontrivial_kaehlerDifferential (k := k) (F := F)
    refine (top_ne_bot : (⊤ : Submodule F Ω[F⁄k]) ≠ ⊥) ?_
    rw [← KaehlerDifferential.span_range_derivation k F, Submodule.span_eq_bot]
    rintro _ ⟨z, rfl⟩
    exact H z
  exact ⟨y, transcendental_and_isSeparable_adjoin_of_D_ne_zero h hy⟩

/-- *The Kähler differentials jump in dimension without a separating element*: an essentially finite
type transcendental field extension $`F / k` has $`\dim_F \Omega[F/k] \ge 2` exactly when no $`x`
transcendental over {lean}`k` makes $`F / k(x)` separable. -/
theorem two_le_finrank_kaehlerDifferential_iff :
    2 ≤ finrank F Ω[F⁄k] ↔ ∀ x : F, Transcendental k x → ¬ Algebra.IsSeparable k⟮x⟯ F := by
  have := finrank_kaehlerDifferential_pos (k := k) (F := F)
  have h2 : 2 ≤ finrank F Ω[F⁄k] ↔ ¬ finrank F Ω[F⁄k] = 1 := by omega
  rw [h2, finrank_kaehlerDifferential_eq_one_iff (k := k) (F := F)]
  simp only [not_exists, not_and]

/-- An element {lean}`α` of {lean}`F` outside {lean}`k` with a power $`\alpha^{q^n}` in {lean}`k`,
{lean}`q` the exponential characteristic of {lean}`k`, forces $`\dim_F \Omega[F/k] \ge 2`: such an
{lean}`α` rules out every separating element ({name}`TauCeti.not_isSeparable_adjoin_of_pow_mem`).
For instance $`\alpha = t^{1/p}` in $`F = \mathbb{F}_p(t^{1/p})(X)` over $`k = \mathbb{F}_p(t)`. -/
theorem two_le_finrank_kaehlerDifferential_of_pow_mem (q : ℕ) [ExpChar k q] {α : F}
    (hα : α ∉ (algebraMap k F).range) {n : ℕ} (hn : α ^ q ^ n ∈ (algebraMap k F).range) :
    2 ≤ finrank F Ω[F⁄k] :=
  (two_le_finrank_kaehlerDifferential_iff (k := k) (F := F)).mpr fun _ hx ↦
    not_isSeparable_adjoin_of_pow_mem q hα hn hx

end TranscendentalDimension

variable [PerfectField k]

namespace IsFunctionField

/-- An element of a one-variable function field over a perfect field is separating exactly when its
universal differential is nonzero. Both sides fail for an algebraic {lean}`x`: its differential
vanishes, while separability of $`F / k(x)` would make the function field algebraic over {lean}`k`.
-/
@[simp]
theorem isSeparable_adjoin_iff_D_ne_zero (hF : IsFunctionField k F) :
    Algebra.IsSeparable k⟮x⟯ F ↔ D k F x ≠ 0 := by
  have : Algebra.EssFiniteType k F := hF.essFiniteType
  have : Algebra.Transcendental k F := trdeg_ne_zero_iff.mp (hF.trdeg_eq_one ▸ one_ne_zero)
  have hdim : finrank F Ω[F⁄k] = 1 := by
    obtain ⟨y, hy, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    let _ := hsep
    exact finrank_kaehlerDifferential_eq_one_of_separating hy
  refine ⟨fun hsep ↦ ?_, fun hDx ↦
    (transcendental_and_isSeparable_adjoin_of_D_ne_zero hdim hDx).2⟩
  let _ := hsep
  exact D_ne_zero_of_separating transcendental_of_isAlgebraic_adjoin

end IsFunctionField

end TauCeti
