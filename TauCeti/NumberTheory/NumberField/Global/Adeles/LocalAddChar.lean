/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.PontryaginDual
public import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure
public import TauCeti.NumberTheory.LocalField.Haar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard additive characters of the completions of a number field at finite places

Let $`K` be a number field, $`v` a finite place of $`K`, $`K_v` the completion, $`\mathcal{O}_v` its
ring of integers and $`\mathfrak{D}` the different of $`K / \mathbb{Q}`, with
$`d_v = \operatorname{ord}_v \mathfrak{D}`. The standard additive character $`\psi_f` of the finite
adeles ({name}`TauCeti.GlobalNumberFields.finiteAdeleAddChar`) restricts to $`K_v`, placed in the
finite adeles as the adeles supported at $`v`. This restriction is the *standard character*
$`\psi_v = \operatorname{adicCompletionAddChar}(K, v)` of $`K_v`. This file proves:

* $`\psi_f` is the product of the $`\psi_v`: $`\psi_f (a) = \prod_{v \in S} \psi_v (a_v)` for every
  finite set $`S` of places outside which $`a` is integral
  ({forward (full := TauCeti.GlobalNumberFields.finiteAdeleAddChar_eq_prod)}`finiteAdeleAddChar_eq_prod`).
  Since $`\psi_v (a_v) = 1` for all but finitely many $`v`
  ({forward (full := TauCeti.GlobalNumberFields.hasFiniteMulSupport_adicCompletionAddChar)}`hasFiniteMulSupport_adicCompletionAddChar`),
  this is also $`\psi_f(a) = \prod\nolimits^{\mathrm{f}}_{v} \psi_v(a_v)`
  ({forward (full := TauCeti.GlobalNumberFields.finiteAdeleAddChar_eq_finprod)}`finiteAdeleAddChar_eq_finprod`).
* The annihilator of $`\mathcal{O}_v` under $`(x, y) \mapsto \psi_v(x y)` is the local inverse
  different $`\mathfrak{D}_v^{-1} = \{y \mid v(y) \le \exp(d_v)\}`
  ({forward (full := TauCeti.GlobalNumberFields.forall_adicCompletionAddChar_mul_eq_one_iff)}`forall_adicCompletionAddChar_mul_eq_one_iff`).
  This is the local form of the adelic statement
  {name (full := TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_mul_eq_one_iff)}`forall_finiteAdeleAddChar_mul_eq_one_iff`,
  from which it is deduced. In particular $`\psi_v` is nontrivial and its conductor exponent is
  $`d_v`
  ({forward (full := TauCeti.GlobalNumberFields.conductorExponent_adicCompletionAddChar)}`conductorExponent_adicCompletionAddChar`):
  the largest fractional ideal on which $`\psi_v` is trivial is $`\mathfrak{D}_v^{-1}`.
* $`K_v` is its own Pontryagin dual through $`a \mapsto \psi_v (a \cdot)`
  ({forward (full := TauCeti.GlobalNumberFields.adicCompletionContinuousMulEquiv)}`adicCompletionContinuousMulEquiv`):
  every continuous additive character of $`K_v` is $`\psi_v (a \cdot)` for exactly one $`a`
  ({forward (full := TauCeti.GlobalNumberFields.existsUnique_eq_mulShift_adicCompletionAddChar)}`existsUnique_eq_mulShift_adicCompletionAddChar`).
* The self-dual Haar measure of $`\psi_v` ({name}`AddChar.selfDualMeasure`) is
  $`N(\mathfrak{D}_v)^{-1/2} dx_v`, where $`dx_v` gives $`\mathcal{O}_v` mass one and
  $`N(\mathfrak{D}_v) = N(v)^{d_v}`
  ({forward (full := TauCeti.GlobalNumberFields.selfDualMeasure_adicCompletionAddChar)}`selfDualMeasure_adicCompletionAddChar`);
  it gives $`\mathcal{O}_v` the mass $`N(\mathfrak{D}_v)^{-1/2}`, which is $`1` for all but finitely
  many $`v`
  ({forward (full := TauCeti.GlobalNumberFields.eventually_selfDualMeasure_adicCompletionAddChar_eq)}`eventually_selfDualMeasure_adicCompletionAddChar_eq`).

## Sign convention

On $`K` the finite part $`\psi_f` is $`\exp(2\pi i \operatorname{Tr}_{K/\mathbb{Q}}(\cdot))`, and
the infinite part of the standard adelic character carries the opposite sign. This agrees with
Tate's character $`\exp(2\pi i \lambda(x))` (Tate, §2.2), where $`\lambda` is the fractional part at
$`p` and $`\lambda(x) = -x` at $`\infty`. The opposite convention $`\exp(-2\pi i \{x\}_p)` at the
finite places is the inverse $`\psi_v^{-1}`. A character and its inverse have the same annihilators,
conductor exponent ({name}`AddChar.conductorExponent_inv`) and self-dual measure
({name}`AddChar.selfDualMeasure_inv`), so the annihilator, conductor-exponent and self-dual-measure
statements here hold verbatim for $`\psi_v^{-1}`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.adicCompletionAddChar`: the standard character of $`K_v`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_eq_prod`: $`\psi_f = \prod_v \psi_v`.
* {forward}`TauCeti.GlobalNumberFields.finiteAdeleAddChar_eq_finprod`:
  $`\psi_f(a) = \prod\nolimits^{\mathrm{f}}_{v} \psi_v(a_v)`.
* {forward}`TauCeti.GlobalNumberFields.forall_adicCompletionAddChar_mul_eq_one_iff`: the annihilator
  of $`\mathcal{O}_v` is the local inverse different.
* {forward}`TauCeti.GlobalNumberFields.conductorExponent_adicCompletionAddChar`:
  $`\nu(\psi_v) = d_v`.
* {forward}`TauCeti.GlobalNumberFields.adicCompletionContinuousMulEquiv`,
  {forward}`TauCeti.GlobalNumberFields.existsUnique_eq_mulShift_adicCompletionAddChar`: Pontryagin
  self-duality of $`K_v`.
* {forward}`TauCeti.GlobalNumberFields.selfDualMeasure_adicCompletionAddChar`,
  {forward}`TauCeti.GlobalNumberFields.selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers`:
  the self-dual measure is $`N(\mathfrak{D}_v)^{-1/2} dx_v`.
* {forward}`TauCeti.GlobalNumberFields.eventually_selfDualMeasure_adicCompletionAddChar_eq`: for all
  but finitely many $`v`, the conductor exponent is $`0` and the self-dual measure is $`dx_v`; in
  particular it gives $`\mathcal{O}_v` mass one
  ({forward (full := TauCeti.GlobalNumberFields.eventually_selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers)}`eventually_selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers`).
* {forward}`TauCeti.GlobalNumberFields.selfDualMeasure_adicCompletionAddChar_eq_smul_localAddHaar`:
  the self-dual measure is $`(N(v)^{d_v})^{-1/2}` times
  {name (full := TauCeti.localAddHaar)}`localAddHaar`, with the scalar in $`\mathbb{R}\ge0`.

## References

The statements at finite places are adapted from the source's finite local standard character,
its lemma on the annihilator of the integers, its finite local additive Tamagawa measure and
its self-duality lemma for that measure in the file RiemannMasullo/AppA\_AlgebraicNT/Sec3.lean of
the Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo). There the local
annihilator is computed through local traces; here it is read off the adelic annihilator.

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §2.2.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField MeasureTheory Measure ValuativeRel TauCeti
open scoped NumberField nonZeroDivisors ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- *The standard additive character $`\psi_v` of the completion $`K_v`* of a number field at a
finite place {lean}`v`: the restriction of the standard character $`\psi_f` of the finite adeles to
the adeles supported at {lean}`v`. It is trivial on $`\mathcal{O}_v`, the annihilator of
$`\mathcal{O}_v` under $`(x, y) \mapsto \psi_v(x y)` is the local inverse different
({forward}`forall_adicCompletionAddChar_mul_eq_one_iff`), and $`\psi_f` is the product of the
$`\psi_v` ({forward}`finiteAdeleAddChar_eq_prod`). -/
def adicCompletionAddChar : AddChar (v.adicCompletion K) Circle :=
  (finiteAdeleAddChar K).compAddMonoidHom (single K v).toLinearMap.toAddMonoidHom

variable {K v}

/-- $`\psi_v (x)` is $`\psi_f` of the finite adele supported at {lean}`v` with {lean}`v`-component
{lean}`x`. -/
theorem adicCompletionAddChar_apply (x : v.adicCompletion K) :
    adicCompletionAddChar K v x = finiteAdeleAddChar K (single K v x) :=
  (rfl)

/-- $`\psi_v` is trivial on the local integers $`\mathcal{O}_v`. -/
@[simp]
theorem adicCompletionAddChar_apply_of_mem {x : v.adicCompletion K}
    (hx : x ∈ v.adicCompletionIntegers K) : adicCompletionAddChar K v x = 1 :=
  finiteAdeleAddChar_apply_of_mem_integralAdeles <|
    mem_integralAdeles.2 ((single_mem_integralAdeles_iff v).2 hx)

/-- $`\psi_v` is locally constant, being trivial on the open subgroup $`\mathcal{O}_v`. -/
theorem isLocallyConstant_adicCompletionAddChar :
    IsLocallyConstant (adicCompletionAddChar K v) :=
  isLocallyConstant_finiteAdeleAddChar.comp_continuous (single K v).continuous

/-- $`\psi_v` is continuous. -/
@[continuity, fun_prop]
theorem continuous_adicCompletionAddChar : Continuous (adicCompletionAddChar K v) :=
  isLocallyConstant_adicCompletionAddChar.continuous

/-- *$`\psi_f` is the product of the local characters $`\psi_v`.* If the finite adele {lean}`a` is
integral at every place outside the finite set {lean}`S`, then
$`\psi_f (a) = \prod_{v \in S} \psi_v (a_v)`. -/
theorem finiteAdeleAddChar_eq_prod (a : FiniteAdeleRing (𝓞 K) K)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∉ S, a w ∈ w.adicCompletionIntegers K) :
    finiteAdeleAddChar K a = ∏ u ∈ S, adicCompletionAddChar K u (a u) := by
  classical
  -- `a` differs from the sum of its components at `S` by an integral finite adele
  have hint : a - ∑ u ∈ S, single K u (a u) ∈ integralAdeles (𝓞 K) K := by
    refine mem_integralAdeles.2 fun w ↦ ?_
    rw [FiniteAdeleRing.sub_apply, sum_single_apply]
    split_ifs with hw
    · rw [sub_self]
      exact zero_mem _
    · rw [sub_zero]
      exact hS w hw
  calc finiteAdeleAddChar K a
      = finiteAdeleAddChar K (∑ u ∈ S, single K u (a u) + (a - ∑ u ∈ S, single K u (a u))) := by
        rw [add_sub_cancel]
    _ = ∏ u ∈ S, adicCompletionAddChar K u (a u) := by
        rw [finiteAdeleAddChar_add_of_mem_integralAdeles hint, AddChar.map_sum_eq_prod]
        simp only [adicCompletionAddChar_apply]

/-- For every finite adele {lean}`a`, $`\psi_v (a_v) = 1` for all but finitely many places $`v`. -/
theorem hasFiniteMulSupport_adicCompletionAddChar (a : FiniteAdeleRing (𝓞 K) K) :
    Function.HasFiniteMulSupport fun v ↦ adicCompletionAddChar K v (a v) :=
  (Filter.eventually_cofinite.mp a.cofinite_mem_adicCompletionIntegers).subset fun _ hv ha ↦
    hv (adicCompletionAddChar_apply_of_mem ha)

/-- *$`\psi_f` is the product of the local characters*, as a {name}`finprod`:
$`\psi_f(a) = \prod\nolimits^{\mathrm{f}}_{v} \psi_v(a_v)` for every finite adele {lean}`a`. -/
theorem finiteAdeleAddChar_eq_finprod (a : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleAddChar K a = ∏ᶠ v, adicCompletionAddChar K v (a v) := by
  set S := (Filter.eventually_cofinite.mp a.cofinite_mem_adicCompletionIntegers).toFinset
  have hS (w : HeightOneSpectrum (𝓞 K)) (hw : w ∉ S) : a w ∈ w.adicCompletionIntegers K :=
    by_contra fun h ↦ hw ((Set.Finite.mem_toFinset _).mpr h)
  rw [finiteAdeleAddChar_eq_prod a S hS]
  exact (finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦
    by_contra fun hwS ↦ hw (adicCompletionAddChar_apply_of_mem (hS w hwS))).symm

/-- In $`\mathbb{A}^f`, the products of the finite adele supported at {lean}`v` with {lean}`y` by
integral finite adeles are the finite adeles supported at {lean}`v` with component in
$`y \mathcal{O}_v`. -/
private theorem forall_single_mul_iff (y : v.adicCompletion K) :
    (∀ x ∈ v.adicCompletionIntegers K, adicCompletionAddChar K v (x * y) = 1) ↔
      ∀ u ∈ integralAdeles (𝓞 K) K, finiteAdeleAddChar K (single K v y * u) = 1 := by
  refine ⟨fun h u hu ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← single_mul, mul_comm]
    exact h _ (mem_integralAdeles.1 hu v)
  · have hu := h (single K v x) (mem_integralAdeles.2 ((single_mem_integralAdeles_iff v).2 hx))
    rwa [← single_mul, single_apply_self, mul_comm] at hu

/-- *The annihilator of $`\mathcal{O}_v` is the local inverse different.* For $`y \in K_v`,
$`\psi_v(x y) = 1` for every $`x \in \mathcal{O}_v` exactly when $`y \in \mathfrak{D}_v^{-1}`, that
is, its valuation satisfies $`v(y) \le \exp(d_v)` where $`d_v` is the {lean}`v`-adic order of
the different $`\mathfrak{D}` of $`K / \mathbb{Q}`. -/
theorem forall_adicCompletionAddChar_mul_eq_one_iff (y : v.adicCompletion K) :
    (∀ x ∈ v.adicCompletionIntegers K, adicCompletionAddChar K v (x * y) = 1) ↔
      Valued.v y ≤ WithZero.exp
        (FractionalIdeal.count K v (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)) := by
  rw [forall_single_mul_iff, forall_finiteAdeleAddChar_mul_eq_one_iff,
    single_mem_finiteAdelicIdeal_iff, Units.val_mk0,
    FractionalIdeal.count_dual_one_eq_neg_count_differentIdeal ℤ ℚ, neg_neg]

/-- The standard character $`\psi_v` is nontrivial. -/
theorem adicCompletionAddChar_ne_one : adicCompletionAddChar K v ≠ 1 := by
  intro h
  set d := FractionalIdeal.count K v (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
  obtain ⟨y, hy⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (d + 1))
  have := (forall_adicCompletionAddChar_mul_eq_one_iff y).1 fun x _ ↦ by rw [h, _root_.one_apply]
  rw [hy, WithZero.exp_le_exp] at this
  omega

/-- *The conductor exponent of $`\psi_v` is the order $`d_v` of the different at {lean}`v`*: the
largest fractional ideal of $`K_v` on which $`\psi_v` is trivial is the local inverse different
$`\mathfrak{D}_v^{-1} = \mathcal{m}^{-d_v}`. -/
theorem conductorExponent_adicCompletionAddChar :
    (adicCompletionAddChar K v).conductorExponent =
      FractionalIdeal.count K v (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
  set d := FractionalIdeal.count K v (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
  set ψ := adicCompletionAddChar K v
  have h0 := AddChar.setOf_eq_one_mem_nhds_zero (continuous_adicCompletionAddChar (K := K) (v := v))
  -- both descriptions of the annihilator of `𝒪_v` give the same balls `Valued.v y ≤ exp n`
  have key (y : v.adicCompletion K) :
      Valued.v y ≤ WithZero.exp ψ.conductorExponent ↔ Valued.v y ≤ WithZero.exp d := by
    rw [← forall_adicCompletionAddChar_mul_eq_one_iff, ← neg_neg ψ.conductorExponent,
      ← valuation_le_uniformizer_zpow_iff_valued_le, ← sub_zero (-ψ.conductorExponent),
      ← AddChar.forall_mul_eq_one_iff_valuation_le h0 adicCompletionAddChar_ne_one 0]
    simp only [zpow_zero, ← mem_adicCompletionIntegers_iff_valuation_le_one]
  obtain ⟨y, hy⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp d)
  obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp ψ.conductorExponent)
  have h₁ := (key y).2 (by rw [hy])
  have h₂ := (key z).1 (by rw [hz])
  rw [hy, WithZero.exp_le_exp] at h₁
  rw [hz, WithZero.exp_le_exp] at h₂
  omega

/-! # Pontryagin self-duality -/

/-- *Every continuous additive character of $`K_v` is $`\psi_v (a \cdot)`* for exactly one
$`a \in K_v`. -/
theorem existsUnique_eq_mulShift_adicCompletionAddChar {χ : AddChar (v.adicCompletion K) Circle}
    (hχ : Continuous χ) : ∃! a, χ = (adicCompletionAddChar K v).mulShift a :=
  AddChar.existsUnique_eq_mulShift_of_continuous continuous_adicCompletionAddChar
    adicCompletionAddChar_ne_one hχ

/-- *Pontryagin self-duality of $`K_v`*: $`a \mapsto \psi_v (a \cdot)` is an isomorphism of
topological groups from $`K_v` onto its Pontryagin dual. -/
noncomputable def adicCompletionContinuousMulEquiv :
    Multiplicative (v.adicCompletion K) ≃ₜ* PontryaginDual (Multiplicative (v.adicCompletion K)) :=
  AddChar.localFieldContinuousMulEquiv (adicCompletionAddChar K v) continuous_adicCompletionAddChar
    adicCompletionAddChar_ne_one

/-- {name}`adicCompletionContinuousMulEquiv` sends {lean}`a` to the character
$`x \mapsto \psi_v(x a)`. -/
@[simp]
theorem adicCompletionContinuousMulEquiv_apply_apply (a x : v.adicCompletion K) :
    adicCompletionContinuousMulEquiv (K := K) (v := v) (.ofAdd a) (.ofAdd x) =
      adicCompletionAddChar K v (x * a) :=
  AddChar.localFieldContinuousMulEquiv_apply_apply ..

/-! # The self-dual measure -/

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]

/-- *The self-dual measure of $`\psi_v` is $`N(\mathfrak{D}_v)^{-1/2} dx_v`*, where $`dx_v` is the
Haar measure giving $`\mathcal{O}_v` mass one and $`N(\mathfrak{D}_v) = N(v)^{d_v}` is the absolute
norm of the local different. -/
theorem selfDualMeasure_adicCompletionAddChar :
    (adicCompletionAddChar K v).selfDualMeasure =
      ((Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-(FractionalIdeal.count K v
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) / 2)) •
        addHaarMeasure (integerPositiveCompacts (v.adicCompletion K)) := by
  rw [addHaarMeasure_unique (adicCompletionAddChar K v).selfDualMeasure
      (integerPositiveCompacts (v.adicCompletion K)), coe_integerPositiveCompacts,
    AddChar.selfDualMeasure_integer, conductorExponent_adicCompletionAddChar,
    natCard_residueField_adicCompletion_eq_absNorm]

/-- *The self-dual mass of $`\mathcal{O}_v`.* The self-dual measure of $`\psi_v` gives
$`\mathcal{O}_v` the mass $`N(\mathfrak{D}_v)^{-1/2} = N(v)^{-d_v / 2}`. -/
theorem selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers :
    (adicCompletionAddChar K v).selfDualMeasure (v.adicCompletionIntegers K) =
      (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-(FractionalIdeal.count K v
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) / 2) := by
  rw [coe_adicCompletionIntegers_eq_integer, AddChar.selfDualMeasure_integer,
    conductorExponent_adicCompletionAddChar, natCard_residueField_adicCompletion_eq_absNorm]

variable (K) in
/-- *The self-dual measures are almost all normalized.* For all but finitely many finite places
$`v`, namely those not dividing the different, $`\psi_v` has conductor exponent $`0` and its
self-dual measure is the Haar measure $`dx_v` giving $`\mathcal{O}_v` mass one. This is the
condition needed for the restricted product of the self-dual measures to be defined. -/
theorem eventually_selfDualMeasure_adicCompletionAddChar_eq
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)] :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (adicCompletionAddChar K v).conductorExponent = 0 ∧
        (adicCompletionAddChar K v).selfDualMeasure =
          addHaarMeasure (integerPositiveCompacts (v.adicCompletion K)) := by
  filter_upwards [FractionalIdeal.finite_factors
    (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)] with v hv
  refine ⟨conductorExponent_adicCompletionAddChar.trans hv, ?_⟩
  rw [selfDualMeasure_adicCompletionAddChar, hv, Int.cast_zero, neg_zero, zero_div,
    ENNReal.rpow_zero, one_smul]

variable (K) in
/-- The self-dual measures of the $`\psi_v` give $`\mathcal{O}_v` mass one for all but finitely many
finite places $`v`. This is the hypothesis under which their restricted product is defined. -/
theorem eventually_selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)] :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (adicCompletionAddChar K v).selfDualMeasure (v.adicCompletionIntegers K) = 1 :=
  (eventually_selfDualMeasure_adicCompletionAddChar_eq K).mono fun v hv ↦ by
    rw [hv.2, ← localAddHaar_def, coe_adicCompletionIntegers_eq_integer, localAddHaar_integer]

open scoped NNReal in
/-- *The self-dual measure of $`\psi_v` as a multiple of $`dx_v`.* The self-dual measure of
$`\psi_v` is $`(N(v)^{d_v})^{-1/2}` times the normalized Haar measure {name}`localAddHaar` giving
$`\mathcal{O}_v` mass one, with $`d_v` the exponent of {lean}`v` in the different. This restates
{name}`selfDualMeasure_adicCompletionAddChar` with a scalar in $`\mathbb{R}\ge0` and the exponent
counted in the integral different. -/
theorem selfDualMeasure_adicCompletionAddChar_eq_smul_localAddHaar :
    (adicCompletionAddChar K v).selfDualMeasure =
      (((Ideal.absNorm v.asIdeal : ℝ≥0) ^ (Associates.mk v.asIdeal).count
        (Associates.mk (differentIdeal ℤ (𝓞 K))).factors) ^ (-(1 / 2 : ℝ))) •
        localAddHaar (v.adicCompletion K) := by
  have hN : (Ideal.absNorm v.asIdeal : ℝ≥0) ≠ 0 := by
    simpa using (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors).2
      (mem_nonZeroDivisors_of_ne_zero v.ne_bot)
  rw [selfDualMeasure_adicCompletionAddChar, localAddHaar_def,
    FractionalIdeal.count_coeIdeal K v differentIdeal_ne_bot, ENNReal.smul_def]
  congr 1
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, ENNReal.coe_rpow_of_ne_zero hN]
  congr 1
  simp [div_eq_mul_inv]

end TauCeti.GlobalNumberFields
