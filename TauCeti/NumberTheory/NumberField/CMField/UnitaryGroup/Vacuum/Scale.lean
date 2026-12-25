/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FiniteThetaBound
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardTheta
import scripts.DocRoles

set_option doc.verso true

/-!
# Vacuum scales

Let $`W` be Weil data for a CM type of a CM field $`E`, $`s : n \to \mathbb{Z}^x` a signature,
$`\operatorname{vac}` the vacuum of the space of data $`\mathcal{S}(V)` and
$`\theta : \mathcal{S}(V) \to \mathbb{C}` a continuous complex-linear functional, in the
construction a theta functional. The _values_ of a datum $`f` are its theta values
$`\theta(\varrho(\operatorname{finVec}(x)) f)` at the finite points $`\operatorname{finVec}(x)`
(archimedean part $`0`, finite part $`\alpha x`). A _vacuum scale_ for $`\theta` with constants $`C`
and $`q_1` is a nonzero $`c : \mathbb{C}` such that every value
$`c \cdot \theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac})` is an algebraic integer
whose conjugates under the automorphisms of $`\mathbb{C}` all have absolute value at most
$`\exp (C \cdot q_1^2)`. {forward (full := TauCeti.WeilData.IsVacuumScale)}`IsVacuumScale` accepts
any continuous complex-linear $`\theta`; only the nonvanishing theorem requires $`\theta` to be a
theta functional
({name (full := TauCeti.ReproducingModel.IsThetaFunctional)}`ReproducingModel.IsThetaFunctional`),
and for $`\theta = 0` every nonzero $`c` is a scale.

{forward (full := TauCeti.WeilData.IsVacuumScale)}`IsVacuumScale` checks one level $`q_1` at a time.
The construction that uses it fixes a theta functional of the standard line and needs, at every
level $`q_1`, a vacuum scale for one common constant $`C`, depending only on the fixed parameters; a
vacuum scale at each level, each for its own constant, does not by itself give such a common
constant. A theta functional is unique only up to a scalar, and the scalar changes which $`c` are
scales, so $`\theta` is part of the data. In rank one the values of the integral vacuum
$`\operatorname{vac}^\circ = c \bullet \operatorname{vac}` are exactly the values
$`c \cdot \theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac})`, so a vacuum scale makes
them integral and bounded.

Requiring the bound for every automorphism of $`\mathbb{C}` implies it over the reflex field; the
two conditions agree when that field has a single infinite place, as every automorphism of
$`\mathbb{C}` then has the absolute values of one over it
({name (scope := "TauCeti.NumberTheory.NumberField.InfinitePlace.NormPreservingLift")}`RingEquiv.exists_algEquiv_complex_norm_eq`).
The values are required to be algebraic integers ({lean}`IsIntegral ℤ (A := ℂ)`); for an algebraic
number $`z` this is integrality of $`z` under every embedding of $`\mathbb{Q}(z)` into an algebraic
closure of $`\mathbb{Q}_p`, for every prime $`p`.

## Main definitions

* {forward_lean}`TauCeti.WeilData.IsVacuumScale W θ C q₁ c`: $`c` is a vacuum scale for
  $`\theta` with constants $`C` and $`q_1`.

## Main results

* {forward}`TauCeti.WeilData.IsVacuumScale.mono`: the bound can be raised.
* {forward}`TauCeti.WeilData.apply_dataHeisenbergRep_integralVacuum`: every translate
  $`\theta(\varrho(y) \operatorname{vac}^\circ)` of the integral vacuum is $`c^{\#n}` times that of
  the vacuum; in rank one
  ({forward}`TauCeti.WeilData.apply_dataHeisenbergRep_integralVacuum_of_card_eq_one`) they are the
  scaled values.
* {forward}`TauCeti.WeilData.exists_apply_dataHeisenbergRep_finVec_integralVacuum_ne_zero`: for a
  theta functional and $`c \ne 0`, some value of the integral vacuum is nonzero, in every rank.
* {forward}`TauCeti.WeilData.isVacuumScale_iff_of_card_eq_one`: in rank one, a vacuum scale is a
  nonzero $`c` for which the values of the integral vacuum are integral, with bounded conjugates.
* {forward}`TauCeti.WeilData.IsVacuumScale.isIntegral_integralVacuum`,
  {forward}`TauCeti.WeilData.IsVacuumScale.norm_integralVacuum_le`: in rank one the values of the
  integral vacuum of a vacuum scale are integral, with conjugates at most $`\exp (C \cdot q_1^2)`.
* {forward}`TauCeti.WeilData.apply_dataHeisenbergRep_integralVacuum_eq_prod`,
  {forward}`TauCeti.WeilData.IsVacuumScale.isIntegral_integralVacuum_of_eq_prod`,
  {forward}`TauCeti.WeilData.IsVacuumScale.norm_integralVacuum_le_of_eq_prod`: when
  $`\theta(\varrho(y) \operatorname{vac})` factors as a product $`\prod_i f(i)`,
  $`\theta(\varrho(y) \operatorname{vac}^\circ)` factors as $`\prod_i c \cdot f(i)`; in particular,
  when the values at $`\operatorname{finVec}(x)` factor coordinatewise over a functional $`\theta_1`
  with vacuum scale $`c`, the values of $`\operatorname{vac}^\circ` are algebraic integers with
  conjugates at most $`\exp(C \cdot q_1^2)^{\#n}`.
* {forward}`TauCeti.WeilData.IsVacuumScale.exists_isThetaFunctional_standard_integralVacuum`: on the
  standard space of rank $`\#n`, a rank-one vacuum scale gives a theta functional for which the
  integral vacuum has product values, integral values, conjugate bound $`\exp(C \cdot q_1^2)^{\#n}`,
  and a nonzero value.

## Provenance

Adapted from the source's vacuum-scale predicate, the source's integral vacuum, the source's product
formula for the integral vacuum at finite points, the source's integrality bound for the integral
vacuum, the source's bound on the conjugates of the integral vacuum, and the source's nonvanishing
lemma for the integral vacuum in
[grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean][IntegralVacuum] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), where the last four declarations are the sources of the rank-$`n` product, integrality,
conjugate-bound, and nonvanishing results here. There the theta functional of the standard line is
fixed, integrality is stated through $`p`-adic embeddings and conjugates are taken over the reflex
field; here the theta functional and the signature are parameters, integrality is
{lean}`IsIntegral ℤ (A := ℂ)` and conjugates are taken under all automorphisms of $`\mathbb{C}`. The
existence of a vacuum scale with $`C` independent of the level is not proved here.

[IntegralVacuum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- *Vacuum scales.* {lean}`c` is a vacuum scale for the functional {lean}`θ` with constants
{lean}`C` and {lean}`q₁` if $`c \ne 0` and every value
$`c \cdot \theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac})` of the scaled vacuum at a
finite point is an algebraic integer whose conjugates under all automorphisms of $`\mathbb{C}` have
absolute value at most $`\exp (C \cdot q_1^2)`. -/
structure IsVacuumScale (θ : W.spaceOfData s →L[ℂ] ℂ) (C q₁ : ℝ) (c : ℂ) : Prop where
  ne_zero : c ≠ 0
  isIntegral (x : n → 𝔸ᶠ[E]) :
    IsIntegral ℤ (c * θ (W.dataHeisenbergRep s (W.finVec x) (W.dataVacuum s)))
  norm_le (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[E]) :
    ‖σ (c * θ (W.dataHeisenbergRep s (W.finVec x) (W.dataVacuum s)))‖ ≤ Real.exp (C * q₁ ^ 2)

variable {W} {θ : W.spaceOfData s →L[ℂ] ℂ} {C q₁ : ℝ} {c : ℂ}

/-- A vacuum scale with constant {lean}`C` is one with any larger constant {lean}`C'`. -/
theorem IsVacuumScale.mono (hc : W.IsVacuumScale θ C q₁ c) {C' : ℝ} (hC : C ≤ C') :
    W.IsVacuumScale θ C' q₁ c where
  ne_zero := hc.ne_zero
  isIntegral := hc.isIntegral
  norm_le σ x := (hc.norm_le σ x).trans <| Real.exp_le_exp.2 <|
    mul_le_mul_of_nonneg_right hC (sq_nonneg q₁)

variable (W) in
/-- *The translates of the integral vacuum*: for every adelic vector {lean}`y`, the value
$`\theta(\varrho(y) \operatorname{vac}^\circ)` of the integral vacuum
$`\operatorname{vac}^\circ = c^{\#n} \bullet \operatorname{vac}` is
$`c^{\#n} \cdot \theta(\varrho(y) \operatorname{vac})`. -/
@[simp]
theorem apply_dataHeisenbergRep_integralVacuum (θ : W.spaceOfData s →L[ℂ] ℂ) (c : ℂ)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    θ (W.dataHeisenbergRep s y (W.integralVacuum c s)) =
      c ^ Fintype.card n * θ (W.dataHeisenbergRep s y (W.dataVacuum s)) := by
  simp only [integralVacuum_def, map_smul, smul_eq_mul]

variable (W) in
/-- *The translates of the integral vacuum in rank one*: for a signature of rank one and every
adelic vector {lean}`y`, the value $`\theta(\varrho(y) \operatorname{vac}^\circ)` of the integral
vacuum $`\operatorname{vac}^\circ = c \bullet \operatorname{vac}` is
$`c \cdot \theta(\varrho(y) \operatorname{vac})`. -/
theorem apply_dataHeisenbergRep_integralVacuum_of_card_eq_one (hn : Fintype.card n = 1)
    (θ : W.spaceOfData s →L[ℂ] ℂ) (c : ℂ) (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    θ (W.dataHeisenbergRep s y (W.integralVacuum c s)) =
      c * θ (W.dataHeisenbergRep s y (W.dataVacuum s)) := by
  simp only [apply_dataHeisenbergRep_integralVacuum, hn, pow_one]

/-- *The integral vacuum has a nonzero value*: for $`c \ne 0` and a theta functional {lean}`θ` of
$`\Lambda_V`, some value $`\theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac}^\circ)` of
the integral vacuum $`\operatorname{vac}^\circ = c^{\#n} \bullet \operatorname{vac}` is nonzero. -/
theorem exists_apply_dataHeisenbergRep_finVec_integralVacuum_ne_zero (hc : c ≠ 0)
    {V : FramedHermitianSpace E s}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) :
    ∃ x, θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)) ≠ 0 := by
  obtain ⟨x, hx⟩ := W.exists_apply_dataHeisenbergRep_finVec_dataVacuum_ne_zero hθ
  exact ⟨x, by rw [apply_dataHeisenbergRep_integralVacuum]; exact mul_ne_zero (pow_ne_zero _ hc) hx⟩

/-- In rank one, the values of the integral vacuum of a vacuum scale are algebraic integers. -/
theorem IsVacuumScale.isIntegral_integralVacuum (hn : Fintype.card n = 1)
    (hc : W.IsVacuumScale θ C q₁ c) (x : n → 𝔸ᶠ[E]) :
    IsIntegral ℤ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s))) := by
  rw [apply_dataHeisenbergRep_integralVacuum_of_card_eq_one W hn]
  exact hc.isIntegral x

/-- In rank one, the conjugates of the values of the integral vacuum of a vacuum scale have
absolute value at most $`\exp (C \cdot q_1^2)`. -/
theorem IsVacuumScale.norm_integralVacuum_le (hn : Fintype.card n = 1)
    (hc : W.IsVacuumScale θ C q₁ c) (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[E]) :
    ‖σ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)))‖ ≤
      Real.exp (C * q₁ ^ 2) := by
  rw [apply_dataHeisenbergRep_integralVacuum_of_card_eq_one W hn]
  exact hc.norm_le σ x

/-- *Vacuum scales in rank one*: for a signature of rank one, {lean}`c` is a vacuum scale for
{lean}`θ` if and only if $`c \ne 0` and the values
$`\theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac}^\circ)` of the integral vacuum are
algebraic integers whose conjugates have absolute value at most $`\exp (C \cdot q_1^2)`. -/
theorem isVacuumScale_iff_of_card_eq_one (hn : Fintype.card n = 1) :
    W.IsVacuumScale θ C q₁ c ↔ c ≠ 0 ∧
      (∀ x, IsIntegral ℤ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)))) ∧
      ∀ (σ : ℂ ≃+* ℂ) x,
        ‖σ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)))‖ ≤
          Real.exp (C * q₁ ^ 2) := by
  simp only [apply_dataHeisenbergRep_integralVacuum_of_card_eq_one W hn]
  exact ⟨fun hc ↦ ⟨hc.ne_zero, hc.isIntegral, hc.norm_le⟩, fun ⟨h₀, h₁, h₂⟩ ↦ ⟨h₀, h₁, h₂⟩⟩

/-! ### Product functionals and standard spaces of arbitrary rank -/

/-- If $`\theta(\varrho(y) \operatorname{vac})` factors as a product {lean}`∏ i, f i`, then
$`\theta(\varrho(y) \operatorname{vac}^\circ)` is {lean}`∏ i, c * f i`. -/
theorem apply_dataHeisenbergRep_integralVacuum_eq_prod
    {y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])} {f : n → ℂ}
    (hprod : θ (W.dataHeisenbergRep s y (W.dataVacuum s)) = ∏ i : n, f i) :
    θ (W.dataHeisenbergRep s y (W.integralVacuum c s)) = ∏ i : n, c * f i := by
  rw [apply_dataHeisenbergRep_integralVacuum, hprod, ← Finset.card_univ (α := n),
    ← Finset.prod_const, ← Finset.prod_mul_distrib]

section Product

variable {k : Type*} [Fintype k] [DecidableEq k] {s₁ : k → ℤˣ}
  {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ}

/-- If $`\theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac})` factors coordinatewise over a
functional {lean}`θ₁` with vacuum scale {lean}`c`, then
$`\theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac}^\circ)` is an algebraic integer. -/
theorem IsVacuumScale.isIntegral_integralVacuum_of_eq_prod (hc : W.IsVacuumScale θ₁ C q₁ c)
    {x : n → 𝔸ᶠ[E]}
    (hprod : θ (W.dataHeisenbergRep s (W.finVec x) (W.dataVacuum s)) =
      ∏ i : n, θ₁ (W.dataHeisenbergRep s₁ (W.finVec fun _ ↦ x i) (W.dataVacuum s₁))) :
    IsIntegral ℤ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s))) := by
  rw [apply_dataHeisenbergRep_integralVacuum_eq_prod hprod]
  exact IsIntegral.prod _ fun i _ ↦ hc.isIntegral _

/-- If $`\theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac})` factors coordinatewise over a
functional {lean}`θ₁` with vacuum scale {lean}`c`, then every conjugate of
$`\theta(\varrho(\operatorname{finVec}(x)) \operatorname{vac}^\circ)` has absolute value at most
$`\exp(C \cdot q_1^2)^{\#n}`. -/
theorem IsVacuumScale.norm_integralVacuum_le_of_eq_prod (hc : W.IsVacuumScale θ₁ C q₁ c)
    {x : n → 𝔸ᶠ[E]}
    (hprod : θ (W.dataHeisenbergRep s (W.finVec x) (W.dataVacuum s)) =
      ∏ i : n, θ₁ (W.dataHeisenbergRep s₁ (W.finVec fun _ ↦ x i) (W.dataVacuum s₁)))
    (σ : ℂ ≃+* ℂ) :
    ‖σ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)))‖ ≤
      Real.exp (C * q₁ ^ 2) ^ Fintype.card n := by
  rw [apply_dataHeisenbergRep_integralVacuum_eq_prod hprod, map_prod, norm_prod,
    ← Finset.card_univ (α := n), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hc.norm_le σ _

end Product

/-- *The integral vacuum on the standard space of rank $`\#n`*: for a vacuum scale {lean}`c` of a
rank-one theta functional {lean}`θ₁` of {lean}`FramedHermitianSpace.standard E k`
({lean}`Fintype.card k = 1`), there is a theta functional $`\theta` of
{lean}`FramedHermitianSpace.standard E n` for which the values of the integral vacuum
$`\operatorname{vac}^\circ = c^{\#n} \bullet \operatorname{vac}` at finite points factor as
$`\prod_i c \cdot \theta_1(\varrho(\operatorname{finVec}(x(i))) \operatorname{vac}_1)`, are
algebraic integers, have conjugates under all automorphisms of $`\mathbb{C}` bounded by
$`\exp(C \cdot q_1^2)^{\#n}`, and do not all vanish. -/
theorem IsVacuumScale.exists_isThetaFunctional_standard_integralVacuum
    {k : Type*} [Fintype k] [DecidableEq k] (hk : Fintype.card k = 1)
    {ν₁ : Measure (((k → InfiniteAdeleRing E) × (k → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E k).rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (1 : k → ℤˣ) →L[ℂ] ℂ}
    (hθ₁ : ReproducingModel.IsThetaFunctional
      (FramedHermitianSpace.standard E k).rationalVectors ν₁ θ₁)
    (hc : W.IsVacuumScale θ₁ C q₁ c)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E n).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] :
    ∃ θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ,
      ReproducingModel.IsThetaFunctional
        (FramedHermitianSpace.standard E n).rationalVectors ν θ ∧
      (∀ x : n → 𝔸ᶠ[E],
        θ (W.dataHeisenbergRep 1 (W.finVec x) (W.integralVacuum c 1)) =
          ∏ i : n, c * θ₁ (W.dataHeisenbergRep 1 (W.finVec fun _ ↦ x i) (W.dataVacuum 1))) ∧
      (∀ x : n → 𝔸ᶠ[E],
        IsIntegral ℤ (θ (W.dataHeisenbergRep 1 (W.finVec x) (W.integralVacuum c 1)))) ∧
      (∀ (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[E]),
        ‖σ (θ (W.dataHeisenbergRep 1 (W.finVec x) (W.integralVacuum c 1)))‖ ≤
          Real.exp (C * q₁ ^ 2) ^ Fintype.card n) ∧
      ∃ x : n → 𝔸ᶠ[E], θ (W.dataHeisenbergRep 1 (W.finVec x) (W.integralVacuum c 1)) ≠ 0 := by
  obtain ⟨θ, hθ, hprod⟩ :=
    W.exists_isThetaFunctional_standard_apply_dataHeisenbergRep_dataVacuum hk hθ₁ (ν := ν)
  have hfinVec (x : n → 𝔸ᶠ[E]) (i : n) :
      ((fun _ : k ↦ (W.finVec x).1 i), (fun _ : k ↦ (W.finVec x).2 i)) =
        W.finVec (fun _ : k ↦ x i) := by
    ext <;> simp [finVec_apply]
  have hfin (x : n → 𝔸ᶠ[E]) :
      θ (W.dataHeisenbergRep 1 (W.finVec x) (W.dataVacuum 1)) =
        ∏ i : n, θ₁ (W.dataHeisenbergRep 1 (W.finVec fun _ ↦ x i) (W.dataVacuum 1)) := by
    simpa only [hfinVec] using hprod (W.finVec x)
  exact ⟨θ, hθ,
    fun x ↦ apply_dataHeisenbergRep_integralVacuum_eq_prod (hfin x),
    fun x ↦ hc.isIntegral_integralVacuum_of_eq_prod (hfin x),
    fun σ x ↦ hc.norm_integralVacuum_le_of_eq_prod (hfin x) σ,
    exists_apply_dataHeisenbergRep_finVec_integralVacuum_ne_zero hc.ne_zero hθ⟩

end TauCeti.WeilData
