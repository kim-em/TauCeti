/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite free base change of multivariate power series

For an $`R`-algebra $`S`, extending the coefficients of a power series along {name}`algebraMap` from
$`R` to $`S` and multiplying by scalars of $`S` gives the canonical $`S`-algebra homomorphism
{forward}`MvPowerSeries.baseChange` from $`S \otimes_R R[\![\sigma]\!]` to $`S[\![\sigma]\!]`,
$`s \otimes f \mapsto s \cdot \operatorname{map}(\operatorname{algebraMap}(R, S), f)`.

A power series has infinitely many coefficients, so in general this map is not surjective: for
$`R = \mathbb{Z}` and $`S = \mathbb{Q}`, the coefficients of the series $`\sum_n X^n / n!` have
unbounded denominators, so it is not a finite sum of rational multiples of series with integer
coefficients. When $`S` is finite and free as an $`R`-module, however, a finite $`R`-basis $`(b_i)`
of $`S` splits each coefficient of a series over $`S` into finitely many coordinates in $`R`, one
series over $`R` for each basis vector, and reassembling these inverts
{forward}`MvPowerSeries.baseChange`. So {forward}`MvPowerSeries.baseChangeEquiv`, from
$`S \otimes_R R[\![\sigma]\!]` to $`S[\![\sigma]\!]`, is an isomorphism of $`S`-algebras, for any
set $`\sigma` of variables.

As a linear map, {forward}`MvPowerSeries.baseChange` is Mathlib's
{name}`TensorProduct.piScalarRightHom` at the index type {forward_lean}`σ →₀ ℕ` of the monomials
({forward}`MvPowerSeries.toLinearMap_baseChange`), so its bijectivity is the case $`N = S`,
{forward_lean}`ι = (σ →₀ ℕ)` of {name}`TensorProduct.piScalarRightHom_bijective`.

This is the step that carries a power-series description of an algebra over $`R`, such as the
coordinate $`\mathbb{Z}_p[\![X_0, X_1]\!] \cong \mathbb{Z}_p[\![\mathbb{Z}_p^2]\!]` of the
two-variable Iwasawa algebra, to coefficients in the ring of integers of a finite extension of
$`\mathbb{Q}_p`, which is finite and free over $`\mathbb{Z}_p`.

## Main definitions

* {forward}`MvPowerSeries.baseChange`: the canonical $`S`-algebra homomorphism
  from $`S \otimes_R R[\![\sigma]\!]` to $`S[\![\sigma]\!]`.
* {forward}`MvPowerSeries.baseChangeEquiv`: the $`S`-algebra isomorphism from
  $`S \otimes_R R[\![\sigma]\!]` to $`S[\![\sigma]\!]` when $`S` is finite and free over $`R`.
* {forward}`MvPowerSeries.mapLinearMap`: an $`R`-linear map $`g` applied to every coefficient.

## Main results

* {forward}`MvPowerSeries.toLinearMap_baseChange`: {forward}`MvPowerSeries.baseChange` is
  {name}`TensorProduct.piScalarRightHom`.
* {forward}`MvPowerSeries.baseChange_bijective`: {forward}`MvPowerSeries.baseChange` is bijective
  when $`S` is finite and free over $`R`.
* {forward}`MvPowerSeries.baseChangeEquiv_symm_apply`: the inverse, along a finite basis of $`S`.
* {forward}`MvPowerSeries.baseChangeEquiv_symm_map` and
  {forward}`MvPowerSeries.baseChangeEquiv_symm_X`: the inverse sends a series with coefficients from
  $`R` to $`1 \otimes` that series.
-/

public noncomputable section

open scoped TensorProduct

namespace MvPowerSeries

variable (σ : Type*) (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]

/-- *Scalar extension of power series.* The canonical {lean}`S`-algebra homomorphism from
$`S \otimes_R R[\![\sigma]\!]` to $`S[\![\sigma]\!]` sending $`s \otimes f` to
$`s \cdot \operatorname{map}(\operatorname{algebraMap}(R, S), f)`. -/
def baseChange : S ⊗[R] MvPowerSeries σ R →ₐ[S] MvPowerSeries σ S :=
  Algebra.TensorProduct.lift (Algebra.ofId S (MvPowerSeries σ S))
    (mapAlgHom (Algebra.ofId R S)) fun _ _ ↦ Commute.all _ _

variable {σ R S}

/-- {lean}`baseChange σ R S` sends a pure tensor $`s \otimes f` to
{lean}`s • map (algebraMap R S) f`. -/
@[simp]
theorem baseChange_tmul (s : S) (f : MvPowerSeries σ R) :
    baseChange σ R S (s ⊗ₜ[R] f) = s • map (algebraMap R S) f := by
  rw [baseChange, Algebra.TensorProduct.lift_tmul, Algebra.smul_def, Algebra.ofId_apply,
    mapAlgHom_apply]
  simp

/-- The coefficients of {lean}`baseChange σ R S (s ⊗ₜ f)` are those of {lean}`f`, mapped to
{lean}`S` and multiplied by {lean}`s`. -/
theorem coeff_baseChange_tmul (s : S) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (baseChange σ R S (s ⊗ₜ[R] f)) = s * algebraMap R S (coeff n f) := by
  rw [baseChange_tmul, coeff_smul, coeff_map]

/-- As an {lean}`S`-linear map, {lean}`baseChange σ R S` is Mathlib's
{name}`TensorProduct.piScalarRightHom` at the index type {lean}`σ →₀ ℕ` of the monomials,
$`s \otimes f \mapsto (f(n) \cdot s)_n`. -/
theorem toLinearMap_baseChange :
    (baseChange σ R S).toLinearMap = TensorProduct.piScalarRightHom R S S (σ →₀ ℕ) :=
  TensorProduct.AlgebraTensorModule.ext fun s f ↦ ext fun n ↦ by
    -- `piScalarRightHom_tmul` is stated on functions `(σ →₀ ℕ) → R`; `MvPowerSeries` is a plain
    -- `def` for that type, so it is applied in term mode, at the coefficient `n`.
    rw [AlgHom.toLinearMap_apply, coeff_baseChange_tmul, mul_comm, ← Algebra.smul_def]
    exact (congrFun (TensorProduct.piScalarRightHom_tmul R S S (σ →₀ ℕ) s f) n).symm

variable (σ) in
/-- Applying an {lean}`R`-linear map {lean}`g : A →ₗ[R] B` to every coefficient, as an
{lean}`R`-linear map {lean}`MvPowerSeries σ A →ₗ[R] MvPowerSeries σ B`. It is Mathlib's
{lean}`LinearMap.compLeft g (σ →₀ ℕ)` with domain and codomain ascribed as power series:
{lean}`MvPowerSeries σ A` is a plain {lit}`def` for {lean}`(σ →₀ ℕ) → A`, so
{name (full := LinearMap.compLeft)}`compLeft` itself does not apply to a series at the transparency
{tactic}`rw` and {tactic}`simp` work at. -/
def mapLinearMap {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (g : A →ₗ[R] B) : MvPowerSeries σ A →ₗ[R] MvPowerSeries σ B :=
  LinearMap.compLeft g (σ →₀ ℕ)

/-- The coefficients of {lean}`mapLinearMap σ g F` are the images under {lean}`g` of those of
{lean}`F`. -/
@[simp]
theorem coeff_mapLinearMap {A B : Type*} [Semiring A] [Module R A] [Semiring B] [Module R B]
    (g : A →ₗ[R] B) (F : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    coeff n (mapLinearMap σ g F) = g (coeff n F) :=
  (rfl)

section FiniteFree

variable (σ R S) [Module.Free R S] [Module.Finite R S]

/-- *Finite free base change of power series.* When {lean}`S` is finite and free over {lean}`R`,
{lean}`(baseChange σ R S : S ⊗[R] MvPowerSeries σ R →ₐ[S] MvPowerSeries σ S)` is bijective. -/
theorem baseChange_bijective : Function.Bijective (baseChange σ R S) := by
  rw [← AlgHom.coe_toLinearMap, toLinearMap_baseChange]
  exact TensorProduct.piScalarRightHom_bijective R S S (σ →₀ ℕ)

/-- *Finite free base-change equivalence for power series.* When {lean}`S` is finite and free as an
{lean}`R`-module, {lean}`S ⊗[R] MvPowerSeries σ R` is canonically isomorphic as an {lean}`S`-algebra
to {lean}`MvPowerSeries σ S`. -/
def baseChangeEquiv : S ⊗[R] MvPowerSeries σ R ≃ₐ[S] MvPowerSeries σ S :=
  AlgEquiv.ofBijective (baseChange σ R S) (baseChange_bijective σ R S)

variable {σ R S}

/-- The forward map of {lean}`baseChangeEquiv σ R S` is {lean}`baseChange σ R S`. -/
@[simp]
theorem coe_baseChangeEquiv : ⇑(baseChangeEquiv σ R S) = baseChange σ R S :=
  (rfl)

/-- {lean}`baseChangeEquiv σ R S` sends $`s \otimes f` to {lean}`s • map (algebraMap R S) f`. -/
theorem baseChangeEquiv_tmul (s : S) (f : MvPowerSeries σ R) :
    baseChangeEquiv σ R S (s ⊗ₜ[R] f) = s • map (algebraMap R S) f := by
  simp

/-- {lean}`(baseChangeEquiv σ R S).symm` sends a series with coefficients mapped from {lean}`R` to
$`1 \otimes` that series. -/
@[simp]
theorem baseChangeEquiv_symm_map (f : MvPowerSeries σ R) :
    (baseChangeEquiv σ R S).symm (map (algebraMap R S) f) = 1 ⊗ₜ[R] f := by
  rw [AlgEquiv.symm_apply_eq, baseChangeEquiv_tmul, one_smul]

/-- {lean}`(baseChangeEquiv σ R S).symm` sends the variable {lean}`(X i : MvPowerSeries σ S)` to
{lean}`(1 : S) ⊗ₜ[R] (X i : MvPowerSeries σ R)`. -/
@[simp]
theorem baseChangeEquiv_symm_X (i : σ) :
    (baseChangeEquiv σ R S).symm (X i) = 1 ⊗ₜ[R] X i := by
  rw [← map_X (algebraMap R S) i, baseChangeEquiv_symm_map]

/-- *The inverse of the finite free base change.* Along a finite {lean}`R`-basis {lean}`b` of
{lean}`S`, {lean}`(baseChangeEquiv σ R S).symm` sends a series {lean}`F` over {lean}`S` to
$`\sum_i b(i) \otimes F_i`, where $`F_i` is the series of $`i`-th coordinates of the coefficients of
{lean}`F` ({name}`MvPowerSeries.mapLinearMap`). -/
theorem baseChangeEquiv_symm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (F : MvPowerSeries σ S) :
    (baseChangeEquiv σ R S).symm F =
      ∑ i, b i ⊗ₜ[R] mapLinearMap σ (b.coord i) F := by
  rw [AlgEquiv.symm_apply_eq, coe_baseChangeEquiv, ← AlgHom.coe_toLinearMap,
    toLinearMap_baseChange]
  exact (TensorProduct.piScalarRightHom_sum_tmul_compLeft_coord b F).symm

end FiniteFree

end MvPowerSeries
