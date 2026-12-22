/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.MonoidAlgebra.MvPowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series over a monoid algebra

For a commutative semiring $`R`, an $`R`-algebra $`A` and a monoid $`M`, the monoid algebra of $`M`
over the power-series ring $`A[\![X]\!]` maps to the power-series ring over the monoid algebra
$`A[M]` by collecting, for each $`n`, the coefficients of $`X^n` of the monomial coefficients:

```
∑ₘ φₘ · m  ↦  ∑ₙ (∑ₘ (coeff n φₘ) · m) Xⁿ.
```

This is an $`R`-algebra homomorphism {forward}`MonoidAlgebra.toPowerSeries`, characterised by
{forward (full := MonoidAlgebra.coeff_coeff_toPowerSeries)}`coeff_coeff_toPowerSeries`: the
coefficient at $`m` of the coefficient of $`X^n` of the image is the coefficient of $`X^n` of the
coefficient at $`m` of the argument. It is always injective, and for a finite monoid $`M` it is an
isomorphism {forward}`MonoidAlgebra.powerSeriesAlgEquiv`. For an infinite $`M` and a nontrivial $`A`
it is not surjective: a power series whose coefficients are supported on infinitely many elements of
$`M` altogether is not in the image, since an element of $`A[\![X]\!][M]` involves only finitely
many elements of $`M`.

Since $`A[\![X]\!]` is the power-series ring $`A[\![\operatorname{Unit}]\!]` in one variable, both
maps are the case {forward_lean}`σ = Unit` of {name}`MonoidAlgebra.toMvPowerSeries` and
{name}`MonoidAlgebra.mvPowerSeriesAlgEquiv`, and their basic properties are read off from the
multivariable ones.

The finite case writes the ring $`\mathbb{Z}_p[\![X]\!][C]` attached to a finite group $`C` as the
power-series ring $`\mathbb{Z}_p[C][\![X]\!]` over the group ring $`\mathbb{Z}_p[C]`; this is how
the completed group algebra of a product $`C \times \mathbb{Z}_p` becomes a power-series ring over
$`\mathbb{Z}_p[C]`.

## Main declarations

* {forward}`MonoidAlgebra.toPowerSeries` applied to $`R`, $`A` and $`M`: the $`R`-algebra
  homomorphism from $`A[\![X]\!][M]` to $`A[M][\![X]\!]`, with
  {forward (full := MonoidAlgebra.coeff_coeff_toPowerSeries)}`coeff_coeff_toPowerSeries` and
  {forward (full := MonoidAlgebra.toPowerSeries_injective)}`toPowerSeries_injective`.
* {forward}`MonoidAlgebra.powerSeriesAlgEquiv` applied to $`R`, $`A` and $`M`: the isomorphism of
  $`R`-algebras between $`A[\![X]\!][M]` and $`A[M][\![X]\!]` for finite $`M`.
* {forward}`MonoidAlgebra.map_singleOneRingHom_dvd_toPowerSeries_iff`: a power series with
  coefficients in $`A` divides the image of $`x \in A[\![X]\!][M]` exactly when it divides, in
  $`A[\![X]\!]`, the coefficient of $`x` at every $`m \in M`;
  {forward}`MonoidAlgebra.map_singleOneRingHom_dvd_iff` is the finite-$`M` form for an arbitrary
  $`\psi \in A[M][\![X]\!]`.
-/

public section

namespace MonoidAlgebra

open PowerSeries

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (M : Type*) [Monoid M]

/-- The {lean}`R`-algebra homomorphism {lean}`A⟦X⟧[M] →ₐ[R] A[M]⟦X⟧` collecting the coefficients of
$`X^n`: the coefficient at $`m` of the coefficient of $`X^n` of the image of $`x` is the coefficient
of $`X^n` of the coefficient at $`m` of $`x` ({forward}`coeff_coeff_toPowerSeries`). It is
injective, and bijective for finite {lean}`M` ({forward}`powerSeriesAlgEquiv`). It is the
one-variable case {lean}`toMvPowerSeries R A M Unit`. -/
noncomputable def toPowerSeries :
    MonoidAlgebra (PowerSeries A) M →ₐ[R] PowerSeries (MonoidAlgebra A M) :=
  toMvPowerSeries R A M Unit

/-- On the monomial $`\varphi \cdot m`, the map to power series over $`A[M]` is the power series
{lean}`φ` with coefficients placed at $`1` (along {name}`singleOneRingHom`), times the constant
{lean}`m`. -/
theorem toPowerSeries_single (m : M) (φ : PowerSeries A) :
    toPowerSeries R A M (single m φ) =
      PowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ *
        PowerSeries.C (single m (1 : A)) := by
  -- `PowerSeries.map f` is by definition `MvPowerSeries.map f`; Mathlib has no lemma stating it.
  rw [toPowerSeries, PowerSeries.C_apply]
  exact toMvPowerSeries_single R A M Unit m φ

/-- The characteristic property of {name}`toPowerSeries`: the coefficient at {lean}`m` of the
coefficient of $`X^n` of the image is the coefficient of $`X^n` of the coefficient at {lean}`m`. -/
@[simp]
theorem coeff_coeff_toPowerSeries (x : MonoidAlgebra (PowerSeries A) M) (n : ℕ) (m : M) :
    (PowerSeries.coeff n (toPowerSeries R A M x)).coeff m = PowerSeries.coeff n (x.coeff m) := by
  simpa only [PowerSeries.coeff_coeToMvPowerSeries, toPowerSeries] using
    coeff_coeff_toMvPowerSeries R A M Unit x (Finsupp.single () n) m

/-- The map to power series over $`A[M]` sends the constant monomial $`a \cdot m` to the constant
power series $`a \cdot m`. -/
@[simp]
theorem toPowerSeries_single_C (m : M) (a : A) :
    toPowerSeries R A M (single m (PowerSeries.C a)) = PowerSeries.C (single m a) := by
  rw [toPowerSeries, PowerSeries.C_apply, PowerSeries.C_apply]
  exact toMvPowerSeries_single_C R A M Unit m a

/-- The map to power series over $`A[M]` sends {name}`X`, placed at $`1 \in M`, to {name}`X`. -/
@[simp]
theorem toPowerSeries_single_one_X :
    toPowerSeries R A M (single 1 PowerSeries.X) = PowerSeries.X := by
  rw [toPowerSeries, PowerSeries.X_apply, PowerSeries.X_apply]
  exact toMvPowerSeries_single_one_X R A M Unit ()

/-- The map to power series over $`A[M]` sends the power series {lean}`φ`, placed at $`1 \in M`, to
{lean}`φ` with its coefficients read in $`A[M]` along {name}`singleOneRingHom`. -/
theorem toPowerSeries_single_one (φ : PowerSeries A) :
    toPowerSeries R A M (single 1 φ) =
      PowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ := by
  rw [toPowerSeries_single, ← one_def, map_one, mul_one]

/-- The map {lean}`A⟦X⟧[M] → A[M]⟦X⟧` is injective, for every monoid {lean}`M`: it determines all
the coefficients of its argument ({name}`coeff_coeff_toPowerSeries`). -/
theorem toPowerSeries_injective : Function.Injective (toPowerSeries R A M) :=
  toMvPowerSeries_injective R A M Unit

/-- *Divisibility by a power series with coefficients in {lean}`A`.* For {lean}`φ` in {lean}`A⟦X⟧`
and $`x \in A[\![X]\!][M]`, with {lean}`M` any monoid, {lean}`φ` read in {lean}`A[M]⟦X⟧` divides the
image of {lean}`x` exactly when {lean}`φ` divides, in {lean}`A⟦X⟧`, the coefficient of {lean}`x` at
every $`m \in M`. -/
theorem map_singleOneRingHom_dvd_toPowerSeries_iff (φ : PowerSeries A)
    (x : MonoidAlgebra (PowerSeries A) M) :
    PowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ ∣ toPowerSeries R A M x ↔
      ∀ m, φ ∣ x.coeff m := by
  constructor
  · -- The coefficient at `m` of `φ * ψ` is `φ` times the series of the coefficients of `ψ` at `m`.
    rintro ⟨ψ, hψ⟩ m
    refine ⟨PowerSeries.mk fun j ↦ (PowerSeries.coeff j ψ).coeff m, PowerSeries.ext fun n ↦ ?_⟩
    rw [← coeff_coeff_toPowerSeries R A M, hψ]
    simp [PowerSeries.coeff_mul, coeff_single_one_mul]
  · -- `x` is the sum of its monomials `single m (x.coeff m)`, each a multiple of `single 1 φ`.
    intro h
    rw [← toPowerSeries_single_one R A M]
    refine map_dvd _ ?_
    rw [← sum_coeff_single x]
    refine Finset.dvd_sum fun m _ ↦ ?_
    obtain ⟨q, hq⟩ := h m
    exact ⟨single m q, by rw [hq, single_mul_single, one_mul]⟩

/-- The map {lean}`A⟦X⟧[M] → A[M]⟦X⟧` is surjective when {lean}`M` is finite: a power series over
$`A[M]` is the image of the monoid algebra element whose coefficient at $`m` is the power series of
the coefficients at $`m`, which is finitely supported in $`m` because {lean}`M` is finite. -/
theorem toPowerSeries_surjective [Finite M] : Function.Surjective (toPowerSeries R A M) :=
  toMvPowerSeries_surjective R A M Unit

/-- *Power series over the monoid algebra of a finite monoid.* For a finite monoid {lean}`M`, the
monoid algebra of {lean}`M` over {lean}`A⟦X⟧` is the power-series ring over the monoid algebra
$`A[M]`, by collecting the coefficients of $`X^n` ({name}`toPowerSeries`). It is the one-variable
case {lean}`mvPowerSeriesAlgEquiv R A M Unit`. -/
noncomputable def powerSeriesAlgEquiv [Finite M] :
    MonoidAlgebra (PowerSeries A) M ≃ₐ[R] PowerSeries (MonoidAlgebra A M) :=
  mvPowerSeriesAlgEquiv R A M Unit

variable [Finite M]

/-- The isomorphism {lean}`A⟦X⟧[M] ≃ₐ[R] A[M]⟦X⟧` is the case {forward_lean}`σ = Unit` of the
multivariable one. -/
theorem powerSeriesAlgEquiv_def :
    powerSeriesAlgEquiv R A M = mvPowerSeriesAlgEquiv R A M Unit :=
  (rfl)

@[simp]
theorem coe_powerSeriesAlgEquiv : ⇑(powerSeriesAlgEquiv R A M) = toPowerSeries R A M :=
  coe_mvPowerSeriesAlgEquiv R A M Unit

/-- The inverse of {name}`powerSeriesAlgEquiv` reads the coefficients back: the coefficient of
$`X^n` of the coefficient at {lean}`m` of the inverse image of {lean}`ψ` is the coefficient at
{lean}`m` of the coefficient of $`X^n` of {lean}`ψ`. -/
@[simp]
theorem coeff_coeff_powerSeriesAlgEquiv_symm (ψ : PowerSeries (MonoidAlgebra A M)) (m : M)
    (n : ℕ) :
    PowerSeries.coeff n (((powerSeriesAlgEquiv R A M).symm ψ).coeff m) =
      (PowerSeries.coeff n ψ).coeff m := by
  simpa only [PowerSeries.coeff_coeToMvPowerSeries, powerSeriesAlgEquiv_def] using
    coeff_coeff_mvPowerSeriesAlgEquiv_symm R A M Unit ψ m (Finsupp.single () n)

/-- The inverse of {name}`powerSeriesAlgEquiv` sends the constant power series $`a \cdot m` to the
constant monomial $`a \cdot m`. -/
@[simp]
theorem powerSeriesAlgEquiv_symm_C_single (m : M) (a : A) :
    (powerSeriesAlgEquiv R A M).symm (PowerSeries.C (single m a)) = single m (PowerSeries.C a) := by
  rw [AlgEquiv.symm_apply_eq, coe_powerSeriesAlgEquiv, toPowerSeries_single_C]

/-- The inverse of {name}`powerSeriesAlgEquiv` sends {name}`X` to {name}`X`, placed at $`1 \in M`.
-/
@[simp]
theorem powerSeriesAlgEquiv_symm_X :
    (powerSeriesAlgEquiv R A M).symm PowerSeries.X = single 1 PowerSeries.X := by
  rw [AlgEquiv.symm_apply_eq, coe_powerSeriesAlgEquiv, toPowerSeries_single_one_X]

/-- For {lean}`φ` in {lean}`A⟦X⟧` and $`\psi \in A[M][\![X]\!]`, with {lean}`M` finite, {lean}`φ`
read in {lean}`A[M]⟦X⟧` divides {lean}`ψ` exactly when it divides, in {lean}`A⟦X⟧`, the coefficient
at every $`m \in M` of the element of {lean}`A⟦X⟧[M]` corresponding to {lean}`ψ`: the multiples of
{lean}`φ` are the elements all of whose {lean}`M`-coefficients are multiples of {lean}`φ`. This is
{name}`map_singleOneRingHom_dvd_toPowerSeries_iff` read through {name}`powerSeriesAlgEquiv`. -/
theorem map_singleOneRingHom_dvd_iff (φ : PowerSeries A) (ψ : PowerSeries (MonoidAlgebra A M)) :
    PowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ ∣ ψ ↔
      ∀ m, φ ∣ ((powerSeriesAlgEquiv R A M).symm ψ).coeff m := by
  rw [← map_singleOneRingHom_dvd_toPowerSeries_iff R, ← coe_powerSeriesAlgEquiv,
    AlgEquiv.apply_symm_apply]

end MonoidAlgebra
