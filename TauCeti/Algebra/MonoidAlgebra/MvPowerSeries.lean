/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multivariable power series over a monoid algebra

For a commutative semiring $`R`, an $`R`-algebra $`A`, a monoid $`M` and a type of variables
$`\sigma`, the monoid algebra of $`M` over the power-series ring $`A[[\sigma]]` maps to the
power-series ring over the monoid algebra $`A[M]` by collecting, for each monomial exponent
{forward_lean}`(n : σ →₀ ℕ)`, the coefficients of $`X^n` of the monomial coefficients:

```
∑ₘ φₘ · m  ↦  ∑ₙ (∑ₘ (coeff n φₘ) · m) Xⁿ.
```

This is an $`R`-algebra homomorphism {forward}`MonoidAlgebra.toMvPowerSeries`, characterised by
{forward (full := MonoidAlgebra.coeff_coeff_toMvPowerSeries)}`coeff_coeff_toMvPowerSeries`: the
coefficient at $`m` of the coefficient of $`X^n` of the image is the coefficient of $`X^n` of the
coefficient at $`m` of the argument. It is always injective, and for a finite monoid $`M` it is an
isomorphism {forward}`MonoidAlgebra.mvPowerSeriesAlgEquiv`. The one-variable maps
{name (scope := "TauCeti.Algebra.MonoidAlgebra.PowerSeries")}`MonoidAlgebra.toPowerSeries` and
{name (scope := "TauCeti.Algebra.MonoidAlgebra.PowerSeries")}`MonoidAlgebra.powerSeriesAlgEquiv` are
the case {forward_lean}`σ = Unit`.

The finite case writes the ring $`\mathbb{Z}_p[[X_0, X_1]][C]` attached to a finite group $`C` as
the power-series ring $`\mathbb{Z}_p[C][[X_0, X_1]]` over the group ring $`\mathbb{Z}_p[C]`; this is
how the completed group algebra of a product $`C \times \mathbb{Z}_p^2` becomes a two-variable
power-series ring over $`\mathbb{Z}_p[C]`.

## Main declarations

* {forward}`MonoidAlgebra.toMvPowerSeries` (with arguments $`R`, $`A`, $`M`, $`\sigma`): the
  $`R`-algebra homomorphism from $`A[[\sigma]][M]` to $`A[M][[\sigma]]`, with
  {forward (full := MonoidAlgebra.coeff_coeff_toMvPowerSeries)}`coeff_coeff_toMvPowerSeries` and
  {forward (full := MonoidAlgebra.toMvPowerSeries_injective)}`toMvPowerSeries_injective`.
* {forward}`MonoidAlgebra.mvPowerSeriesAlgEquiv` (with arguments $`R`, $`A`, $`M`, $`\sigma`):
  the isomorphism of $`R`-algebras between $`A[[\sigma]][M]` and $`A[M][[\sigma]]` for finite
  $`M`.
-/

public section

namespace MonoidAlgebra

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (M : Type*) [Monoid M] (σ : Type*)

/-- The power series {lean}`(φ : MvPowerSeries σ A)` with its coefficients placed at $`1 \in M`
commutes with every monomial {lean}`single m 1` read as a constant power series. -/
private theorem commute_mapAlgHom_singleOneAlgHom_C_single (φ : MvPowerSeries σ A) (m : M) :
    Commute (MvPowerSeries.mapAlgHom (σ := σ) (singleOneAlgHom : A →ₐ[R] MonoidAlgebra A M) φ)
      (MvPowerSeries.C (single m (1 : A))) := by
  ext n : 1
  simp [MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_C_mul]

/-- The {lean}`R`-algebra homomorphism from $`A[[\sigma]][M]` to
$`A[M][[\sigma]]` collecting the coefficients of $`X^n`: the coefficient at $`m`
of the coefficient of $`X^n` of the image of $`x` is the coefficient of $`X^n` of the coefficient at
$`m` of $`x` ({forward}`coeff_coeff_toMvPowerSeries`). It is injective, and bijective for finite
{lean}`M` ({forward}`mvPowerSeriesAlgEquiv`). -/
noncomputable def toMvPowerSeries :
    MonoidAlgebra (MvPowerSeries σ A) M →ₐ[R] MvPowerSeries σ (MonoidAlgebra A M) :=
  liftNCAlgHom (MvPowerSeries.mapAlgHom (σ := σ) (singleOneAlgHom : A →ₐ[R] MonoidAlgebra A M))
    ((MvPowerSeries.C : MonoidAlgebra A M →+* MvPowerSeries σ (MonoidAlgebra A M)).toMonoidHom.comp
      (of A M))
    (commute_mapAlgHom_singleOneAlgHom_C_single R A M σ)

/-- On the monomial $`\varphi \cdot m`, the map to power series over $`A[M]` is the power series
{lean}`φ` with coefficients placed at $`1` (along {name}`singleOneRingHom`), times the constant
{lean}`m`. -/
theorem toMvPowerSeries_single (m : M) (φ : MvPowerSeries σ A) :
    toMvPowerSeries R A M σ (single m φ) =
      MvPowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ *
        MvPowerSeries.C (single m (1 : A)) := by
  ext n m'
  simp [toMvPowerSeries, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_mul_C]

/-- The characteristic property of {name}`toMvPowerSeries`: the coefficient at {lean}`m` of the
coefficient of $`X^n` of the image is the coefficient of $`X^n` of the coefficient at {lean}`m`. -/
@[simp]
theorem coeff_coeff_toMvPowerSeries (x : MonoidAlgebra (MvPowerSeries σ A) M) (n : σ →₀ ℕ)
    (m : M) :
    (MvPowerSeries.coeff n (toMvPowerSeries R A M σ x)).coeff m =
      MvPowerSeries.coeff n (x.coeff m) := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m' φ =>
    by_cases h : m' = m <;>
      simp [h, toMvPowerSeries_single, MvPowerSeries.coeff_mul_C, single_mul_single, coeff_single]

/-- The map to power series over $`A[M]` sends the constant monomial $`a \cdot m` to the constant
power series $`a \cdot m`. -/
@[simp]
theorem toMvPowerSeries_single_C (m : M) (a : A) :
    toMvPowerSeries R A M σ (single m (MvPowerSeries.C a)) = MvPowerSeries.C (single m a) := by
  simp [toMvPowerSeries_single, ← map_mul, single_mul_single]

/-- The map to power series over $`A[M]` sends the variable
{lean}`(MvPowerSeries.X s : MvPowerSeries σ A)`, placed at $`1 \in M`, to
{lean}`(MvPowerSeries.X s : MvPowerSeries σ A)`.
-/
@[simp]
theorem toMvPowerSeries_single_one_X (s : σ) :
    toMvPowerSeries R A M σ (single 1 (MvPowerSeries.X s)) = MvPowerSeries.X s := by
  simp [toMvPowerSeries_single, ← one_def]

/-- The map to power series over $`A[M]` sends the power series {lean}`φ`, placed at $`1 \in M`, to
{lean}`φ` with its coefficients read in $`A[M]` along {name}`singleOneRingHom`. -/
theorem toMvPowerSeries_single_one (φ : MvPowerSeries σ A) :
    toMvPowerSeries R A M σ (single 1 φ) =
      MvPowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ := by
  rw [toMvPowerSeries_single, ← one_def, map_one, mul_one]

/-- The map {lean}`toMvPowerSeries R A M σ` is injective, for every monoid {lean}`M`: it determines
all the coefficients of its argument ({name}`coeff_coeff_toMvPowerSeries`). -/
theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries R A M σ) :=
  fun x y h ↦ by
    ext m n
    rw [← coeff_coeff_toMvPowerSeries R A M σ x, ← coeff_coeff_toMvPowerSeries R A M σ y, h]

/-- The power series over {lean}`A` of the coefficients at {lean}`m` of a power series over $`A[M]`.
-/
private noncomputable def coeffSeries (ψ : MvPowerSeries σ (MonoidAlgebra A M)) (m : M) :
    MvPowerSeries σ A :=
  fun n ↦ (MvPowerSeries.coeff n ψ).coeff m

private theorem coeff_coeffSeries (ψ : MvPowerSeries σ (MonoidAlgebra A M)) (m : M)
    (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (coeffSeries A M σ ψ m) = (MvPowerSeries.coeff n ψ).coeff m :=
  (rfl)

/-- The map {lean}`toMvPowerSeries R A M σ` is surjective when {lean}`M` is finite: a power series
over $`A[M]` is the image of the monoid algebra element whose coefficient at $`m` is the power
series of the coefficients at $`m`, which is finitely supported in $`m` because {lean}`M` is finite.
-/
theorem toMvPowerSeries_surjective [Finite M] :
    Function.Surjective (toMvPowerSeries R A M σ) :=
  fun ψ ↦ ⟨ofCoeff (Finsupp.equivFunOnFinite.symm (coeffSeries A M σ ψ)),
    MvPowerSeries.ext fun n ↦ MonoidAlgebra.coeff_injective (Finsupp.ext fun m ↦ by
      simp [coeff_coeffSeries])⟩

/-- *Multivariable power series over the monoid algebra of a finite monoid.* For a finite monoid
{lean}`M`, the monoid algebra of {lean}`M` over $`A[[\sigma]]` is the power-series ring in the
variables {lean}`σ` over the monoid algebra $`A[M]`, by collecting the coefficients of $`X^n`
({name}`toMvPowerSeries`). -/
noncomputable def mvPowerSeriesAlgEquiv [Finite M] :
    MonoidAlgebra (MvPowerSeries σ A) M ≃ₐ[R] MvPowerSeries σ (MonoidAlgebra A M) :=
  AlgEquiv.ofBijective (toMvPowerSeries R A M σ)
    ⟨toMvPowerSeries_injective R A M σ, toMvPowerSeries_surjective R A M σ⟩

variable [Finite M]

@[simp]
theorem coe_mvPowerSeriesAlgEquiv :
    ⇑(mvPowerSeriesAlgEquiv R A M σ) = toMvPowerSeries R A M σ :=
  (rfl)

/-- The inverse of {name}`mvPowerSeriesAlgEquiv` reads the coefficients back: the coefficient of
$`X^n` of the coefficient at {lean}`m` of the inverse image of {lean}`ψ` is the coefficient at
{lean}`m` of the coefficient of $`X^n` of {lean}`ψ`. -/
@[simp]
theorem coeff_coeff_mvPowerSeriesAlgEquiv_symm (ψ : MvPowerSeries σ (MonoidAlgebra A M)) (m : M)
    (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (((mvPowerSeriesAlgEquiv R A M σ).symm ψ).coeff m) =
      (MvPowerSeries.coeff n ψ).coeff m := by
  rw [← coeff_coeff_toMvPowerSeries R A M σ, ← coe_mvPowerSeriesAlgEquiv,
    AlgEquiv.apply_symm_apply]

/-- The inverse of {name}`mvPowerSeriesAlgEquiv` sends the constant power series $`a \cdot m` to the
constant monomial $`a \cdot m`. -/
@[simp]
theorem mvPowerSeriesAlgEquiv_symm_C_single (m : M) (a : A) :
    (mvPowerSeriesAlgEquiv R A M σ).symm (MvPowerSeries.C (single m a)) =
      single m (MvPowerSeries.C a) :=
  (mvPowerSeriesAlgEquiv R A M σ).symm_apply_eq.mpr (toMvPowerSeries_single_C R A M σ m a).symm

/-- The inverse of {name}`mvPowerSeriesAlgEquiv` sends the variable
{lean}`(MvPowerSeries.X s : MvPowerSeries σ A)` to {lean}`(MvPowerSeries.X s : MvPowerSeries σ A)`,
placed at $`1 \in M`. -/
@[simp]
theorem mvPowerSeriesAlgEquiv_symm_X (s : σ) :
    (mvPowerSeriesAlgEquiv R A M σ).symm (MvPowerSeries.X s) = single 1 (MvPowerSeries.X s) :=
  (mvPowerSeriesAlgEquiv R A M σ).symm_apply_eq.mpr (toMvPowerSeries_single_one_X R A M σ s).symm

/-- The inverse of {name}`mvPowerSeriesAlgEquiv` sends a power series {lean}`φ` with coefficients in
{lean}`A`, read in {lean}`MvPowerSeries σ (MonoidAlgebra A M)` along {name}`singleOneRingHom`, to
{lean}`φ` placed at $`1 \in M`. -/
@[simp]
theorem mvPowerSeriesAlgEquiv_symm_map_singleOneRingHom (φ : MvPowerSeries σ A) :
    (mvPowerSeriesAlgEquiv R A M σ).symm
        (MvPowerSeries.map (singleOneRingHom : A →+* MonoidAlgebra A M) φ) =
      single 1 φ :=
  (mvPowerSeriesAlgEquiv R A M σ).symm_apply_eq.mpr (toMvPowerSeries_single_one R A M σ φ).symm

end MonoidAlgebra
