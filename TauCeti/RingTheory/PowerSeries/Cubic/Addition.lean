/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Subst.Subring
public import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Cubic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The addition formula on the normalized cubic

Let $`x, y` be power series without constant term on the cubic $`y^2 + axy = x^3 + x`, with
$`y' = 1 + 3x^2 - ay`: a parametrisation of the cubic near its point $`(0, 0)` in which the
invariant differential is $`dz`. Then $`x' = 2y + ax` as well, and the parametrisation turns the
addition $`z_0 + z_1` of parameters into *Euler's addition formula*: $`y(z_0 + z_1)` is a polynomial
in $`a`, $`x(z_0)`, $`y(z_0)`, $`x(z_1)`, $`y(z_1)` and $`1 / (1 - x(z_0) x(z_1))`. The coefficient
ring only needs to be free of additive torsion.

Since $`x` is a series in $`y` over any ring containing $`a`
({name}`RingHom.exists_map_subst_eq_of_cubic_series`), the group law is integral in $`y`:
$`y(z_0 + z_1)` is a series in $`y(z_0)` and $`y(z_1)` with coefficients in that ring, although $`y`
itself need not have integral coefficients. This is meant for the Taylor series of the coordinates
of a CM lattice translated to a point of order two and read in $`\mathbb{C}_p`, which satisfy the
cubic and the differential equation with $`a` integral: for them it says that the group law is
integral in the formal parameter $`y`, over the ring of integers of $`\mathbb{C}_p`.

## Main definitions

* {forward}`TauCeti.eulerAddition` at $`a, x_0, y_0, x_1, y_1, u`: Euler's formula for the
  $`y`-coordinate of the sum of $`(x_0, y_0)` and $`(x_1, y_1)` on $`y^2 + axy = x^3 + x` with
  origin $`(0, 0)`, where $`u` stands for $`1 / (1 - x_0 x_1)`.

## Main results

* {forward}`Derivation.apply_eulerAddition_eq_zero`: Euler's formula is killed by a derivation that
  moves the two points in opposite directions along the invariant vector field.
* {forward}`TauCeti.subst_add_eq_eulerAddition_of_cubic_series`: $`y(z_0 + z_1)` is Euler's formula
  at $`(x(z_0), y(z_0))` and $`(x(z_1), y(z_1))`.
* {forward}`RingHom.exists_map_subst_eq_subst_add_of_cubic_series`:
  $`y(z_0 + z_1) = G(y(z_0), y(z_1))` for a series $`G` in two variables over the ring containing
  $`a`.
* {forward}`TauCeti.subst_add_mem_substSubring_of_cubic_series`: the same as membership of
  $`y(z_0 + z_1)` in the subring $`\mathcal{O}[[y(z_0), y(z_1)]]`
  ({name}`MvPowerSeries.substSubring`) for a subring $`\mathcal{O}` containing $`a`.

## Implementation notes

The formula and the proof of the addition formula follow the source's definition of Euler's addition
formula, the source's lemma that a derivation kills Euler's formula and
[New.CMLattice.translatedY\_add\_mem\_multiSeriesRing][LogTheta-645] in
[grh/src/Lib/CM/Integrality/LogTheta.lean][LogTheta] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC), which proves the integrality for the coordinates of a CM lattice over $`\mathbb{C}_p`.

[LogTheta]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/LogTheta.lean
[LogTheta-645]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/LogTheta.lean#L645
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti

section EulerAddition

variable {A : Type*} [CommRing A]

/-- *Euler's addition formula* for the $`y`-coordinate of the sum of the points $`(x_0, y_0)` and
$`(x_1, y_1)` on the cubic $`y^2 + axy = x^3 + x` with origin $`(0, 0)`, where {lean}`u` stands for
$`1 / (1 - x_0 x_1)`. The factor $`1 + x_0 x_1 u` is then {lean}`u`; written with it, the value at
$`x_0 = y_0 = 0` is {lean}`y₁` for every {lean}`u`
({forward}`TauCeti.eulerAddition_zero_zero_left`). -/
def eulerAddition (a x₀ y₀ x₁ y₁ u : A) : A :=
  (1 + x₀ * x₁ * u) ^ 2 * ((1 + x₀ * x₁) * (y₀ + y₁) - a * (y₀ * y₁)) +
    u ^ 3 * ((3 + x₀ * x₁) * (x₀ + x₁) + a ^ 2 * (x₀ * x₁)) * (x₀ * y₁ + x₁ * y₀ + a * (x₀ * x₁))

/-- The defining formula of {name}`TauCeti.eulerAddition`. -/
theorem eulerAddition_def (a x₀ y₀ x₁ y₁ u : A) :
    eulerAddition a x₀ y₀ x₁ y₁ u =
      (1 + x₀ * x₁ * u) ^ 2 * ((1 + x₀ * x₁) * (y₀ + y₁) - a * (y₀ * y₁)) +
        u ^ 3 * ((3 + x₀ * x₁) * (x₀ + x₁) + a ^ 2 * (x₀ * x₁)) *
          (x₀ * y₁ + x₁ * y₀ + a * (x₀ * x₁)) := (rfl)

/-- Ring homomorphisms commute with Euler's formula. -/
@[simp]
theorem map_eulerAddition {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B] (f : F)
    (a x₀ y₀ x₁ y₁ u : A) :
    f (eulerAddition a x₀ y₀ x₁ y₁ u) =
      eulerAddition (f a) (f x₀) (f y₀) (f x₁) (f y₁) (f u) := by
  simp only [eulerAddition_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- The origin $`(0, 0)` is a left identity for Euler's formula. -/
@[simp]
theorem eulerAddition_zero_zero_left (a x₁ y₁ u : A) : eulerAddition a 0 0 x₁ y₁ u = y₁ := by
  simp [eulerAddition_def]

/-- The origin $`(0, 0)` is a right identity for Euler's formula. -/
@[simp]
theorem eulerAddition_zero_zero_right (a x₀ y₀ u : A) : eulerAddition a x₀ y₀ 0 0 u = y₀ := by
  simp [eulerAddition_def]

end EulerAddition

end TauCeti

/-- Euler's formula is constant when the two points move on the cubic $`y^2 + axy = x^3 + x` in
opposite directions along the invariant vector field $`x' = 2y + ax`, $`y' = 1 + 3x^2 - ay`: a
derivation {lean}`D` with {lean}`D a = 0` that acts in this way on two points of the cubic kills
Euler's formula, if {lean}`u * (1 - x₀ * x₁) = 1`. -/
theorem Derivation.apply_eulerAddition_eq_zero {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) {a x₀ y₀ x₁ y₁ u : A}
    (h₀ : y₀ ^ 2 + a * x₀ * y₀ = x₀ ^ 3 + x₀) (h₁ : y₁ ^ 2 + a * x₁ * y₁ = x₁ ^ 3 + x₁)
    (hu : u * (1 - x₀ * x₁) = 1) (ha : D a = 0)
    (hx₀ : D x₀ = 2 * y₀ + a * x₀) (hy₀ : D y₀ = 1 + 3 * x₀ ^ 2 - a * y₀)
    (hx₁ : D x₁ = -(2 * y₁ + a * x₁)) (hy₁ : D y₁ = -(1 + 3 * x₁ ^ 2 - a * y₁)) :
    D (TauCeti.eulerAddition a x₀ y₀ x₁ y₁ u) = 0 := by
  have h3 : D (3 : A) = 0 := by simpa using D.map_natCast 3
  -- `Derivation.leibniz_of_mul_eq_one` needs a ring of scalars, so restrict `D` to `ℤ`
  have hDu : D u = -u ^ 2 • D (1 - x₀ * x₁) := by
    simpa only [Derivation.restrictScalars_apply] using
      (D.restrictScalars ℤ).leibniz_of_mul_eq_one hu
  simp only [TauCeti.eulerAddition_def, map_add, map_sub, D.leibniz, D.leibniz_pow,
    D.map_one_eq_zero, h3, hDu, ha, hx₀, hy₀, hx₁, hy₁, smul_eq_mul, nsmul_eq_mul]
  -- What remains is a polynomial identity modulo `h₀`, `h₁` and `hu`.
  grind

namespace TauCeti

open PowerSeries

variable {R : Type*} [CommRing R]

section AdditionFormula

variable {a : R} {x y : R⟦X⟧}

/-- Substituting {lean}`(MvPowerSeries.X i : MvPowerSeries (Fin 2) R)` for the variable carries the
series $`2y + ax` and $`1 + 3x^2 - ay` of the invariant vector field, and the equation of the cubic,
to two variables. -/
private theorem subst_X_of_cubic_series (h : y ^ 2 + C a * x * y = x ^ 3 + x) (i : Fin 2) :
    (2 * y + C a * x).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) =
        2 * y.subst (MvPowerSeries.X i) + MvPowerSeries.C a * x.subst (MvPowerSeries.X i) ∧
      (1 + 3 * x ^ 2 - C a * y).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) =
        1 + 3 * x.subst (MvPowerSeries.X i) ^ 2 -
          MvPowerSeries.C a * y.subst (MvPowerSeries.X i) ∧
      y.subst (MvPowerSeries.X i) ^ 2 +
          MvPowerSeries.C a * x.subst (MvPowerSeries.X i) * y.subst (MvPowerSeries.X i) =
        x.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ 3 +
          x.subst (MvPowerSeries.X i) := by
  have hX : HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) := HasSubst.X i
  -- substitution is an algebra map, and it sends `C a` to `C a`
  have hC : substAlgHom hX (C a) = MvPowerSeries.C a := by rw [coe_substAlgHom, subst_C]
  refine ⟨?_, ?_, ?_⟩
  · simp [← coe_substAlgHom hX, map_ofNat, hC]
  · simp [← coe_substAlgHom hX, map_ofNat, hC]
  · simpa [← coe_substAlgHom hX, hC] using congrArg (substAlgHom hX) h

/-- The derivation $`\partial_0 - \partial_1` kills Euler's formula at $`(x(z_0), y(z_0))` and
$`(x(z_1), y(z_1))`: it moves the two points in opposite directions along the invariant vector
field. -/
private theorem pderiv_sub_pderiv_eulerAddition_of_cubic_series (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) (h : y ^ 2 + C a * x * y = x ^ 3 + x)
    (hd : derivative y = 1 + 3 * x ^ 2 - C a * y) {u : MvPowerSeries (Fin 2) R}
    (hu : u * (1 - x.subst (MvPowerSeries.X 0) * x.subst (MvPowerSeries.X 1)) = 1) :
    (MvPowerSeries.pderiv 0 - MvPowerSeries.pderiv 1 :
      Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R)) (eulerAddition
        (MvPowerSeries.C a) (x.subst (MvPowerSeries.X 0)) (y.subst (MvPowerSeries.X 0))
        (x.subst (MvPowerSeries.X 1)) (y.subst (MvPowerSeries.X 1)) u) = 0 := by
  set D : Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.pderiv 0 - MvPowerSeries.pderiv 1 with hD
  -- by the chain rule, `D` acts on `f(z₀)` as `f'(z₀)` and on `f(z₁)` as `-f'(z₁)`
  have h₀ (f : R⟦X⟧) : D (f.subst (MvPowerSeries.X 0)) =
      (derivative f).subst (MvPowerSeries.X 0) := by
    simp [hD, PowerSeries.pderiv_subst (HasSubst.X _)]
  have h₁ (f : R⟦X⟧) : D (f.subst (MvPowerSeries.X 1)) =
      -(derivative f).subst (MvPowerSeries.X 1) := by
    simp [hD, PowerSeries.pderiv_subst (HasSubst.X _)]
  have hdx := derivative_eq_of_cubic_series hx hy h hd
  obtain ⟨hx₀, hy₀, h₀'⟩ := subst_X_of_cubic_series h 0
  obtain ⟨hx₁, hy₁, h₁'⟩ := subst_X_of_cubic_series h 1
  exact D.apply_eulerAddition_eq_zero h₀' h₁' hu (by simp [hD])
    (by rw [h₀, hdx, hx₀]) (by rw [h₀, hd, hy₀]) (by rw [h₁, hdx, hx₁]) (by rw [h₁, hd, hy₁])

/-- At $`z_0 = 0` Euler's formula at $`(x(z_0), y(z_0))` and $`(x(z_1), y(z_1))` is $`y(z_1)`. -/
private theorem subst_update_zero_eulerAddition (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) (u : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.subst (Function.update (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) R) 0 0)
      (eulerAddition (MvPowerSeries.C a)
      (x.subst (MvPowerSeries.X 0)) (y.subst (MvPowerSeries.X 0)) (x.subst (MvPowerSeries.X 1))
      (y.subst (MvPowerSeries.X 1)) u) = y.subst (MvPowerSeries.X 1) := by
  have hs := MvPowerSeries.hasSubst_update_X_zero (R := R) (0 : Fin 2)
  rw [← MvPowerSeries.coe_substAlgHom hs, map_eulerAddition]
  simp only [MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.subst_powerSeriesSubst hs (HasSubst.X _), MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_C]
  simp [subst_zero_of_constantCoeff_zero hx, subst_zero_of_constantCoeff_zero hy]

/-- *The addition formula on the cubic.* Let $`x, y` be series without constant term on the cubic
$`y^2 + axy = x^3 + x` with $`y' = 1 + 3x^2 - ay`, over a ring without additive torsion. Then
$`y(z_0 + z_1)` is Euler's formula at the points $`(x(z_0), y(z_0))` and $`(x(z_1), y(z_1))`, for
the inverse {lean}`u` of $`1 - x(z_0) x(z_1)`. -/
theorem subst_add_eq_eulerAddition_of_cubic_series [IsAddTorsionFree R]
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (h : y ^ 2 + C a * x * y = x ^ 3 + x)
    (hd : derivative y = 1 + 3 * x ^ 2 - C a * y) {u : MvPowerSeries (Fin 2) R}
    (hu : u * (1 - x.subst (MvPowerSeries.X 0) * x.subst (MvPowerSeries.X 1)) = 1) :
    y.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      eulerAddition (MvPowerSeries.C a) (x.subst (MvPowerSeries.X 0))
        (y.subst (MvPowerSeries.X 0)) (x.subst (MvPowerSeries.X 1))
        (y.subst (MvPowerSeries.X 1)) u := by
  have hL : HasSubst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
    HasSubst.of_constantCoeff_zero (by simp)
  have hs := MvPowerSeries.hasSubst_update_X_zero (R := R) (0 : Fin 2)
  -- both sides are killed by `∂₀ - ∂₁` and agree at `z₀ = 0`
  refine sub_eq_zero.mp (MvPowerSeries.eq_zero_of_pderiv_eq_pderiv_of_subst_eq_zero
    (i := 0) (j := 1) (by decide) (sub_eq_zero.mp ?_) ?_)
  · rw [← sub_apply, map_sub,
      pderiv_sub_pderiv_eulerAddition_of_cubic_series hx hy h hd hu]
    simp [PowerSeries.pderiv_subst hL]
  · rw [← MvPowerSeries.coe_substAlgHom hs, map_sub, MvPowerSeries.coe_substAlgHom hs,
      subst_update_zero_eulerAddition hx hy, MvPowerSeries.subst_powerSeriesSubst hs hL]
    simp [MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs]

end AdditionFormula

/-- *The group law of the cubic is integral in {lean}`y`.* Let {lean}`φ : R →+* S` with {lean}`S`
without additive torsion, and let $`x, y` be series over {lean}`S` without constant term on the
cubic $`y^2 + \varphi(a)xy = x^3 + x` with $`y' = 1 + 3x^2 - \varphi(a)y`. Then
$`y(z_0 + z_1) = G(y(z_0), y(z_1))` for a series $`G` in two variables over {lean}`R`, although
{lean}`y` itself need not have coefficients in {lean}`R`. -/
theorem _root_.RingHom.exists_map_subst_eq_subst_add_of_cubic_series {S : Type*} [CommRing S]
    [IsAddTorsionFree S] (φ : R →+* S) (a : R) {x y : S⟦X⟧} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) (h : y ^ 2 + C (φ a) * x * y = x ^ 3 + x)
    (hd : derivative y = 1 + 3 * x ^ 2 - C (φ a) * y) :
    ∃ G : MvPowerSeries (Fin 2) R,
      (G.map φ).subst ![y.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) S),
          y.subst (MvPowerSeries.X 1)] =
        y.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) S) := by
  obtain ⟨f, hf, -, hfx⟩ := φ.exists_map_subst_eq_of_cubic_series a hx hy h
  set Y : Fin 2 → MvPowerSeries (Fin 2) S :=
    ![y.subst (MvPowerSeries.X 0), y.subst (MvPowerSeries.X 1)]
  have hy' : HasSubst y := HasSubst.of_constantCoeff_zero' hy
  have hY : MvPowerSeries.HasSubst Y :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i <;> simp [Y, constantCoeff_subst_eq_zero, hy]
  -- `Φ` maps a series `G` over `R` to `G(y(z₀), y(z₁))`
  let Φ : MvPowerSeries (Fin 2) R →+* MvPowerSeries (Fin 2) S :=
    (MvPowerSeries.substAlgHom hY).toRingHom.comp (MvPowerSeries.map φ)
  have hΦ (G : MvPowerSeries (Fin 2) R) : Φ G = (G.map φ).subst Y := by
    simp [Φ, MvPowerSeries.coe_substAlgHom]
  have hΦX (i : Fin 2) : Φ (MvPowerSeries.X i) = y.subst (MvPowerSeries.X i) := by
    rw [hΦ, MvPowerSeries.map_X, MvPowerSeries.subst_X hY]
    fin_cases i <;> simp [Y]
  -- `Φ (f(zᵢ))` is `(f.map φ)(y(zᵢ)) = x(zᵢ)`, by `hfx` and composing substitutions
  have hΦf (i : Fin 2) : Φ (f.subst (MvPowerSeries.X i)) = x.subst (MvPowerSeries.X i) := by
    fin_cases i <;>
      simp [hΦ, Y, map_subst (HasSubst.X _), MvPowerSeries.subst_powerSeriesSubst hY (HasSubst.X _),
        MvPowerSeries.subst_X hY, ← hfx, subst_comp_subst_apply hy' (HasSubst.X _)]
  -- `1 - f(z₀) f(z₁)` has constant term `1`, so it is a unit over `R`
  obtain ⟨U, hU⟩ : IsUnit (1 - f.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) *
      f.subst (MvPowerSeries.X 1)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp [constantCoeff_subst_eq_zero, hf]
  refine ⟨eulerAddition (MvPowerSeries.C a) (f.subst (MvPowerSeries.X 0)) (MvPowerSeries.X 0)
    (f.subst (MvPowerSeries.X 1)) (MvPowerSeries.X 1) ↑U⁻¹, ?_⟩
  rw [← hΦ, map_eulerAddition, hΦX, hΦX, hΦf, hΦf,
    subst_add_eq_eulerAddition_of_cubic_series hx hy h hd (u := Φ ↑U⁻¹)]
  · simp [Φ]
  -- `Φ` maps `U⁻¹ * (1 - f(z₀) f(z₁)) = 1` to the condition on `u`
  · simpa [hU, hΦf] using congrArg Φ U.inv_mul

/-- *The group law of the cubic is integral in {lean}`y`*, as a membership: let {lean}`𝒪` be a
subring of {lean}`S` containing {lean}`a`, with {lean}`S` without additive torsion, and let $`x, y`
be series over {lean}`S` without constant term on the cubic $`y^2 + axy = x^3 + x` with
$`y' = 1 + 3x^2 - ay`. Then $`y(z_0 + z_1)` lies in the subring $`\mathcal{O}[[y(z_0), y(z_1)]]` of
series in $`y(z_0)` and $`y(z_1)` with coefficients in {lean}`𝒪`.

Ported from [New.CMLattice.translatedY\_add\_mem\_multiSeriesRing][LogTheta-581] in
[src/Lib/CM/Integrality/LogTheta.lean][LogTheta] of
https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a], stated there for the coordinates of a CM lattice over
$`\mathbb{C}_p`.

[LogTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/CM/Integrality/LogTheta.lean
[LogTheta-581]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/CM/Integrality/LogTheta.lean#L581
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/
theorem subst_add_mem_substSubring_of_cubic_series {S : Type*} [CommRing S] [IsAddTorsionFree S]
    {𝒪 : Subring S} {a : S} (ha : a ∈ 𝒪) {x y : S⟦X⟧} (hx : constantCoeff x = 0)
    (hy : constantCoeff y = 0) (h : y ^ 2 + C a * x * y = x ^ 3 + x)
    (hd : derivative y = 1 + 3 * x ^ 2 - C a * y) :
    y.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) S) ∈
      MvPowerSeries.substSubring 𝒪 (fun i : Fin 2 ↦ y.subst (MvPowerSeries.X i))
        (PowerSeries.hasSubst_subst_X hy) := by
  obtain ⟨G, hG⟩ := 𝒪.subtype.exists_map_subst_eq_subst_add_of_cubic_series ⟨a, ha⟩ hx hy h hd
  have hfam : (fun i : Fin 2 ↦ y.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) S)) =
      ![y.subst (MvPowerSeries.X 0), y.subst (MvPowerSeries.X 1)] := by
    funext i
    fin_cases i <;> simp
  exact MvPowerSeries.mem_substSubring_iff.2 ⟨G, by rw [hfam]; exact hG⟩

end TauCeti
