/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.Group.Action.End

import Mathlib.Algebra.Divisibility.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility and units under iterated monoid endomorphisms

Let $`h` (a map from $`A` to $`B`) be a homomorphism of monoids intertwined by endomorphisms
$`\varphi_A` of $`A` and $`\varphi_B` of $`B` ($`\varphi_B(h(x)) = h(\varphi_A(x))`). If an element
$`\mu : A` satisfies $`h(\varphi_A(\mu)) \mid h(\mu)`, then every iterate $`\varphi_A^{[n]}(a)` of a
divisor $`a \mid \mu` maps to a divisor of $`h \mu` in $`B`. Consequently, after composing with any
monoid homomorphism $`\iota` from $`B` to $`B'` sending $`h \mu` to a unit, every
$`\iota(h(\varphi_A^{[n]}(a)))` (and, under a {name}`MulDistribMulAction` with
$`g \cdot \mu \mid \mu`, every $`\iota(h(\varphi_A^{[n]}(g \cdot a)))`) is a unit of $`B'`.

In $`p`-adic Hodge theory this applies to $`A = A_{\mathrm{inf}}`, $`\varphi_A = \varphi`,
$`B = B^+`, $`B' = B_{\mathrm{max}}`, and the Galois action of $`G_K` on $`A_{\mathrm{inf}}` so that
$`\varphi^n (g \cdot a)` is a unit in $`B_{\mathrm{max}}` for every divisor $`a \mid \mu`.

## Main results

* {forward}`MonoidHom.map_iterate_dvd_map_of_dvd`: $`h(\varphi_A^{[n]}(a)) \mid h(\mu)` for every
  $`n : \mathbb{N}` and $`a \mid \mu`.
* {forward}`MonoidHom.isUnit_map_iterate_of_dvd`: $`\iota(h(\varphi_A^{[n]}(a)))` is a unit when
  $`\iota(h(\mu))` is a unit.
* {forward}`MonoidHom.isUnit_map_iterate_smul_of_dvd`: $`\iota(h(\varphi_A^{[n]}(g \cdot a)))` is a
  unit under a $`G`-action satisfying $`g \cdot \mu \mid \mu`.

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  *148* (1998), 485–571.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings]
  (the source's lemma that translates of divisors of $`\mu` are units).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CrystallineRings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
-/

public section

namespace MonoidHom

variable {A B : Type*} [Monoid A] [Monoid B]

/-- If {lean}`φB` lifts {lean}`φA` along {lean}`h : A →* B` and {lean}`h (φA μ) ∣ h μ`, then
{lean}`h (φA^[n] a) ∣ h μ` for every $`n : \mathbb{N}` and $`a \mid \mu`. -/
theorem map_iterate_dvd_map_of_dvd (φA : A →* A) (φB : B →* B) (h : A →* B)
    (hφ : ∀ x : A, φB (h x) = h (φA x)) {μ : A} (hμ : h (φA μ) ∣ h μ)
    {a : A} (ha : a ∣ μ) (n : ℕ) : h (φA^[n] a) ∣ h μ := by
  induction n with
  | zero => exact map_dvd h ha
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hφ]
    exact (map_dvd φB ih).trans (by rw [hφ]; exact hμ)

/-- In the setting of {name}`MonoidHom.map_iterate_dvd_map_of_dvd`, if {lean}`ι : B →* B'` sends
{lean}`h μ` to a unit, then {lean}`ι (h (φA^[n] a))` is a unit of {lean}`B'` for every
$`n : \mathbb{N}` and $`a \mid \mu`. -/
theorem isUnit_map_iterate_of_dvd {B' : Type*} [CommMonoid B'] (φA : A →* A) (φB : B →* B)
    (h : A →* B) (ι : B →* B') (hφ : ∀ x : A, φB (h x) = h (φA x)) {μ : A}
    (hμ : h (φA μ) ∣ h μ) (hμ_unit : IsUnit (ι (h μ))) {a : A} (ha : a ∣ μ) (n : ℕ) :
    IsUnit (ι (h (φA^[n] a))) :=
  isUnit_of_dvd_unit (map_dvd ι (φA.map_iterate_dvd_map_of_dvd φB h hφ hμ ha n)) hμ_unit

/-- *Endomorphism-group translates of divisors of {lean}`μ` are units.* In the setting of
{name}`MonoidHom.isUnit_map_iterate_of_dvd`, if {lean}`G` acts on {lean}`A` by monoid endomorphisms
with $`g \cdot \mu \mid \mu`, then for every $`(n, g) \in \mathbb{N} \times G` and every
$`a \mid \mu`, {lean}`ι (h (φA^[n] (g • a)))` is a unit whenever {lean}`ι (h μ)` is a unit. -/
theorem isUnit_map_iterate_smul_of_dvd {G B' : Type*} [Monoid G] [MulDistribMulAction G A]
    [CommMonoid B'] (φA : A →* A) (φB : B →* B) (h : A →* B) (ι : B →* B')
    (hφ : ∀ x : A, φB (h x) = h (φA x)) {μ : A} (hμ : h (φA μ) ∣ h μ)
    (hμg : ∀ g : G, g • μ ∣ μ) (hμ_unit : IsUnit (ι (h μ))) {a : A} (ha : a ∣ μ) (n : ℕ) (g : G) :
    IsUnit (ι (h (φA^[n] (g • a)))) :=
  φA.isUnit_map_iterate_of_dvd φB h ι hφ hμ hμ_unit
    ((map_dvd (MulDistribMulAction.toMonoidHom A g) ha).trans (hμg g)) n

end MonoidHom
