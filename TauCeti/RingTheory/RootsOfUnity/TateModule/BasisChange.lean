/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.TateModule
import scripts.DocRoles

set_option doc.verso true

/-!
# Basis change for $`\hat{\mathbb{Z}}`-coordinates of the roots-of-unity Tate module

Over an integral domain $`R`, a compatible system $`\zeta = (\zeta_n)_n` of primitive roots of unity
in $`\operatorname{PrimeToPTateModule}(1, R) = \lim_n \mu_n(R)` determines a parametrization
$`e_{\zeta} = \operatorname{continuousMulEquivZHat}(\zeta, h\zeta)^{-1}`, a continuous
multiplicative isomorphism from $`\operatorname{zHat}` to
$`\operatorname{PrimeToPTateModule}(1, R)`, $`a \mapsto \zeta^{a}`, and its inverse coordinate
isomorphism $`c_{\zeta} = \operatorname{continuousMulEquivZHat}(\zeta, h\zeta)` from
$`\operatorname{PrimeToPTateModule}(1, R)` to $`\operatorname{zHat}`.

Any two compatible primitive systems differ by powering by a unique unit
$`u \in \operatorname{Additive}(\operatorname{zHat})^{\times}` of the profinite integers
({name}`TauCeti.PrimeToPTateModule.zpowHat_zHatUnit`). Replacing $`\zeta` by $`\zeta^{u}` transforms
the parametrization and its coordinate map in opposite ways:

* *Forward parametrization:* $`e_{\zeta^u}(a) = e_{\zeta}(u \cdot a)`
  ({forward}`TauCeti.PrimeToPTateModule.continuousMulEquivZHat_zpowHat_symm_apply`).
* *Coordinate map:* $`c_{\zeta^u}(x) = u^{-1} \cdot c_{\zeta}(x)` for every fixed
  $`x \in \operatorname{PrimeToPTateModule}(1, R)`
  ({forward}`TauCeti.PrimeToPTateModule.ofMul_continuousMulEquivZHat_zpowHat_apply`).

In particular, the fixed element $`\zeta` itself has coordinate $`1` relative to $`\zeta` and
coordinate $`u^{-1}` relative to $`\zeta^{u}`, whose mod-$`n` reduction is
$`(u \bmod n)^{-1} \in \operatorname{ZMod}(n)^{\times}`
({forward}`TauCeti.PrimeToPTateModule.toZMod_ofMul_continuousMulEquivZHat_zpowHat_self`).

## Main results

* {forward}`TauCeti.PrimeToPTateModule.continuousMulEquivZHat_zpowHat_symm_apply`:
  $`e_{\zeta^u}(a) = e_{\zeta}(u \cdot a)`.
* {forward}`TauCeti.PrimeToPTateModule.ofMul_continuousMulEquivZHat_zpowHat_apply`:
  $`c_{\zeta^u}(x) = u^{-1} \cdot c_{\zeta}(x)`.
* {forward}`TauCeti.PrimeToPTateModule.toZMod_ofMul_continuousMulEquivZHat_zpowHat_self`: for every
  $`n : \mathbb{N}+`, the coordinate of $`\zeta` relative to $`\zeta^{u}` reduces modulo $`n` to
  $`(u \bmod n)^{-1}`.
-/

public section

namespace TauCeti.PrimeToPTateModule

open Additive
open scoped TauCeti.zHat

universe u

section BasisChange

variable {R : Type*} [CommRing R] [IsDomain R] {ζ : PrimeToPTateModule 1 R}
  (hζ : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}, IsPrimitiveRoot (proj m ζ : Rˣ) m)
include hζ

/-- *Basis change for the parametrization $`e_{\zeta} : \hat{\mathbb{Z}} \to \lim_n \mu_n(R)`.*
Replacing the compatible primitive system {lean}`ζ` by {lean}`ζ ^ᶻ u` ($`u \in \hat{\mathbb{Z}}^x`)
precomposes $`e_{\zeta}` = {lean}`(continuousMulEquivZHat ζ hζ).symm` with multiplication by
{lean}`u`: $`e_{\zeta^u}(a) = e_{\zeta}(u \cdot a)`. -/
theorem continuousMulEquivZHat_zpowHat_symm_apply (u : (Additive zHat.{u})ˣ)
    (a : Additive zHat.{u}) :
    (continuousMulEquivZHat.{u} (ζ ^ᶻ (u : Additive zHat.{u}))
        (isPrimitiveRoot_proj_zpowHat hζ u)).symm (toMul a) =
      (continuousMulEquivZHat.{u} ζ hζ).symm (toMul ((u : Additive zHat.{u}) * a)) := by
  rw [continuousMulEquivZHat_symm_apply, continuousMulEquivZHat_symm_apply, ← zpowHat_def,
    ← zpowHat_def, zpowHat_mul]

/-- *Basis change for the coordinate map $`c_{\zeta} : \lim_n \mu_n(R) \to \hat{\mathbb{Z}}`.*
Replacing {lean}`ζ` by {lean}`ζ ^ᶻ u` ($`u \in \hat{\mathbb{Z}}^x`) multiplies the
$`\hat{\mathbb{Z}}`-coordinate of any fixed Tate-module element {lean}`x` by $`u^{-1}`:
$`c_{\zeta^u}(x) = u^{-1} \cdot c_{\zeta}(x)`. -/
theorem ofMul_continuousMulEquivZHat_zpowHat_apply (u : (Additive zHat.{u})ˣ)
    (x : PrimeToPTateModule 1 R) :
    ofMul (continuousMulEquivZHat.{u} (ζ ^ᶻ (u : Additive zHat.{u}))
        (isPrimitiveRoot_proj_zpowHat hζ u) x) =
      ((u⁻¹ : (Additive zHat.{u})ˣ) : Additive zHat.{u}) *
        ofMul (continuousMulEquivZHat.{u} ζ hζ x) := by
  rw [continuousMulEquivZHat_apply_eq_zpowHat hζ (isPrimitiveRoot_proj_zpowHat hζ u) x,
    zHatUnit_zpowHat]
  have h := congrArg ofMul
    (toMul_zpowHat (ofMul (continuousMulEquivZHat.{u} ζ hζ x))
      ((u⁻¹ : (Additive zHat.{u})ˣ) : Additive zHat.{u}))
  simpa [mul_comm] using h

/-- *Mod-{lean}`n` coordinate of {lean}`ζ` in a rescaled basis {lean}`ζ ^ᶻ u`.* For every
$`n : \mathbb{N}+` and every unit $`u \in \operatorname{Additive}(\operatorname{zHat})^{\times}`,
the coordinate of the fixed generator {lean}`ζ` relative to {lean}`ζ ^ᶻ u` is $`u^{-1}`, which
reduces modulo {lean}`n` to $`(u \bmod n)^{-1} \in \operatorname{ZMod}(n)^{\times}`. -/
theorem toZMod_ofMul_continuousMulEquivZHat_zpowHat_self (n : ℕ+) (u : (Additive zHat.{u})ˣ) :
    zHat.toZMod n (ofMul (continuousMulEquivZHat.{u} (ζ ^ᶻ (u : Additive zHat.{u}))
        (isPrimitiveRoot_proj_zpowHat hζ u) ζ)) =
      (((Units.map (zHat.toZMod.{u} n).toMonoidHom u)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
  rw [ofMul_continuousMulEquivZHat_zpowHat_apply hζ u ζ, continuousMulEquivZHat_self,
    zHat.ofMul_gen, mul_one, Units.coe_map_inv, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

end BasisChange

end TauCeti.PrimeToPTateModule
