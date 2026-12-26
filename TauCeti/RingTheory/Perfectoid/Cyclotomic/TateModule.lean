/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate module of the tilt

Let $`A` be a $`p`-adically complete ring in which $`p` is not a unit, with tilt
$`A^\flat = \operatorname{PreTilt}(A, p)`. The Tate module $`\mathbb{Z}_p(1)` of $`A` is
$`\operatorname{TateModule}(p, \operatorname{Additive}(A^\times))`, the limit of the groups
$`\mu_{p^n}(A)` of $`p^n`-th roots of unity, with its $`\mathbb{Z}_p`-module structure. This file
describes it through the tilt. An element $`x \in A^\flat` with $`x^\sharp = 1` is a compatible
system of $`p`-power roots of unity: its $`n`-th level $`(x^{1/p^n})^\sharp \in A` is a $`p^n`-th
root of unity. These elements form a subgroup {forward}`TauCeti.PreTilt.tateSubgroup` $`A` $`p` of
the units of $`A^\flat`, and taking levels is an isomorphism
{forward}`TauCeti.PreTilt.tateModuleEquiv` from it onto the Tate module of $`A`.

Under this isomorphism $`y = c \cdot x` exactly when every level of $`y` is the corresponding level
of $`x` raised to the residue of $`c` modulo $`p^n`
({forward}`TauCeti.PreTilt.eq_smul_iff_untilt_iterate`). If $`A` is a domain and $`\varepsilon` is a
primitive root system, $`A` has enough $`p`-power roots of unity, so its Tate module is free of rank
one ({name}`TauCeti.PadicTateTwist.nonempty_linearEquiv`, {name}`TauCeti.PadicTateTwist.finrank`).
The element $`\varepsilon` is a generator, since its first level is a primitive $`p`-th root of
unity ({name}`TauCeti.PadicTateTwist.bijective_toSpanSingleton_of_proj_one_ne_zero`):
$`c \mapsto c \cdot \varepsilon` is a $`\mathbb{Z}_p`-linear isomorphism a $`\mathbb{Z}_p`-linear
equivalence from $`\mathbb{Z}_p` to {name}`TauCeti.TateModule` $`p` ({name}`Additive` $`A^\times`)
({forward}`TauCeti.PreTilt.padicIntEquivTateModule`).

## Main definitions and results

* {forward}`TauCeti.PreTilt.tateSubgroup`: the tilt units untilting to one, with the constructor
  {forward}`PreTilt.toTateSubgroup` from a tilt element untilting to one.
* {forward}`TauCeti.PreTilt.tateModuleEquiv`: the isomorphism an additive equivalence from
  {name}`Additive` ({forward}`TauCeti.PreTilt.tateSubgroup` $`A` $`p`) to {name}`TauCeti.TateModule`
  $`p` ({name}`Additive` $`A^\times`) taking levels, characterized by
  {forward}`TauCeti.PreTilt.coe_tateModuleProj_tateModuleEquiv` and
  {forward}`TauCeti.PreTilt.untilt_iterate_tateModuleEquiv_symm`.
* {forward}`TauCeti.PreTilt.eq_smul_iff_untilt_iterate`: the $`\mathbb{Z}_p`-action on levels.
* {forward}`PreTilt.IsPrimitiveRootSystem.toTateSubgroup`: the element of
  {forward}`TauCeti.PreTilt.tateSubgroup` $`A` $`p` given by a primitive root system $`\varepsilon`,
  with underlying tilt element $`\varepsilon`
  ({forward}`PreTilt.IsPrimitiveRootSystem.coe_toTateSubgroup`).
* {forward}`TauCeti.PreTilt.padicIntEquivTateModule`: the Tate module is free of rank one on a
  primitive root system $`\varepsilon`; it sends $`c` to $`c \cdot \varepsilon`
  ({forward}`TauCeti.PreTilt.padicIntEquivTateModule_apply`), with levels
  {forward}`TauCeti.PreTilt.coe_tateModuleProj_padicIntEquivTateModule`.

## References

* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque 223 (1994), §§1.2.2, 2.3.3.
* O. Brinon and B. Conrad, _CMI summer school notes on p-adic Hodge theory_, §4.3.
-/

public noncomputable section

open Ideal _root_.PreTilt

namespace TauCeti.PreTilt

variable (A : Type*) [CommRing A] (p : ℕ) [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- The units of the tilt untilting to one: the compatible systems of {lean}`p`-power roots of unity
in {lean}`A`. -/
def tateSubgroup : Subgroup (PreTilt A p)ˣ :=
  (Units.map (untilt : PreTilt A p →* A)).ker

variable {A p} in
@[simp]
theorem mem_tateSubgroup {u : (PreTilt A p)ˣ} :
    u ∈ tateSubgroup A p ↔ (u : PreTilt A p).untilt = 1 := by
  rw [tateSubgroup, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]

variable {A p}

/-- The element of {lean}`tateSubgroup A p` given by a tilt element {lean}`x` with
{lean}`x.untilt = 1`; {lean}`x` is a unit because its untilt is ({name}`PreTilt.isUnit_untilt_iff`).
-/
def _root_.PreTilt.toTateSubgroup (x : PreTilt A p) (hx : x.untilt = 1) : tateSubgroup A p :=
  ⟨(isUnit_untilt_iff.mp (hx ▸ isUnit_one)).unit, by rw [mem_tateSubgroup, IsUnit.unit_spec, hx]⟩

/-- The tilt element of {lean}`x.toTateSubgroup hx` is {lean}`x`. -/
@[simp]
theorem _root_.PreTilt.coe_toTateSubgroup (x : PreTilt A p) (hx : x.untilt = 1) :
    ((x.toTateSubgroup hx : (PreTilt A p)ˣ) : PreTilt A p) = x := by
  rw [_root_.PreTilt.toTateSubgroup, Subgroup.coe_mk, IsUnit.unit_spec]

/-- The {lean}`n`-th level of a tilt unit untilting to one: the untilt of its $`p^n`-th root, a
$`p^n`-th root of unity in {lean}`A`. -/
private def toTateModuleLevel (n : ℕ) :
    Additive (tateSubgroup A p) →+ TateModuleLevel p (Additive Aˣ) n :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  AddMonoidHom.mk'
    (fun x ↦ (PadicTateTwist.levelAddEquivRootsOfUnity n).symm <| .ofMul <| rootsOfUnity.mkOfPowEq
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt
      (by rw [untilt_iterate_frobeniusEquiv_symm_pow, mem_tateSubgroup.mp x.toMul.property]))
    fun x y ↦ PadicTateTwist.tateModuleLevel_ext <| by
      simp only [PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm, toMul_ofMul,
        rootsOfUnity.coe_mkOfPowEq, toMul_add, AddSubgroup.coe_add, Units.val_mul,
        Subgroup.coe_mul, iterate_map_mul, map_mul]

private theorem coe_toTateModuleLevel (n : ℕ) (x : Additive (tateSubgroup A p)) :
    ((toTateModuleLevel n x : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt := by
  simp only [toTateModuleLevel, AddMonoidHom.mk'_apply,
    PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm, toMul_ofMul, rootsOfUnity.coe_mkOfPowEq]

/-- The levels of a tilt unit untilting to one, as an element of the Tate module of {lean}`A`. -/
private def toTateModule : Additive (tateSubgroup A p) →+ TateModule p (Additive Aˣ) :=
  TateModule.lift toTateModuleLevel fun n ↦ AddMonoidHom.ext fun x ↦
    PadicTateTwist.tateModuleLevel_ext <| by
      simp only [AddMonoidHom.comp_apply, tateModuleTransition_apply, toMul_nsmul,
        Units.val_pow_eq_pow_val, coe_toTateModuleLevel]
      exact untilt_iterate_frobeniusEquiv_symm_succ_pow _ n

private theorem coe_tateModuleProj_toTateModule (x : Additive (tateSubgroup A p)) (n : ℕ) :
    ((TateModule.proj n (toTateModule x) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt := by
  rw [toTateModule, ← AddMonoidHom.comp_apply, TateModule.proj_lift, coe_toTateModuleLevel]

/-- The tilt unit untilting to one whose levels are those of {lean}`y`, built by
{name}`PreTilt.ofRoots`. -/
private def ofTateModule (y : TateModule p (Additive Aˣ)) : Additive (tateSubgroup A p) :=
  -- the levels of `y` form a compatible system of `p`-power roots
  have hf (n : ℕ) : ((TateModule.proj (n + 1) y : Additive Aˣ).toMul : A) ^ p =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
    rw [← Units.val_pow_eq_pow_val, PadicTateTwist.coe_tateModuleProj_succ_pow]
  .ofMul <| (ofRoots (fun n ↦ ((TateModule.proj n y : Additive Aˣ).toMul : A)) hf).toTateSubgroup
    (by
      rw [untilt_ofRoots]
      -- the zeroth level is a first root of unity
      rw [TateModule.coe_proj_zero, toMul_zero, Units.val_one])

private theorem untilt_iterate_ofTateModule (y : TateModule p (Additive Aˣ)) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n]) (ofTateModule y).toMul.val.val).untilt =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
  simp only [ofTateModule, toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup, untilt_iterate_ofRoots]

variable (A p) in
/-- The Tate module of {lean}`A` is the group of tilt units untilting to one, written additively: an
element goes to its levels, the untilts of its $`p^n`-th roots, and a compatible system of
{lean}`p`-power roots of unity comes from {name}`PreTilt.ofRoots`. -/
def tateModuleEquiv : Additive (tateSubgroup A p) ≃+ TateModule p (Additive Aˣ) :=
  .mk' ⟨toTateModule, ofTateModule,
    fun x ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
      ext_untilt_iterate fun n ↦ by
        rw [untilt_iterate_ofTateModule, coe_tateModuleProj_toTateModule],
    fun y ↦ PadicTateTwist.ext_coe_tateModuleProj fun n ↦ by
      rw [coe_tateModuleProj_toTateModule, untilt_iterate_ofTateModule]⟩
    (map_add toTateModule)

/-- The {lean}`n`-th level of {lean}`tateModuleEquiv A p x` is the untilt of the $`p^n`-th root of
{lean}`x`. -/
@[simp]
theorem coe_tateModuleProj_tateModuleEquiv (x : Additive (tateSubgroup A p)) (n : ℕ) :
    ((TateModule.proj n (tateModuleEquiv A p x) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x.toMul.val.val).untilt :=
  coe_tateModuleProj_toTateModule x n

/-- The untilt of the $`p^n`-th root of the tilt element corresponding to {lean}`y` is the
{lean}`n`-th level of {lean}`y`. -/
@[simp]
theorem untilt_iterate_tateModuleEquiv_symm (y : TateModule p (Additive Aˣ)) (n : ℕ) :
    (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      ((tateModuleEquiv A p).symm y).toMul.val.val).untilt =
      ((TateModule.proj n y : Additive Aˣ).toMul : A) := by
  rw [← coe_tateModuleProj_tateModuleEquiv, AddEquiv.apply_symm_apply]

/-- $`y = c \cdot x` exactly when every level of the tilt element corresponding to {lean}`y` is the
corresponding level for {lean}`x` raised to the residue of {lean}`c` modulo $`p^n`. -/
theorem eq_smul_iff_untilt_iterate {x y : TateModule p (Additive Aˣ)} {c : ℤ_[p]} :
    y = c • x ↔ ∀ n, (((frobeniusEquiv (PreTilt A p) p).symm^[n])
      ((tateModuleEquiv A p).symm y).toMul.val.val).untilt =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n])
        ((tateModuleEquiv A p).symm x).toMul.val.val).untilt ^ (c.toZModPow n).val := by
  simp only [untilt_iterate_tateModuleEquiv_symm, ← PadicTateTwist.coe_tateModuleProj_smul]
  exact ⟨by rintro rfl n; rfl, PadicTateTwist.ext_coe_tateModuleProj⟩

section PrimitiveRootSystem

variable {ε : PreTilt A p}

/-- The element of {lean}`tateSubgroup A p` given by a primitive root system {lean}`ε`. -/
def _root_.PreTilt.IsPrimitiveRootSystem.toTateSubgroup (hε : IsPrimitiveRootSystem ε) :
    Additive (tateSubgroup A p) :=
  .ofMul (ε.toTateSubgroup hε.untilt_eq_one)

/-- The primitive system gives the additive form of the subgroup element defined by its untilt. -/
theorem _root_.PreTilt.IsPrimitiveRootSystem.toTateSubgroup_def (hε : IsPrimitiveRootSystem ε) :
    hε.toTateSubgroup = .ofMul (ε.toTateSubgroup hε.untilt_eq_one) :=
  (rfl)

/-- The tilt element of {lean}`hε.toTateSubgroup` is {lean}`ε`. -/
@[simp]
theorem _root_.PreTilt.IsPrimitiveRootSystem.coe_toTateSubgroup (hε : IsPrimitiveRootSystem ε) :
    ((hε.toTateSubgroup.toMul : (PreTilt A p)ˣ) : PreTilt A p) = ε := by
  rw [IsPrimitiveRootSystem.toTateSubgroup, toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup]

variable (hε : IsPrimitiveRootSystem ε)
include hε

/-- *The Tate module is free of rank one on a primitive root system.* If {lean}`A` is a domain and
{lean}`ε` is a primitive root system, $`c \mapsto c \cdot \varepsilon` is a $`\mathbb{Z}_p`-linear
isomorphism from $`\mathbb{Z}_p` onto the Tate module of {lean}`A`. -/
def padicIntEquivTateModule [IsDomain A] : ℤ_[p] ≃ₗ[ℤ_[p]] TateModule p (Additive Aˣ) :=
  have (n : ℕ) : HasEnoughRootsOfUnity A (p ^ n) :=
    ⟨⟨_, hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n⟩, rootsOfUnity.isCyclic _ _⟩
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℤ_[p] _ (tateModuleEquiv A p hε.toTateSubgroup))
    -- `ε` generates: its first level is a primitive `p`-th root of unity, hence not one
    (PadicTateTwist.bijective_toSpanSingleton_of_proj_one_ne_zero fun h ↦
      hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm.ne_one hp.out.one_lt <| by
        simpa only [coe_tateModuleProj_tateModuleEquiv, hε.coe_toTateSubgroup,
          Function.iterate_one, ZeroMemClass.coe_zero, toMul_zero, Units.val_one] using
          congrArg (fun z : TateModuleLevel p (Additive Aˣ) 1 ↦ ((z : Additive Aˣ).toMul : A)) h)

/-- {lean}`padicIntEquivTateModule hε` sends {lean}`c` to $`c \cdot \varepsilon`. -/
theorem padicIntEquivTateModule_apply [IsDomain A] (c : ℤ_[p]) :
    padicIntEquivTateModule hε c = c • tateModuleEquiv A p hε.toTateSubgroup := by
  rw [padicIntEquivTateModule, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]

/-- {lean}`padicIntEquivTateModule hε` sends $`1` to the element of the Tate module given by
{lean}`ε`. -/
@[simp]
theorem padicIntEquivTateModule_one [IsDomain A] :
    padicIntEquivTateModule hε 1 = tateModuleEquiv A p hε.toTateSubgroup := by
  rw [padicIntEquivTateModule_apply, one_smul]

/-- The rank-one basis of the Tate module given by the primitive root system {lean}`ε`. -/
def _root_.PreTilt.IsPrimitiveRootSystem.tateBasis [IsDomain A] :
    Module.Basis Unit ℤ_[p] (TateModule p (Additive Aˣ)) :=
  (Module.Basis.singleton Unit ℤ_[p]).map (padicIntEquivTateModule hε)

/-- The unique basis vector is the Tate module element represented by {lean}`ε`. -/
@[simp]
theorem _root_.PreTilt.IsPrimitiveRootSystem.tateBasis_apply [IsDomain A] (i : Unit) :
    hε.tateBasis i = tateModuleEquiv A p hε.toTateSubgroup := by
  rw [IsPrimitiveRootSystem.tateBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    padicIntEquivTateModule_one]

/-- The {lean}`n`-th level of the image of {lean}`c` under {name}`padicIntEquivTateModule` is the
{lean}`n`-th level of {lean}`ε` raised to the residue of {lean}`c` modulo $`p^n`. -/
@[simp]
theorem coe_tateModuleProj_padicIntEquivTateModule [IsDomain A] (c : ℤ_[p]) (n : ℕ) :
    ((TateModule.proj n (padicIntEquivTateModule hε c) : Additive Aˣ).toMul : A) =
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) ε).untilt ^ (c.toZModPow n).val := by
  rw [padicIntEquivTateModule_apply, PadicTateTwist.coe_tateModuleProj_smul,
    coe_tateModuleProj_tateModuleEquiv, hε.coe_toTateSubgroup]

end PrimitiveRootSystem

end TauCeti.PreTilt
