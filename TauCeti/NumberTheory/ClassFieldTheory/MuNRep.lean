/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.Injective
public import TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp
public import TauCeti.RingTheory.RootsOfUnity.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# The roots of unity as a coefficient object, and the transported Kummer isomorphism

Local class field theory writes its Galois cohomology with {forward_lean}`ZMod n` coefficients on
Mathlib's carrier: a coefficient object is an object of
$`\operatorname{TopRep}(\operatorname{ZMod}(n), G_F)` for $`G_F` = {name}`Field.absoluteGaloisGroup`
of $`F`, the automorphism group of an algebraic closure, and its cohomology is Mathlib's
{name}`continuousCohomology`. This file supplies the coefficient object $`\mu_n`, the $`n`th roots
of unity, and moves the Kummer isomorphism onto it.

The roots of unity themselves are those of the *separable* closure, $`\mu_n = \mu_n(F^s)`, that is
the module {name}`TauCeti.KummerCoeff` of $`F` and $`n` on which
{name}`TauCeti.AbsoluteGaloisGroup` of $`F`, $`\operatorname{Gal}(F^s/F)`, acts and for which the
Kummer isomorphism
{name}`TauCeti.kummerIso` is proved. {name}`Field.absoluteGaloisGroup` of $`F` acts on it through
the restriction isomorphism {name}`TauCeti.absoluteGaloisGroupRestrictEquiv`, an isomorphism because
the algebraic closure is purely inseparable over $`F^s`, and $`\mu_n` is a
{forward_lean}`ZMod n`-module because it is killed by $`n`. The result is
$`\operatorname{muNRep}(n, F) := \operatorname{galRepOfModule}(\operatorname{ZMod}(n), F, \operatorname{KummerCoeff}(F, n))`.
Its underlying module is identified with {name}`TauCeti.KummerCoeff` of $`F` and $`n` via
{forward_lean (ns := TauCeti.ClassFieldTheory)}`galRepOfModuleEquiv`, which intertwines the action
of $`\sigma` on $`\operatorname{muNRep}(n, F)` with the action of its restriction to $`F^s`
({name (full := TauCeti.galRepOfModuleEquiv_smul)}`galRepOfModuleEquiv_smul`); both modules are
discrete.

Pullback along the restriction isomorphism, the degree-one comparison of explicit and canonical
continuous cohomology, and the fact that continuous cohomology does not see the scalars assemble
into
$`\operatorname{galRepOfModuleH1Equiv}(\operatorname{ZMod}(n), F, \operatorname{KummerCoeff}(F, n)) : H^1(\operatorname{Gal}(F^s/F), \mu_n) \simeq_{+} H^1(G_F, \operatorname{muNRep}(n, F))`.
Composing it with the Kummer isomorphism gives
$`\operatorname{kummerEquiv} : F^\times / (F^\times)^n \simeq_{+} H^1(G_F, \operatorname{muNRep}(n, F))`
for $`n` invertible in $`F`, and
{forward (full := TauCeti.ClassFieldTheory.kummerClass)}`kummerClass` is the Kummer class of a unit
in this carrier. It is the transport of the Kummer map {name}`TauCeti.kummerMap`, not a second
Kummer cocycle, and is represented by $`g \mapsto g \alpha / \alpha` for any $`n`th root $`\alpha`
of the unit
({forward (full := TauCeti.ClassFieldTheory.kummerClass_eq_galRepOfModuleH1Equiv_kummerCocycleClass)}`kummerClass_eq_galRepOfModuleH1Equiv_kummerCocycleClass`).
The degree-two comparison gives
$`\operatorname{galRepOfModuleH2Equiv}(\operatorname{ZMod}(n), F, \operatorname{KummerCoeff}(F, n)) : H^2(\operatorname{Gal}(F^s/F), \mu_n) \simeq_{+} H^2(G_F, \operatorname{muNRep}(n, F))`
in the same way.

In characteristic zero every $`n \ne 0` is invertible, so the Kummer equivalence
{forward (full := TauCeti.ClassFieldTheory.kummerEquivOfCharZero)}`kummerEquivOfCharZero` holds for
every $`n \ne 0`. This covers every finite extension of $`\mathbb{Q}_p`, including the exponents
$`n` divisible by $`p`, which are units of the field but not of its valuation ring.

The name {forward (full := TauCeti.ClassFieldTheory.kummerClass)}`kummerClass` here is
{forward}`TauCeti.ClassFieldTheory.kummerClass`; it is not the mod-two Kummer class
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.MuTwo.Basic")}`TauCeti.kummerClass`, which
lives in the trivial $`\mathbb{F}_2` coefficient object of {name}`TauCeti.AbsoluteGaloisGroup`.

When $`F` contains a chosen primitive $`n`th root of unity $`\zeta`, the action of $`G_F` on
$`\mu_n` is trivial. The coordinate
{forward (full := TauCeti.ClassFieldTheory.muNRepEquivZMod)}`muNRepEquivZMod` sends the chosen
generator {forward (full := TauCeti.ClassFieldTheory.muNRepGenerator)}`muNRepGenerator` to $`1`, and
{forward (full := TauCeti.ClassFieldTheory.muNRepEquivTrivialFp)}`muNRepEquivTrivialFp` identifies
$`\mu_n` with the trivial coefficients $`\mathbb{Z}/n`, sending $`\zeta` to $`1`. As an isomorphism
of coefficient objects,
{forward (full := TauCeti.ClassFieldTheory.muNRepIsoTrivialFp)}`muNRepIsoTrivialFp`, it induces
{forward (full := TauCeti.ClassFieldTheory.muNRepCohomologyEquivTrivialFp)}`muNRepCohomologyEquivTrivialFp`,
comparing the cohomology of $`\mu_n` with that of $`\mathbb{Z}/n` in every degree; in degrees one
and two it is the pullback of explicit cocycles. In degree one,
{forward (full := TauCeti.ClassFieldTheory.kummerEquivTrivialFp)}`kummerEquivTrivialFp` identifies
$`n`th-power classes with $`H^1(G_F, \mathbb{Z}/n)` for the trivial action. This works for arbitrary
nonzero $`n`, without a finiteness assumption, and yields the corresponding cardinality equality.

## Main definitions

* {name}`TauCeti.GalRep` of $`n` and $`F`: coefficient objects
  $`\operatorname{TopRep}(\operatorname{ZMod}(n), G_F)`
  ({module}`TauCeti.FieldTheory.GaloisCohomology.DiscreteGalRep`).
* {forward}`TauCeti.ClassFieldTheory.muNRep` of $`n` and $`F`: the roots of unity $`\mu_n(F^s)` as a
  coefficient object
  ($`\operatorname{galRepOfModule}(\operatorname{ZMod}(n), F, \operatorname{KummerCoeff}(F, n))`).
* {forward}`TauCeti.ClassFieldTheory.kummerEquiv`,
  {forward}`TauCeti.ClassFieldTheory.kummerEquivOfCharZero`: the Kummer isomorphism
  $`F^\times / (F^\times)^n \simeq_{+} H^1(G_F, \operatorname{muNRep}(n, F))`, for $`n` invertible
  in $`F` and for $`n \ne 0` in characteristic zero.
* {forward}`TauCeti.ClassFieldTheory.kummerClass`: the Kummer class of a unit in
  $`H^1(G_F, \operatorname{muNRep}(n, F))`.
* {forward}`TauCeti.ClassFieldTheory.muNRepEquivZMod`: the chosen-root coordinate on $`\mu_n`.
* {forward}`TauCeti.ClassFieldTheory.muNRepGenerator`: the root with chosen coordinate $`1`.
* {forward}`TauCeti.ClassFieldTheory.muNRepEquivTrivialFp`: the identification of $`\mu_n` with
  trivial $`\mathbb{Z}/n` coefficients determined by a primitive $`n`th root of unity in $`F`.
* {forward}`TauCeti.ClassFieldTheory.muNRepIsoTrivialFp`: the same identification as an isomorphism
  of coefficient objects.
* {forward}`TauCeti.ClassFieldTheory.muNRepCohomologyEquivTrivialFp`: its transport to $`H^d` in
  every degree $`d`.
* {forward}`TauCeti.ClassFieldTheory.kummerEquivTrivialFp`: the Kummer isomorphism with trivial
  $`\mathbb{Z}/n` coefficients, given a primitive $`n`th root of unity in $`F`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.muNRep_ρ_apply_eq_self`: $`G_F` acts trivially on
  $`\operatorname{muNRep}(n, F)` when $`F` contains a primitive $`n`th root of unity.
* {forward}`TauCeti.ClassFieldTheory.baer_muNRep`: $`\operatorname{muNRep}(n, F)` is an injective
  {forward_lean}`ZMod n`-module when $`n` is invertible in $`F`.
* {forward}`TauCeti.ClassFieldTheory.kummerClass_eq_galRepOfModuleH1Equiv_kummerCocycleClass`: the
  Kummer class of $`a` is the transported class of $`g \mapsto g \alpha / \alpha`, for any $`n`th
  root $`\alpha` of $`a`.
* {forward}`TauCeti.ClassFieldTheory.kummerClass_eq_zero_iff`: the Kummer class of $`a` vanishes
  exactly when $`a` is an $`n`th power.
* {forward}`TauCeti.ClassFieldTheory.kummerClass_surjective`: every class of
  $`H^1(G_F, \operatorname{muNRep}(n, F))` is a Kummer class.
* {forward}`TauCeti.ClassFieldTheory.muNRepEquivZMod_eq_mul_muNRepEquivZMod_pow`: the chosen-root
  coordinate of $`\zeta` is $`k` times the chosen-root coordinate of $`\zeta^k`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (6.2.1) and the
  display following it, for the Kummer sequence and the Kummer isomorphism.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology

universe u

variable (n : ℕ) (F : Type u) [Field F]

/-! ### The coefficient object $`\mu_n` -/

/-- *The {lean}`n`th roots of unity $`\mu_n(F^s)` of a separable closure, written additively, as a
coefficient object.* An automorphism of the algebraic closure acts through its restriction to
the separable closure, {name}`TauCeti.absoluteGaloisGroupRestrictEquiv`; {name}`galRepOfModuleEquiv`
identifies the underlying module with {lean}`TauCeti.KummerCoeff F n`. -/
abbrev muNRep : GalRep n F :=
  galRepOfModule (ZMod n) F (KummerCoeff F n)

attribute [local instance] TopRep.distribMulAction

variable {n F} in
/-- *$`G_F` acts trivially on $`\mu_n` when {lean}`F` contains a primitive {lean}`n`th root of
unity*, by {name}`TauCeti.smul_kummerCoeff_eq_self` read through {name}`galRepOfModuleEquiv`. -/
theorem muNRep_ρ_apply_eq_self [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (g : Field.absoluteGaloisGroup F) (x : (muNRep n F).V) : (muNRep n F).ρ g x = x := by
  have h := galRepOfModuleEquiv_smul (ZMod n) F (KummerCoeff F n) g
    ((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm x)
  rwa [smul_kummerCoeff_eq_self hζ, AddEquiv.apply_symm_apply, eq_comm] at h

variable {n F} in
/-- *$`\mu_n` is an injective {lean}`ZMod n`-module* for {lean}`n` invertible in {lean}`F`, in the
form of Baer's criterion: $`\mu_n` is then cyclic of order {lean}`n`
({name}`TauCeti.kummerCoeffAddEquivZMod`), and $`\mathbb{Z}/n\mathbb{Z}` is self-injective
({name}`Module.Baer.zmod_self`). Consequently $`\operatorname{Hom}(-, \mu_n)` is exact on the
modules killed by {lean}`n` ({name}`TauCeti.InternalHom.precomp_surjective_of_baer`). -/
theorem baer_muNRep (hn : IsUnit (n : F)) : Module.Baer (ZMod n) (muNRep n F).V :=
  have : NeZero (n : F) := ⟨hn.ne_zero⟩
  have : NeZero n := .of_neZero_natCast F
  Module.Baer.of_addEquiv_zmod
    ((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm.trans (kummerCoeffAddEquivZMod hn))

/-- An element of $`\mu_n` is determined by the root of unity of $`F^s` that it represents. -/
theorem coe_galRepOfModuleEquiv_symm_injective :
    Function.Injective fun x : (muNRep n F).V ↦
      ((((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm x).toMul :
        (SeparableClosure F)ˣ) : SeparableClosure F) :=
  fun _ _ h ↦ (galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm.injective <|
    Additive.toMul.injective <| Subtype.ext <| Units.ext h

variable {n F} in
/-- The root of unity represented by $`i \cdot x` is the {lean}`i`th power of the root represented
by {lean}`x`. -/
theorem coe_galRepOfModuleEquiv_symm_zsmul (x : (muNRep n F).V) (i : ℤ) :
    ((((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm (i • x)).toMul :
        (SeparableClosure F)ˣ) : SeparableClosure F) =
      ((((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm x).toMul :
        (SeparableClosure F)ˣ) : SeparableClosure F) ^ i := by
  rw [map_zsmul, toMul_zsmul, Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val]

/-! ### The Kummer isomorphism on $`\operatorname{muNRep}(n, F)` -/

variable {n}

/-- *The Kummer isomorphism* $`F^\times / (F^\times)^n \simeq_{+} H^1(G_F, \mu_n)` on the
coefficient object {lean}`muNRep n F`, for {lean}`n` invertible in {lean}`F`: the Kummer isomorphism
{name}`TauCeti.kummerIso` followed by {lean}`galRepOfModuleH1Equiv (ZMod n) F (KummerCoeff F n)`. -/
def kummerEquiv (hn : IsUnit (n : F)) :
    Additive (powerClassQuotient Fˣ n) ≃+ continuousCohomology 1 (muNRep n F) :=
  (MulEquiv.toAdditiveLeft (kummerIso F n hn)).trans
    (galRepOfModuleH1Equiv (ZMod n) F (KummerCoeff F n))

/-- {name}`kummerEquiv` is the Kummer isomorphism {name}`TauCeti.kummerIso` transported by
{lean}`galRepOfModuleH1Equiv (ZMod n) F (KummerCoeff F n)`. -/
theorem kummerEquiv_apply (hn : IsUnit (n : F)) (x : Additive (powerClassQuotient Fˣ n)) :
    kummerEquiv F hn x =
      galRepOfModuleH1Equiv (ZMod n) F (KummerCoeff F n)
        (Multiplicative.toAdd (kummerIso F n hn x.toMul)) :=
  (rfl)

/-- *The Kummer class* of a unit {lean}`a` of {lean}`F` in $`H^1(G_F, \mu_n)`, on the coefficient
object {lean}`muNRep n F`, for {lean}`n` invertible in {lean}`F`: the image of the power class of
{lean}`a` under {name}`kummerEquiv`. -/
def kummerClass (hn : IsUnit (n : F)) (a : Fˣ) : continuousCohomology 1 (muNRep n F) :=
  kummerEquiv F hn (Additive.ofMul (powerClassHom Fˣ n a))

/-- The Kummer equivalence sends the power class of {lean}`a` to the Kummer class of {lean}`a`. -/
@[simp]
theorem kummerEquiv_ofMul_mk (hn : IsUnit (n : F)) (a : Fˣ) :
    kummerEquiv F hn (Additive.ofMul (a : powerClassQuotient Fˣ n)) = kummerClass F hn a := by
  rw [kummerClass, powerClassHom_apply]

/-- *The Kummer class is the transported Kummer map*: it is {name}`TauCeti.kummerMap` read through
{lean}`galRepOfModuleH1Equiv (ZMod n) F (KummerCoeff F n)`. -/
theorem kummerClass_eq_galRepOfModuleH1Equiv_kummerMap (hn : IsUnit (n : F)) (a : Fˣ) :
    kummerClass F hn a =
      galRepOfModuleH1Equiv (ZMod n) F (KummerCoeff F n)
        (Multiplicative.toAdd (kummerMap F n hn a)) := by
  rw [← kummerEquiv_ofMul_mk, kummerEquiv_apply, toMul_ofMul, kummerIso_mk]

/-- *The Kummer class of {lean}`a` is represented by $`g \mapsto g \alpha / \alpha`*, transported to
{lean}`muNRep n F`, for any {lean}`n`th root {lean}`α` of {lean}`a` in $`F^s`. -/
theorem kummerClass_eq_galRepOfModuleH1Equiv_kummerCocycleClass (hn : IsUnit (n : F)) {a : Fˣ}
    {α : (SeparableClosure F)ˣ}
    (hα : α ^ n = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a) :
    kummerClass F hn a =
      galRepOfModuleH1Equiv (ZMod n) F (KummerCoeff F n) (kummerCocycleClass hα) := by
  rw [kummerClass_eq_galRepOfModuleH1Equiv_kummerMap, kummerMap_eq_kummerCocycleClass hn hα]

/-- The Kummer class of $`1` is zero. -/
@[simp]
theorem kummerClass_one (hn : IsUnit (n : F)) : kummerClass F hn 1 = 0 := by
  rw [kummerClass, map_one, ofMul_one, map_zero]

/-- *The Kummer class turns products into sums.* -/
@[simp]
theorem kummerClass_mul (hn : IsUnit (n : F)) (a b : Fˣ) :
    kummerClass F hn (a * b) = kummerClass F hn a + kummerClass F hn b := by
  rw [kummerClass, kummerClass, kummerClass, map_mul, ofMul_mul, map_add]

/-- *The Kummer class turns inverses into negatives.* -/
@[simp]
theorem kummerClass_inv (hn : IsUnit (n : F)) (a : Fˣ) :
    kummerClass F hn a⁻¹ = -kummerClass F hn a := by
  rw [kummerClass, kummerClass, map_inv, ofMul_inv, map_neg]

/-- *The Kummer class turns quotients into differences.* -/
@[simp]
theorem kummerClass_div (hn : IsUnit (n : F)) (a b : Fˣ) :
    kummerClass F hn (a / b) = kummerClass F hn a - kummerClass F hn b := by
  rw [kummerClass, kummerClass, kummerClass, map_div, ofMul_div, map_sub]

/-- *The Kummer class turns powers into multiples.* -/
@[simp]
theorem kummerClass_pow (hn : IsUnit (n : F)) (a : Fˣ) (k : ℕ) :
    kummerClass F hn (a ^ k) = k • kummerClass F hn a := by
  rw [kummerClass, kummerClass, map_pow, ofMul_pow, map_nsmul]

/-- *The Kummer class turns integer powers into integer multiples.* -/
@[simp]
theorem kummerClass_zpow (hn : IsUnit (n : F)) (a : Fˣ) (k : ℤ) :
    kummerClass F hn (a ^ k) = k • kummerClass F hn a := by
  rw [kummerClass, kummerClass, map_zpow, ofMul_zpow, map_zsmul]

/-- *The Kummer class of {lean}`a` vanishes exactly when {lean}`a` is an {lean}`n`th power in
{lean}`F`.* -/
theorem kummerClass_eq_zero_iff (hn : IsUnit (n : F)) {a : Fˣ} :
    kummerClass F hn a = 0 ↔ a ∈ powerSubgroup Fˣ n := by
  rw [kummerClass, AddEquivClass.map_eq_zero_iff, ofMul_eq_zero, ← MonoidHom.mem_ker,
    ker_powerClassHom]

/-- *Every class of $`H^1(G_F, \mu_n)` is a Kummer class*, {lean}`n` being invertible in {lean}`F`.
-/
theorem kummerClass_surjective (hn : IsUnit (n : F)) :
    Function.Surjective (kummerClass F hn) := by
  intro y
  obtain ⟨x, rfl⟩ := (kummerEquiv F hn).surjective y
  obtain ⟨a, ha⟩ := powerClassHom_surjective Fˣ n x.toMul
  exact ⟨a, by rw [← kummerEquiv_ofMul_mk, ← powerClassHom_apply, ha, ofMul_toMul]⟩

/-- *The Kummer isomorphism in characteristic zero*, valid for every $`n \ne 0`. This covers every
finite extension {lean}`F` of $`\mathbb{Q}_p` and every exponent, including those divisible by $`p`,
which are units of {lean}`F` but not of its valuation ring. -/
def kummerEquivOfCharZero [CharZero F] (hn : n ≠ 0) :
    Additive (powerClassQuotient Fˣ n) ≃+ continuousCohomology 1 (muNRep n F) :=
  kummerEquiv F (Nat.cast_ne_zero.2 hn).isUnit

/-- The characteristic-zero Kummer isomorphism is {name}`kummerEquiv` at the unit $`(n : F)`. -/
theorem kummerEquivOfCharZero_apply [CharZero F] (hn : n ≠ 0)
    (x : Additive (powerClassQuotient Fˣ n)) :
    kummerEquivOfCharZero F hn x = kummerEquiv F (Nat.cast_ne_zero.2 hn).isUnit x :=
  (rfl)

/-- The characteristic-zero Kummer isomorphism sends the power class of {lean}`a` to the Kummer
class of {lean}`a`. -/
@[simp]
theorem kummerEquivOfCharZero_ofMul_mk [CharZero F] (hn : n ≠ 0) (a : Fˣ) :
    kummerEquivOfCharZero F hn (Additive.ofMul (a : powerClassQuotient Fˣ n)) =
      kummerClass F (Nat.cast_ne_zero.2 hn).isUnit a :=
  kummerEquiv_ofMul_mk F _ a

/-! ### Kummer theory with trivial coefficients -/

section

variable (n) [NeZero n]

attribute [local instance] continuousSMul_trivialFp

/-- *The coefficient identification $`\mu_n \simeq \mathbb{Z}/n` of a primitive root*: a primitive
{lean}`n`th root of unity $`\zeta \in F` identifies $`\mu_n` with the trivial coefficients
$`\mathbb{Z}/n`, sending $`\zeta^i` to the class of $`i`
({forward}`coe_galRepOfModuleEquiv_symm_muNRepEquivTrivialFp_symm_natCast`). It is equivariant
({forward}`muNRepEquivTrivialFp_smul`) because $`G_F` fixes {lean}`ζ` and hence acts trivially on
$`\mu_n`. -/
def muNRepEquivTrivialFp {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    (muNRep n F).V ≃+ (trivialFp n (Field.absoluteGaloisGroup F)).V :=
  have hζu : IsPrimitiveRoot
      (Units.map (algebraMap F (SeparableClosure F)).toMonoidHom
        (Units.mk0 ζ (hζ.ne_zero (NeZero.ne n)))) n :=
    (IsPrimitiveRoot.coe_units_iff.mp hζ).map_of_injective
      (Units.map_injective (algebraMap F (SeparableClosure F)).injective)
  (galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm.trans <|
    hζu.zmodEquivRootsOfUnity.symm.trans (trivialFpEquiv n _).symm.toAddEquiv

/-- The coefficient identification of a primitive root {lean}`ζ` sends $`\zeta^i` to the class of
{lean}`i`: read back in $`\mu_n(F^s)`, the class of {lean}`i` is the image of $`\zeta^i`. -/
theorem coe_galRepOfModuleEquiv_symm_muNRepEquivTrivialFp_symm_natCast {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (i : ℕ) :
    ((((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm ((muNRepEquivTrivialFp n F hζ).symm
        ((trivialFpEquiv n _).symm (i : ZMod n)))).toMul : (SeparableClosure F)ˣ) :
        SeparableClosure F) = algebraMap F (SeparableClosure F) ζ ^ i := by
  simp [muNRepEquivTrivialFp]

variable {n F} in
/-- The additive coordinate on $`\mu_n` selected by the primitive root {lean}`ζ`, sending {lean}`ζ`
to $`1`. -/
def muNRepEquivZMod (ζ : F) (hζ : IsPrimitiveRoot ζ n) : (muNRep n F).V ≃+ ZMod n :=
  (muNRepEquivTrivialFp n F hζ).trans (trivialFpEquiv n _).toAddEquiv

variable {n F} in
/-- The chosen-root coordinate is the trivial-coefficient identification, read in {lean}`ZMod n`. -/
theorem muNRepEquivZMod_apply (ζ : F) (hζ : IsPrimitiveRoot ζ n) (x : (muNRep n F).V) :
    muNRepEquivZMod ζ hζ x = trivialFpEquiv n _ (muNRepEquivTrivialFp n F hζ x) :=
  (rfl)

variable {n F} in
/-- The inverse chosen-root coordinate is the inverse trivial-coefficient identification. -/
theorem muNRepEquivZMod_symm_apply (ζ : F) (hζ : IsPrimitiveRoot ζ n) (c : ZMod n) :
    (muNRepEquivZMod ζ hζ).symm c =
      (muNRepEquivTrivialFp n F hζ).symm ((trivialFpEquiv n _).symm c) :=
  (rfl)

variable {n F} in
/-- The chosen primitive root, as the element of $`\mu_n` with coordinate $`1`. -/
def muNRepGenerator (ζ : F) (hζ : IsPrimitiveRoot ζ n) : (muNRep n F).V :=
  (muNRepEquivZMod ζ hζ).symm 1

variable {n F} in
/-- The chosen primitive root has coordinate $`1`. -/
@[simp]
theorem muNRepEquivZMod_generator (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    muNRepEquivZMod ζ hζ (muNRepGenerator ζ hζ) = 1 := by
  simp only [muNRepGenerator, AddEquiv.apply_symm_apply]

variable {n F} in
/-- The chosen generator {lean}`muNRepGenerator ζ hζ` of $`\mu_n` represents the root {lean}`ζ` of
$`F^s`. -/
@[simp]
theorem coe_galRepOfModuleEquiv_symm_muNRepGenerator {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    ((((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm
        (muNRepGenerator ζ hζ)).toMul : (SeparableClosure F)ˣ) : SeparableClosure F) =
      algebraMap F (SeparableClosure F) ζ := by
  rw [muNRepGenerator, muNRepEquivZMod_symm_apply]
  simpa only [Nat.cast_one, pow_one] using
    coe_galRepOfModuleEquiv_symm_muNRepEquivTrivialFp_symm_natCast n F hζ 1

variable {n F} in
/-- Every element of $`\mu_n` is its chosen-root coordinate times the chosen generator. -/
@[simp]
theorem muNRepEquivZMod_smul_generator {ζ : F} (hζ : IsPrimitiveRoot ζ n) (x : (muNRep n F).V) :
    muNRepEquivZMod ζ hζ x • muNRepGenerator ζ hζ = x := by
  apply (muNRepEquivZMod ζ hζ).injective
  rw [ZMod.map_smul, muNRepEquivZMod_generator, smul_eq_mul, mul_one]

variable {n F} in
/-- The chosen generator of the primitive root $`\zeta^k` is {lean}`k` times the chosen generator of
{lean}`ζ`. -/
theorem muNRepGenerator_pow {ζ : F} (hζ : IsPrimitiveRoot ζ n) {k : ℕ}
    (hζk : IsPrimitiveRoot (ζ ^ k) n) : muNRepGenerator (ζ ^ k) hζk = k • muNRepGenerator ζ hζ := by
  apply coe_galRepOfModuleEquiv_symm_injective n F
  simp only [coe_galRepOfModuleEquiv_symm_muNRepGenerator, ← natCast_zsmul,
    coe_galRepOfModuleEquiv_symm_zsmul, map_pow, zpow_natCast]

variable {n F} in
/-- *The chosen-root coordinate under a change of root*: if $`\zeta^k` is also a primitive root, the
coordinate of {lean}`x` with respect to {lean}`ζ` is {lean}`k` times its coordinate with respect to
$`\zeta^k`. -/
theorem muNRepEquivZMod_eq_mul_muNRepEquivZMod_pow {ζ : F} (hζ : IsPrimitiveRoot ζ n) {k : ℕ}
    (hζk : IsPrimitiveRoot (ζ ^ k) n) (x : (muNRep n F).V) :
    muNRepEquivZMod ζ hζ x = k * muNRepEquivZMod (ζ ^ k) hζk x := by
  conv_lhs => rw [← muNRepEquivZMod_smul_generator hζk x, muNRepGenerator_pow hζ hζk]
  rw [ZMod.map_smul, map_nsmul, muNRepEquivZMod_generator, smul_eq_mul, nsmul_eq_mul, mul_one,
    mul_comm]

/-- The coefficient identification of a primitive root intertwines the action of $`G_F` on $`\mu_n`
with the trivial action on $`\mathbb{Z}/n`. -/
theorem muNRepEquivTrivialFp_smul {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (g : Field.absoluteGaloisGroup F) (x : (muNRep n F).V) :
    muNRepEquivTrivialFp n F hζ (g • x) = g • muNRepEquivTrivialFp n F hζ x := by
  rw [TopRep.distribMulAction_smul, muNRep_ρ_apply_eq_self hζ, smul_trivialFp_V]

/-- The coefficient identification of a primitive root is invariant under the action of $`G_F` on
$`\mu_n`, which is trivial. This is the simp-normal form of {name}`muNRepEquivTrivialFp_smul`. -/
@[simp]
theorem muNRepEquivTrivialFp_ρ_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (g : Field.absoluteGaloisGroup F) (x : (muNRep n F).V) :
    muNRepEquivTrivialFp n F hζ ((muNRep n F).ρ g x) = muNRepEquivTrivialFp n F hζ x := by
  rw [muNRep_ρ_apply_eq_self hζ]

/-- *The coefficient isomorphism $`\mu_n \cong \mathbb{Z}/n` of a primitive root* as coefficient
objects: the identification {name}`muNRepEquivTrivialFp` packaged as an isomorphism of topological
representations, continuous because both sides are discrete and equivariant because $`G_F` acts
trivially on both ({name}`muNRep_ρ_apply_eq_self`). -/
def muNRepIsoTrivialFp {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    muNRep n F ≅ trivialFp n (Field.absoluteGaloisGroup F) where
  hom := ConcreteCategory.ofHom
    ⟨⟨(muNRepEquivTrivialFp n F hζ).toAddMonoidHom.toZModLinearMap n,
      continuous_of_discreteTopology⟩, fun g ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [muNRep_ρ_apply_eq_self hζ, trivialFp_ρ_apply_apply]⟩
  inv := ConcreteCategory.ofHom
    ⟨⟨(muNRepEquivTrivialFp n F hζ).symm.toAddMonoidHom.toZModLinearMap n,
      continuous_of_discreteTopology⟩, fun g ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [muNRep_ρ_apply_eq_self hζ, trivialFp_ρ_apply_apply]⟩
  hom_inv_id := by ext x; exact (muNRepEquivTrivialFp n F hζ).symm_apply_apply x
  inv_hom_id := by ext x; exact (muNRepEquivTrivialFp n F hζ).apply_symm_apply x

/-- The coefficient isomorphism of a primitive root acts on elements as the coefficient
identification {name}`muNRepEquivTrivialFp`. -/
@[simp]
theorem muNRepIsoTrivialFp_hom_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n) (x : (muNRep n F).V) :
    (muNRepIsoTrivialFp n F hζ).hom x = muNRepEquivTrivialFp n F hζ x :=
  (rfl)

/-- The inverse coefficient isomorphism of a primitive root acts on elements as the inverse of the
coefficient identification {name}`muNRepEquivTrivialFp`. -/
@[simp]
theorem muNRepIsoTrivialFp_inv_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (x : (trivialFp n (Field.absoluteGaloisGroup F)).V) :
    (muNRepIsoTrivialFp n F hζ).inv x = (muNRepEquivTrivialFp n F hζ).symm x :=
  (rfl)

/-- *The coefficient transport from $`\mu_n` to trivial $`\mathbb{Z}/n` coefficients in every
degree*: the image of the coefficient isomorphism {name}`muNRepIsoTrivialFp` of the chosen primitive
root under $`H^d(G_F, -)`. The chosen root is identified with {lean}`1 : ZMod n`. -/
def muNRepCohomologyEquivTrivialFp {ζ : F} (hζ : IsPrimitiveRoot ζ n) (d : ℕ) :
    continuousCohomology d (muNRep n F) ≃ₗ[ZMod n] cohomFp n (Field.absoluteGaloisGroup F) d :=
  ((TauCeti.ContinuousCohomology.continuousCohomologyFunctor (ZMod n) _ d).mapIso
    (muNRepIsoTrivialFp n F hζ)).toContinuousLinearEquiv.toLinearEquiv

-- Not `@[simp]`: the transport is the intended normal form, and this lemma unfolds it.
/-- The coefficient transport is the coefficient map
{name (full := TauCeti.ContinuousCohomology.coeffMap)}`coeffMap` of the coefficient isomorphism
{name}`muNRepIsoTrivialFp`. -/
theorem muNRepCohomologyEquivTrivialFp_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n) (d : ℕ)
    (x : continuousCohomology d (muNRep n F)) :
    muNRepCohomologyEquivTrivialFp n F hζ d x =
      TauCeti.ContinuousCohomology.coeffMap (muNRepIsoTrivialFp n F hζ).hom d x :=
  (rfl)

-- Not `@[simp]`: the transport is the intended normal form, and this lemma unfolds it.
/-- The inverse coefficient transport is the coefficient map
{name (full := TauCeti.ContinuousCohomology.coeffMap)}`coeffMap` of the inverse of the coefficient
isomorphism {name}`muNRepIsoTrivialFp`. -/
theorem muNRepCohomologyEquivTrivialFp_symm_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n) (d : ℕ)
    (x : cohomFp n (Field.absoluteGaloisGroup F) d) :
    (muNRepCohomologyEquivTrivialFp n F hζ d).symm x =
      TauCeti.ContinuousCohomology.coeffMap (muNRepIsoTrivialFp n F hζ).inv d x :=
  (rfl)

/-- In degree one, the coefficient transport is the pullback of explicit cocycles along the
coefficient identification {name}`muNRepEquivTrivialFp` of the chosen primitive root. -/
theorem muNRepCohomologyEquivTrivialFp_one_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (x : continuousCohomology 1 (muNRep n F)) :
    muNRepCohomologyEquivTrivialFp n F hζ 1 x =
      (trivialFp n (Field.absoluteGaloisGroup F)).explicitH1AddEquivContinuousCohomologyOfDiscrete
        (explicitMap1 (Field.absoluteGaloisGroup F) (muNRep n F).V
          (Field.absoluteGaloisGroup F) (trivialFp n (Field.absoluteGaloisGroup F)).V
          (ContinuousMulEquiv.refl (Field.absoluteGaloisGroup F)).toContinuousMonoidHom
          (muNRepEquivTrivialFp n F hζ).toAddMonoidHom continuous_of_discreteTopology
          (muNRepEquivTrivialFp_smul n F hζ)
          ((muNRep n F).explicitH1AddEquivContinuousCohomologyOfDiscrete.symm x)) := by
  obtain ⟨y, rfl⟩ := (muNRep n F).explicitH1AddEquivContinuousCohomologyOfDiscrete.surjective x
  rw [AddEquiv.symm_apply_apply, muNRepCohomologyEquivTrivialFp_apply,
    TauCeti.ContinuousCohomology.coeffMap_def]
  exact TopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete_map _ _ _ _ _ (fun _ ↦ rfl) y

/-- In degree two, the coefficient transport is the pullback of explicit cocycles along the
coefficient identification {name}`muNRepEquivTrivialFp` of the chosen primitive root. -/
theorem muNRepCohomologyEquivTrivialFp_two_apply {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (x : continuousCohomology 2 (muNRep n F)) :
    muNRepCohomologyEquivTrivialFp n F hζ 2 x =
      (trivialFp n (Field.absoluteGaloisGroup F)).explicitH2AddEquivContinuousCohomologyOfDiscrete
        (explicitMap2 (Field.absoluteGaloisGroup F) (muNRep n F).V
          (Field.absoluteGaloisGroup F) (trivialFp n (Field.absoluteGaloisGroup F)).V
          (ContinuousMulEquiv.refl (Field.absoluteGaloisGroup F)).toContinuousMonoidHom
          (muNRepEquivTrivialFp n F hζ).toAddMonoidHom continuous_of_discreteTopology
          (muNRepEquivTrivialFp_smul n F hζ)
          ((muNRep n F).explicitH2AddEquivContinuousCohomologyOfDiscrete.symm x)) := by
  obtain ⟨y, rfl⟩ := (muNRep n F).explicitH2AddEquivContinuousCohomologyOfDiscrete.surjective x
  rw [AddEquiv.symm_apply_apply, muNRepCohomologyEquivTrivialFp_apply,
    TauCeti.ContinuousCohomology.coeffMap_def]
  exact TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_map _ _ _ _ _ (fun _ ↦ rfl) y

/-- Given a primitive {lean}`n`th root of unity in {lean}`F`, the Kummer isomorphism identifies the
{lean}`n`th-power classes with $`H^1(G_F, \mathbb{Z}/n)` for the trivial action. The coefficient
identification sends the chosen root to {lean}`1 : ZMod n`. No finiteness assumption is required. -/
def kummerEquivTrivialFp {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    Additive (powerClassQuotient Fˣ n) ≃+ cohomFp n (Field.absoluteGaloisGroup F) 1 := by
  have := hζ.neZero'
  exact (kummerEquiv F (NeZero.ne (n : F)).isUnit).trans
    (muNRepCohomologyEquivTrivialFp n F hζ 1).toAddEquiv

/-- The trivial-coefficient Kummer equivalence sends the power class of {lean}`a` to its $`\mu_n`
Kummer class transported by the coefficient identification determined by the chosen root. -/
@[simp]
theorem kummerEquivTrivialFp_ofMul_mk {ζ : F} (hζ : IsPrimitiveRoot ζ n) (a : Fˣ) :
    kummerEquivTrivialFp n F hζ (Additive.ofMul (a : powerClassQuotient Fˣ n)) =
      muNRepCohomologyEquivTrivialFp n F hζ 1 (kummerClass F hζ.neZero'.out.isUnit a) := by
  rw [kummerEquivTrivialFp, AddEquiv.trans_apply, kummerEquiv_ofMul_mk,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]

/-- If {lean}`F` contains a primitive {lean}`n`th root, the cardinality of $`H^1(G_F, \mathbb{Z}/n)`
equals the number of {lean}`n`th-power classes. This equality of {name}`Nat.card` also holds when
both groups are infinite; it does not assert finiteness. -/
theorem natCard_cohomFp_one_absoluteGaloisGroup_of_isPrimitiveRoot
    {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    Nat.card (cohomFp n (Field.absoluteGaloisGroup F) 1) =
      Nat.card (powerClassQuotient Fˣ n) :=
  (Nat.card_congr (kummerEquivTrivialFp n F hζ).toEquiv).symm.trans
    (Nat.card_congr Additive.toMul)

end

end TauCeti.ClassFieldTheory
