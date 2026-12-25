/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Contraction
public import TauCeti.RingTheory.MilnorK.SteinbergPairing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Brauer symbol on $`K_2` of a field

Let $`K` be a field and $`\zeta \in K` a primitive $`n`-th root of unity, so that $`n` is invertible
in $`K`. The Kummer-cup Brauer class $`\operatorname{kummerBrauerClass}(\zeta, h\zeta, a, b)` is the
image in $`\operatorname{Br} K` of the cup product of the Kummer classes of $`a` and $`b`, taken
along the coefficient pairing $`\mu_n \times \mu_n \to \mu_n`,
$`\zeta^i, \zeta^j \mapsto \zeta^{i j}`, selected by $`\zeta` (the root contraction
$`\operatorname{kummerContraction}(\zeta, h\zeta)` on pure tensors), followed by the inclusion
$`H^2(K, \mu_n) \to \operatorname{Br} K`. It is bimultiplicative and satisfies the Steinberg
relation, so it descends along the Matsumoto presentation $`\operatorname{SymbolGroup}(K)` of
$`K_2(K)` to the *Brauer symbol*

$`\operatorname{brauerSymbol}(\zeta, h\zeta) : K_2(K) \to \operatorname{Br} K`,
$`\{a, b\} \mapsto \operatorname{kummerBrauerClass}(\zeta, h\zeta, a, b)`,

with the first symbol entry as the first cup factor. Its values are $`n`-torsion, so it factors
through $`K_2(K)/n` ({forward (full := TauCeti.ClassFieldTheory.brauerSymbolMod)}`brauerSymbolMod`),
and it is the only additive map with these values on symbols, on $`K_2(K)` and on $`K_2(K)/n` alike.
Through the identification {forward_lean (ns := TauCeti.ClassFieldTheory)}`brauerGroupEquivBr` of
the Brauer group of central simple algebras with $`\operatorname{Br} K`, it also gives an algebraic
Brauer class ({forward (full := TauCeti.ClassFieldTheory.brauerSymbolClass)}`brauerSymbolClass`).

The Brauer symbol depends on $`\zeta`: if $`\zeta^k` is another primitive $`n`-th root of unity and
{forward_lean (ns := TauCeti.ClassFieldTheory)}`k * l ≡ 1 [MOD n]`, then
$`\beta_{\zeta^k} = l \cdot \beta_{\zeta}`
({forward (full := TauCeti.ClassFieldTheory.brauerSymbol_pow_eq_nsmul)}`brauerSymbol_pow_eq_nsmul`),
that is, replacing $`\zeta` by $`\zeta^u` multiplies the Brauer symbol by $`u^{-1}` in
$`(\mathbb{Z}/n)^x`. It is natural in field extensions $`L/K`, with the root transported to $`L`:
base change of Brauer classes after $`\beta_{\zeta}` is $`\beta_{\zeta}` of $`L` after
$`K_2(K) \to K_2(L)`
({forward (full := TauCeti.ClassFieldTheory.brBaseChange_brauerSymbol)}`brBaseChange_brauerSymbol`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.brauerSymbol`: the Brauer symbol
  $`K_2(K) \to \operatorname{Br} K` of $`\zeta`.
* {forward}`TauCeti.ClassFieldTheory.brauerSymbolMod`: its factorization through $`K_2(K)/n`.
* {forward}`TauCeti.ClassFieldTheory.brauerSymbolClass`: the Brauer symbol read in the Brauer group
  of central simple algebras.

## Main results

* {forward}`TauCeti.ClassFieldTheory.isSteinbergPairing_kummerBrauerClass`: the Kummer-cup Brauer
  class is a Steinberg pairing.
* {forward}`TauCeti.ClassFieldTheory.brauerSymbol_symbol`:
  $`\beta_{\zeta}(\{a, b\}) = \operatorname{kummerBrauerClass}(\zeta, h\zeta, a, b)`.
* {forward}`TauCeti.ClassFieldTheory.nsmul_brauerSymbol_eq_zero`,
  {forward}`TauCeti.ClassFieldTheory.nsmul_brauerSymbolMod_eq_zero`: the Brauer symbol is
  $`n`-torsion.
* {forward}`TauCeti.ClassFieldTheory.eq_brauerSymbol`,
  {forward}`TauCeti.ClassFieldTheory.eq_brauerSymbolMod`: uniqueness from the values on symbols.
* {forward}`TauCeti.ClassFieldTheory.brauerSymbol_pow_eq_nsmul`,
  {forward}`TauCeti.ClassFieldTheory.brauerSymbolMod_pow_eq_nsmul`: the root-change formula.
* {forward}`TauCeti.ClassFieldTheory.brBaseChange_brauerSymbol`,
  {forward}`TauCeti.ClassFieldTheory.brBaseChange_brauerSymbolMod`: naturality in field extensions.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, 6.10.1 and Remark 6.10.4,
  pp. 242–243.
* J.-P. Serre, _Local Fields_, Chapter XIV, §2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open SymbolGroup

universe u v

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)

/-- The Kummer-cup Brauer class is a Steinberg pairing on $`K^x`: it is bimultiplicative and
vanishes on $`(a, b)` with $`a + b = 1`. -/
theorem isSteinbergPairing_kummerBrauerClass : IsSteinbergPairing (kummerBrauerClass ζ hζ) where
  map_mul_left := kummerBrauerClass_mul_left ζ hζ
  map_mul_right := kummerBrauerClass_mul_right ζ hζ
  map_one_left := kummerBrauerClass_one_left ζ hζ
  map_one_right := kummerBrauerClass_one_right ζ hζ
  map_add_eq_one _ _ := kummerBrauerClass_eq_zero_of_add_eq_one ζ hζ

/-! ### The Brauer symbol on $`K_2` -/

/-- *The Brauer symbol* $`\beta_{\zeta} : K_2(K) \to \operatorname{Br} K` of a primitive
{lean}`n`-th root of unity {lean}`ζ`: the descent along the Matsumoto presentation
{lean}`SymbolGroup K` of $`K_2(K)` of the Kummer-cup Brauer class, so that $`\{a, b\}` goes to the
Brauer class of the cup of the Kummer classes of $`a` and $`b` along the pairing selected by
{lean}`ζ`, in this order. -/
def brauerSymbol : SymbolGroup K →+ Br K :=
  (lift _ (isSteinbergPairing_kummerBrauerClass ζ hζ)).toAddMonoidHom

/-- The Brauer symbol sends $`\{a, b\}` to the Kummer-cup Brauer class of $`(a, b)`. -/
@[simp]
theorem brauerSymbol_symbol (a b : Kˣ) :
    brauerSymbol ζ hζ (symbol a b) = kummerBrauerClass ζ hζ a b := by
  rw [brauerSymbol, LinearMap.toAddMonoidHom_coe, lift_symbol]

/-- *Uniqueness of the Brauer symbol*: an additive map $`K_2(K) \to \operatorname{Br} K` sending
every symbol $`\{a, b\}` to the Kummer-cup Brauer class of $`(a, b)` is the Brauer symbol. -/
theorem eq_brauerSymbol {f : SymbolGroup K →+ Br K}
    (hf : ∀ a b : Kˣ, f (symbol a b) = kummerBrauerClass ζ hζ a b) : f = brauerSymbol ζ hζ :=
  addMonoidHom_ext fun a b ↦ by rw [hf, brauerSymbol_symbol]

/-- The values of the Brauer symbol are {lean}`n`-torsion. -/
@[simp]
theorem nsmul_brauerSymbol_eq_zero (x : SymbolGroup K) : n • brauerSymbol ζ hζ x = 0 := by
  induction x using SymbolGroup.induction_on with
  | symbol a b => rw [brauerSymbol_symbol, nsmul_kummerBrauerClass_eq_zero]
  | add x y hx hy => rw [map_add, nsmul_add, hx, hy, add_zero]

/-- The Brauer symbol vanishes on $`n \cdot K_2(K)`. -/
@[simp]
theorem brauerSymbol_nsmul (x : SymbolGroup K) : brauerSymbol ζ hζ (n • x) = 0 := by
  rw [map_nsmul, nsmul_brauerSymbol_eq_zero]

/-! ### The Brauer symbol on $`K_2 / n` -/

/-- *The Brauer symbol on $`K_2(K)/n`*: the factorization of {lean}`brauerSymbol ζ hζ`, which
vanishes on $`n \cdot K_2(K)`, through the reduction $`K_2(K) \to K_2(K)/n`. Its values are
{lean}`n`-torsion ({forward}`nsmul_brauerSymbolMod_eq_zero`). -/
def brauerSymbolMod : QuotSMulTop (n : ℤ) (SymbolGroup K) →+ Br K :=
  -- `Br K` carries the `ℤ`-module structure of continuous cohomology, while `SymbolGroup.lift`
  -- produces a map that is linear for the `ℤ`-module structure of the additive group.
  letI : Module ℤ (Br K) := AddCommGroup.toIntModule _
  (Submodule.liftQ _ (lift _ (isSteinbergPairing_kummerBrauerClass ζ hζ)) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    rw [LinearMap.mem_ker, LinearMap.map_smul, natCast_zsmul]
    exact nsmul_brauerSymbol_eq_zero ζ hζ y)).toAddMonoidHom

/-- The Brauer symbol on $`K_2(K)/n` evaluated on the reduction of {lean}`x` is the Brauer symbol of
{lean}`x`. -/
@[simp]
theorem brauerSymbolMod_mk (x : SymbolGroup K) :
    brauerSymbolMod ζ hζ (Submodule.Quotient.mk x) = brauerSymbol ζ hζ x :=
  (rfl)

/-- The values of the Brauer symbol on $`K_2(K)/n` are {lean}`n`-torsion. -/
@[simp]
theorem nsmul_brauerSymbolMod_eq_zero (x : QuotSMulTop (n : ℤ) (SymbolGroup K)) :
    n • brauerSymbolMod ζ hζ x = 0 := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [brauerSymbolMod_mk, nsmul_brauerSymbol_eq_zero]

/-- *Uniqueness of the Brauer symbol on $`K_2(K)/n`*: an additive map
$`K_2(K)/n \to \operatorname{Br} K` sending the reduction of every symbol $`\{a, b\}` to the
Kummer-cup Brauer class of $`(a, b)` is the Brauer symbol. -/
theorem eq_brauerSymbolMod {f : QuotSMulTop (n : ℤ) (SymbolGroup K) →+ Br K}
    (hf : ∀ a b : Kˣ, f (Submodule.Quotient.mk (symbol a b)) = kummerBrauerClass ζ hζ a b) :
    f = brauerSymbolMod ζ hζ := by
  have h := eq_brauerSymbol ζ hζ (f := f.comp (Submodule.mkQ _).toAddMonoidHom) hf
  refine AddMonoidHom.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [brauerSymbolMod_mk, ← h, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    Submodule.mkQ_apply]

/-! ### The algebraic Brauer class -/

/-- The Brauer symbol read in the Brauer group of central simple algebras over {lean}`K`, through
the identification {lean}`brauerGroupEquivBr K` of that group with {lean}`Br K`. -/
def brauerSymbolClass : SymbolGroup K →+ Additive (BrauerGroup.{u, u} K) :=
  (brauerGroupEquivBr K).symm.toAddMonoidHom.comp (brauerSymbol ζ hζ)

/-- The identification {lean}`brauerGroupEquivBr K` sends the algebraic Brauer class of {lean}`x` to
the Brauer symbol of {lean}`x`. -/
@[simp]
theorem brauerGroupEquivBr_brauerSymbolClass (x : SymbolGroup K) :
    brauerGroupEquivBr K (brauerSymbolClass ζ hζ x) = brauerSymbol ζ hζ x := by
  rw [brauerSymbolClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]

/-! ### Changing the root -/

section RootChange

variable {ζ} {k : ℕ} (hζk : IsPrimitiveRoot (ζ ^ k) n)

/-- *The Brauer symbol under a change of root*: {lean}`k` times the Brauer symbol of $`\zeta^k` is
the Brauer symbol of {lean}`ζ`. -/
theorem nsmul_brauerSymbol_pow (x : SymbolGroup K) :
    k • brauerSymbol (ζ ^ k) hζk x = brauerSymbol ζ hζ x := by
  induction x using SymbolGroup.induction_on with
  | symbol a b => rw [brauerSymbol_symbol, brauerSymbol_symbol, nsmul_kummerBrauerClass_pow hζ hζk]
  | add x y hx hy => rw [map_add, nsmul_add, hx, hy, map_add]

/-- *The Brauer symbol of $`\zeta^u` is $`u^{-1}` times that of {lean}`ζ`*: if {lean}`l` is an
inverse of {lean}`k` modulo {lean}`n`, the Brauer symbol of $`\zeta^k` is {lean}`l` times the Brauer
symbol of {lean}`ζ`. -/
theorem brauerSymbol_pow_eq_nsmul {l : ℕ} (hkl : k * l ≡ 1 [MOD n]) (x : SymbolGroup K) :
    brauerSymbol (ζ ^ k) hζk x = l • brauerSymbol ζ hζ x := by
  rw [← nsmul_brauerSymbol_pow hζ hζk, smul_smul, mul_comm,
    nsmul_eq_nsmul_of_modEq hkl (nsmul_brauerSymbol_eq_zero (ζ ^ k) hζk x), one_smul]

/-- *The Brauer symbol of $`\zeta^u` on $`K_2(K)/n` is $`u^{-1}` times that of {lean}`ζ`*: if
{lean}`l` is an inverse of {lean}`k` modulo {lean}`n`, the Brauer symbol of $`\zeta^k` on
$`K_2(K)/n` is {lean}`l` times that of {lean}`ζ`. -/
theorem brauerSymbolMod_pow_eq_nsmul {l : ℕ} (hkl : k * l ≡ 1 [MOD n])
    (x : QuotSMulTop (n : ℤ) (SymbolGroup K)) :
    brauerSymbolMod (ζ ^ k) hζk x = l • brauerSymbolMod ζ hζ x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [brauerSymbolMod_mk, brauerSymbolMod_mk, brauerSymbol_pow_eq_nsmul hζ hζk hkl]

end RootChange

/-! ### Naturality in field extensions -/

variable (L : Type v) [Field L] [Algebra K L]

/-- *Naturality of the Brauer symbol*: for a field extension $`L/K`, base change {lean}`Br K → Br L`
after the Brauer symbol of {lean}`ζ` is the Brauer symbol of the image of {lean}`ζ` in {lean}`L`
after the map $`K_2(K) \to K_2(L)`. -/
theorem brBaseChange_brauerSymbol (x : SymbolGroup K) :
    brBaseChange K L (brauerSymbol ζ hζ x) =
      brauerSymbol (algebraMap K L ζ) (hζ.map_of_injective (algebraMap K L).injective)
        (SymbolGroup.map (algebraMap K L) x) := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    rw [brauerSymbol_symbol, brBaseChange_kummerBrauerClass, map_symbol, brauerSymbol_symbol,
      RingHom.toMonoidHom_eq_coe]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- *Naturality of the Brauer symbol on $`K_2(K)/n`*: for a field extension $`L/K`, base change
{lean}`Br K → Br L` after the Brauer symbol of {lean}`ζ` on $`K_2(K)/n` is the Brauer symbol of the
image of {lean}`ζ` in {lean}`L` on $`K_2(L)/n` after the map $`K_2(K)/n \to K_2(L)/n`. -/
theorem brBaseChange_brauerSymbolMod (x : QuotSMulTop (n : ℤ) (SymbolGroup K)) :
    brBaseChange K L (brauerSymbolMod ζ hζ x) =
      brauerSymbolMod (algebraMap K L ζ) (hζ.map_of_injective (algebraMap K L).injective)
        (QuotSMulTop.map (n : ℤ) (SymbolGroup.map (algebraMap K L)) x) := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [QuotSMulTop.map_apply_mk, brauerSymbolMod_mk, brauerSymbolMod_mk,
    brBaseChange_brauerSymbol]

end TauCeti.ClassFieldTheory
