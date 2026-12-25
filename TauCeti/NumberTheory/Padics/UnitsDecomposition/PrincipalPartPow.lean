/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import scripts.DocRoles

set_option doc.verso true

/-!
# $`p`-adic powers of the principal part of a $`p`-adic unit

Put $`q = p` for odd $`p` and $`q = 4` for $`p = 2`. Every unit $`x \in \mathbb{Z}_p^x` is uniquely
$`x = \omega(x) \langle x\rangle` with $`\omega(x)` a root of unity, the value of
{name}`TauCeti.padicUnitsSection` $`p` at $`x \bmod q`, and
$`\langle x\rangle \in 1 + q\mathbb{Z}_p`. The logarithmic isomorphism
{name}`TauCeti.unitsPrincipalLogEquiv` $`p : 1 + q\mathbb{Z}_p \simeq_{t*} \mathbb{Z}_p` makes
$`1 + q\mathbb{Z}_p` a $`\mathbb{Z}_p`-module, so $`\langle x\rangle` has a power
$`\langle x\rangle^a` for every $`a \in \mathbb{Z}_p`. As a function of
$`x` this is the continuous homomorphism

{forward}`TauCeti.padicUnitsPrincipalPartPow`
$`p\ a : \mathbb{Z}_p^\times \to_* \mathbb{Z}_p^\times`,  $`x \mapsto \langle x\rangle^a`,

which the decomposition {name}`TauCeti.padicIntUnitsEquivZModUnitsProd`
$`p : \mathbb{Z}_p^\times \simeq_{t*} (\mathbb{Z}/q\mathbb{Z})^\times \times \mathbb{Z}_p` sends to
$`(1, a s)` when $`x` goes to $`(\delta, s)`
({forward}`TauCeti.padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow`). For $`a = 1` it is
the principal part itself, $`x = \omega(x) \langle x\rangle`
({forward}`TauCeti.padicUnitsSection_mul_padicUnitsPrincipalPartPow_one`), and for an integer $`a`
it is the ordinary power of $`\langle x\rangle`.

Composed with a character $`\chi` with values in $`\mathbb{Z}_p^x`, such as the cyclotomic
character, this gives the characters $`\langle\chi\rangle^a`, in terms of which the continuous
characters of $`\operatorname{Gal}(\mathbb{Q}^{\mathrm{alg}}/\mathbb{Q})` with values in
$`\mathbb{Z}_p^x` are described.

## Main declarations

* {forward}`TauCeti.padicUnitsPrincipalPartPow` $`p` $`a`: the homomorphism
  $`x \mapsto \langle x\rangle^a`, with its coordinates
  {forward}`TauCeti.padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow`,
  {forward}`TauCeti.padicUnitsPrincipalPartPow_mem_unitsPrincipal` and
  {forward}`TauCeti.continuous_padicUnitsPrincipalPartPow`.
* {forward}`TauCeti.padicUnitsSection_mul_padicUnitsPrincipalPartPow_one`:
  $`x = \omega(x) \langle x\rangle`, and
  {forward}`TauCeti.padicUnitsPrincipalPartPow_one_apply_of_mem`: $`\langle x\rangle = x` on
  $`1 + q\mathbb{Z}_p`.
* {forward}`TauCeti.padicUnitsPrincipalPartPow_zero`,
  {forward}`TauCeti.padicUnitsPrincipalPartPow_add`,
  {forward}`TauCeti.padicUnitsPrincipalPartPow_comp`,
  {forward}`TauCeti.padicUnitsPrincipalPartPow_intCast`: the exponent laws.

## References

* G. Faltings, _Endlichkeitssätze für abelsche Varietäten über Zahlkörpern_, Invent. Math. 73
  (1983), §4, p. 360, for the notation $`\langle x\rangle`.
* L. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., §5.1.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- *The {lean}`a`-th power of the principal part of a {lean}`p`-adic unit*,
$`x \mapsto \langle x\rangle^a` for $`a \in \mathbb{Z}_p`. Here $`x = \omega(x) \langle x\rangle`
with $`\omega(x)` a root of unity and $`\langle x\rangle \in 1 + q\mathbb{Z}_p`, $`q = p` for odd
{lean}`p` and $`q = 4` for $`p = 2`, and the power is taken in the $`\mathbb{Z}_p`-module structure
that the logarithmic isomorphism
{lean}`TauCeti.unitsPrincipalLogEquiv p` $`: 1 + q\mathbb{Z}_p \simeq_{t*} \mathbb{Z}_p` gives
$`1 + q\mathbb{Z}_p`. -/
noncomputable def padicUnitsPrincipalPartPow (a : ℤ_[p]) : ℤ_[p]ˣ →* ℤ_[p]ˣ :=
  (unitsPrincipal p (padicUnitsDepth p)).subtype.comp <|
    (unitsPrincipalLogEquiv p).symm.toMulEquiv.toMonoidHom.comp <|
      (AddMonoidHom.mulLeft a).toMultiplicative.comp <|
        (MonoidHom.snd _ _).comp (padicIntUnitsEquivZModUnitsProd p).toMulEquiv.toMonoidHom

variable {p}

/-- $`\langle x\rangle^a` is the principal unit with logarithmic coordinate $`a s`, where $`s` is
the logarithmic coordinate of {lean}`x`. -/
theorem padicUnitsPrincipalPartPow_apply (a : ℤ_[p]) (x : ℤ_[p]ˣ) :
    padicUnitsPrincipalPartPow p a x = ((unitsPrincipalLogEquiv p).symm
      (.ofAdd (a * (padicIntUnitsEquivZModUnitsProd p x).2.toAdd)) : ℤ_[p]ˣ) :=
  (rfl)

/-- *The coordinates of $`\langle x\rangle^a`.* If the decomposition
$`\mathbb{Z}_p^\times \simeq_{t*} (\mathbb{Z}/q\mathbb{Z})^\times \times \mathbb{Z}_p` sends
{lean}`x` to $`(\delta, s)`, it sends $`\langle x\rangle^a` to $`(1, a s)`. -/
@[simp]
theorem padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow (a : ℤ_[p]) (x : ℤ_[p]ˣ) :
    padicIntUnitsEquivZModUnitsProd p (padicUnitsPrincipalPartPow p a x) =
      (1, .ofAdd (a * (padicIntUnitsEquivZModUnitsProd p x).2.toAdd)) := by
  rw [← (padicIntUnitsEquivZModUnitsProd p).apply_symm_apply
    (1, .ofAdd (a * (padicIntUnitsEquivZModUnitsProd p x).2.toAdd)),
    padicIntUnitsEquivZModUnitsProd_symm_apply, map_one, one_mul,
    padicUnitsPrincipalPartPow_apply]

/-- $`\langle x\rangle^a` is a principal unit, in $`1 + q\mathbb{Z}_p`. -/
theorem padicUnitsPrincipalPartPow_mem_unitsPrincipal (a : ℤ_[p]) (x : ℤ_[p]ˣ) :
    padicUnitsPrincipalPartPow p a x ∈ unitsPrincipal p (padicUnitsDepth p) := by
  rw [padicUnitsPrincipalPartPow_apply]
  exact SetLike.coe_mem _

/-- $`x \mapsto \langle x\rangle^a` is continuous. -/
theorem continuous_padicUnitsPrincipalPartPow (a : ℤ_[p]) :
    Continuous (padicUnitsPrincipalPartPow p a) := by
  rw [funext (padicUnitsPrincipalPartPow_apply a)]
  exact continuous_subtypeVal.comp <| (unitsPrincipalLogEquiv p).symm.continuous.comp <|
    continuous_ofAdd.comp <| continuous_const.mul <| continuous_toAdd.comp <|
      continuous_snd.comp (padicIntUnitsEquivZModUnitsProd p).continuous

/-- *$`x = \omega(x) \langle x\rangle`*: a unit is the product of the root of unity
$`\omega(x \bmod q)` and its principal part $`\langle x\rangle = \langle x\rangle^1`. -/
theorem padicUnitsSection_mul_padicUnitsPrincipalPartPow_one (x : ℤ_[p]ˣ) :
    padicUnitsSection p (PadicInt.unitsToZModPow (padicUnitsDepth p) x) *
      padicUnitsPrincipalPartPow p 1 x = x :=
  (padicIntUnitsEquivZModUnitsProd p).injective <| by simp [Prod.ext_iff]

/-- On principal units $`x \in 1 + q\mathbb{Z}_p`, the principal part is the identity:
$`\langle x\rangle = x`.
-/
@[simp]
theorem padicUnitsPrincipalPartPow_one_apply_of_mem {x : ℤ_[p]ˣ}
    (hx : x ∈ unitsPrincipal p (padicUnitsDepth p)) : padicUnitsPrincipalPartPow p 1 x = x := by
  simpa [unitsToZModPow_eq_one_iff.2 hx] using
    padicUnitsSection_mul_padicUnitsPrincipalPartPow_one x

/-- $`\langle x\rangle^0 = 1`. -/
@[simp]
theorem padicUnitsPrincipalPartPow_zero : padicUnitsPrincipalPartPow p 0 = 1 :=
  MonoidHom.ext fun x ↦ (padicIntUnitsEquivZModUnitsProd p).injective <| by simp

/-- $`\langle x\rangle^{a + b} = \langle x\rangle^a \langle x\rangle^b`. -/
theorem padicUnitsPrincipalPartPow_add (a b : ℤ_[p]) :
    padicUnitsPrincipalPartPow p (a + b) =
      padicUnitsPrincipalPartPow p a * padicUnitsPrincipalPartPow p b :=
  MonoidHom.ext fun x ↦ (padicIntUnitsEquivZModUnitsProd p).injective <| by
    simp only [padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow, MonoidHom.mul_apply,
      map_mul, Prod.mk_mul_mk, mul_one, add_mul, ofAdd_add]

/-- $`\langle\langle x\rangle^b\rangle^a = \langle x\rangle^{a b}`. -/
@[simp]
theorem padicUnitsPrincipalPartPow_comp (a b : ℤ_[p]) :
    (padicUnitsPrincipalPartPow p a).comp (padicUnitsPrincipalPartPow p b) =
      padicUnitsPrincipalPartPow p (a * b) :=
  MonoidHom.ext fun x ↦ (padicIntUnitsEquivZModUnitsProd p).injective <| by simp [mul_assoc]

/-- For an integer {lean}`k`, $`\langle x\rangle^k` is the ordinary {lean}`k`-th power of
$`\langle x\rangle`. -/
theorem padicUnitsPrincipalPartPow_intCast (k : ℤ) :
    padicUnitsPrincipalPartPow p k = padicUnitsPrincipalPartPow p 1 ^ k :=
  MonoidHom.ext fun x ↦ (padicIntUnitsEquivZModUnitsProd p).injective <| by
    simp only [padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow, MonoidHom.zpow_apply,
      map_zpow, Prod.pow_mk, one_zpow, one_mul, ofAdd_toAdd, Prod.mk.injEq, true_and]
    rw [← ofAdd_toAdd (_ ^ k), toAdd_zpow, zsmul_eq_mul]

end TauCeti
