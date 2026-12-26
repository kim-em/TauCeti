/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Algebra.AddCircle
import TauCeti.Data.ZMod.OrderOf
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{Z}/k` and the $`k`-th roots of unity

A primitive $`k`-th root of unity in a commutative monoid generates the group $`\mu_k` of all
$`k`-th roots of unity as soon as that group is cyclic (as it is over any domain), so $`\mu_k` has
exactly $`k` elements and Mathlib's {name}`zmodAddEquivOfGenerator` identifies $`\mathbb{Z}/k` with
the whole of $`\mu_k`.

Mathlib has {name}`IsPrimitiveRoot.zmodEquivZPowers`, which identifies $`\mathbb{Z}/k` with the
powers of a primitive root in a commutative ring, and proves that the powers exhaust $`\mu_k` over a
domain ({name}`IsPrimitiveRoot.zpowers_eq`), but not the composite, which is what a consumer phrased
in terms of $`\mu_k` rather than a chosen generator needs.

Independently of any primitive root, $`\mu_k` of any commutative monoid is killed by $`k`, so
written additively it is a {forward_lean}`ZMod k`-module.

Conversely, $`\mathbb{Z}/n` written multiplicatively is itself a group of $`n`-th roots of unity:
$`\operatorname{ofAdd}(1)` is a primitive $`n`-th root of unity, and the group is cyclic, so
{forward_lean}`Multiplicative (ZMod n)` has enough $`n`-th roots of unity in the sense of Mathlib's
duality theory for finite abelian groups. This is what lets that theory serve the groups killed by
$`n`, whose characters with values in $`\mathbb{Z}/n` are their additive homomorphisms to
{forward_lean}`ZMod n`.

## Main results

* {forward}`TauCeti.nsmul_additive_rootsOfUnity_eq_zero`: $`k` kills $`\mu_k`, written additively,
  so that it is a {forward_lean}`ZMod k`-module.
* {forward}`TauCeti.ZMod.isPrimitiveRoot_ofAdd_one`: $`\operatorname{ofAdd}(1)` is a primitive
  $`n`-th root of unity in {forward_lean}`Multiplicative (ZMod n)`.
* {forward}`TauCeti.instHasEnoughRootsOfUnityMultiplicativeZMod`:
  {forward_lean}`Multiplicative (ZMod n)` has enough $`n`-th roots of unity.
* {forward}`TauCeti.hasEnoughRootsOfUnity_multiplicative_zmod_exponent`:
  {forward_lean}`Multiplicative (ZMod n)` has enough $`e`-th roots of unity for the exponent $`e` of
  any additive monoid killed by $`n`.
* {forward}`TauCeti.hasEnoughRootsOfUnity_multiplicative_pi_zmod_exponent`: enough $`n`-th roots of
  unity suffice for the exponent of any finite product of {forward_lean}`ZMod n`.
* {forward}`HasEnoughRootsOfUnity.two_of_two_lt`: above level two, enough roots of unity for the
  exponent of $`(\mathbb{Z}/n)^x` include the square roots of unity.
* {forward}`HasEnoughRootsOfUnity.neZero_two_of_two_lt`: hence $`2 \ne 0` in such a domain.
* {forward}`IsPrimitiveRoot.natCard_rootsOfUnity_of_isCyclic`: a cyclic $`\mu_k` containing a
  primitive $`k`-th root has $`k` elements.
* {forward}`IsPrimitiveRoot.zpowers_eq_of_isCyclic`: a primitive $`k`-th root generates $`\mu_k`
  once $`\mu_k` is cyclic.
* {forward}`IsPrimitiveRoot.mem_zmultiples_ofMul_of_isCyclic`: the same generation statement in
  $`\operatorname{Additive}(\mu_k)`.
* {forward}`IsPrimitiveRoot.zmodEquivRootsOfUnity`:
  $`\mathbb{Z}/k \simeq_{+} \operatorname{Additive}(\mu_k)`, given a primitive $`k`-th root and a
  cyclic $`\mu_k`.
* {forward}`IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_intCast` and
  {forward}`IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast`: it sends $`i` to $`\zeta^i`.
* {forward}`IsPrimitiveRoot.zmodEquivRootsOfUnity_symm_apply_zpow` and
  {forward}`IsPrimitiveRoot.zmodEquivRootsOfUnity_symm_apply_pow`: its inverse sends $`\zeta^i` back
  to $`i`.
* {forward}`IsPrimitiveRoot.pow_eq_pow_iff_natCast_eq`: for a primitive $`k`-th root of unity
  $`\zeta` in a monoid ($`k \ne 0`),
  $`\zeta^a = \zeta^b \iff (a : \operatorname{ZMod}(k)) = (b : \operatorname{ZMod}(k))`.
* {forward}`IsPrimitiveRoot.zpow_eq_zpow_iff_intCast_eq`: the same for integer powers in a
  commutative division monoid.
* {forward}`IsPrimitiveRoot.zpow_eq_zpow_iff_ratAddCircle`: equivalently, $`\zeta^a = \zeta^b` if
  and only if $`a / k = b / k` in $`\mathbb{Q}/\mathbb{Z}`.
* {forward}`IsPrimitiveRoot.exists_pow_eq_of_isUnit`: for $`n \ne 0`, every unit of
  {forward_lean}`ZMod n` is a power of a primitive root modulo $`n`.
* {forward}`IsPrimitiveRoot.coprime_of_natCast`: a primitive root $`b` modulo $`n \ne 0` is prime to
  $`n`.
* {forward}`IsPrimitiveRoot.exists_pow_modEq_of_coprime`: every $`c` prime to $`n` is congruent to a
  power of a primitive root modulo $`n`.
* {forward}`IsPrimitiveRoot.pow_totient_div_two_eq_neg_one`: for $`n \ne 0`, a primitive root $`b`
  modulo $`n` satisfies $`b^{\varphi(n) / 2} = -1`.

## Provenance

{forward}`IsPrimitiveRoot.zmodEquivRootsOfUnity` is ported from AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) @
[a302aeacd86053f9d5f991fbbf664e1cc1051d08][AINTLIB-a302aea], source file
[projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/RootsOfUnity.lean][RootsOfUnity], declaration
the source's additive equivalence between the roots of unity and $`\mathbb{Z}/k`. Three changes: the
direction is reversed to start from {forward_lean}`ZMod k`, so that it reads like
{name}`IsPrimitiveRoot.zmodEquivZPowers` which it extends; the base is generalised from a field to
any commutative monoid whose $`k`-th roots of unity form a cyclic group, which is all
{forward (full := IsPrimitiveRoot.zpowers_eq_of_isCyclic)}`zpowers_eq_of_isCyclic` asks for; and the
four characterising lemmas below — the equivalence and its inverse, each at an integer and at a
natural exponent — are added, none of which the source has. The additive generation step is factored
out as
{forward (full := IsPrimitiveRoot.mem_zmultiples_ofMul_of_isCyclic)}`mem_zmultiples_ofMul_of_isCyclic`.
The remaining declarations of this file —
{forward (full := IsPrimitiveRoot.natCard_rootsOfUnity_of_isCyclic)}`natCard_rootsOfUnity_of_isCyclic`,
{forward (full := IsPrimitiveRoot.zpowers_eq_of_isCyclic)}`zpowers_eq_of_isCyclic`, the
{forward_lean}`ZMod k`-module structure on $`\mu_k` written additively, the roots of unity of
{forward_lean}`Multiplicative (ZMod n)`, the square roots of unity attached to $`(\mathbb{Z}/n)^x`
and the primitive roots modulo $`n` — have no counterpart in that source.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-a302aea]: https://github.com/CBirkbeck/AINTLIB/tree/a302aeacd86053f9d5f991fbbf664e1cc1051d08
[RootsOfUnity]: https://github.com/CBirkbeck/AINTLIB/blob/a302aeacd86053f9d5f991fbbf664e1cc1051d08/projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/RootsOfUnity.lean
-/

public section

namespace TauCeti

variable {M : Type*} [CommMonoid M] (k : ℕ)

/-- *$`\mu_k` is killed by {lean}`k`*: written additively, $`\zeta^k = 1` reads
$`k \cdot \zeta = 0`. -/
@[simp]
theorem nsmul_additive_rootsOfUnity_eq_zero (x : Additive (rootsOfUnity k M)) : k • x = 0 :=
  Additive.toMul.injective <| Subtype.ext <| by
    simpa [toMul_nsmul] using (mem_rootsOfUnity k _).1 x.toMul.property

/-- $`\mu_k`, written additively, is a {lean}`ZMod k`-module, being killed by {lean}`k`. -/
instance instModuleZModAdditiveRootsOfUnity : Module (ZMod k) (Additive (rootsOfUnity k M)) :=
  AddCommGroup.zmodModule (nsmul_additive_rootsOfUnity_eq_zero k)

namespace ZMod

/-- *$`\operatorname{ofAdd}(1)` is a primitive {lean}`n`-th root of unity in $`\mathbb{Z}/n` written
multiplicatively*: its order is the additive order of {lean}`1 : ZMod n`, which is {lean}`n`. -/
theorem isPrimitiveRoot_ofAdd_one (n : ℕ) :
    IsPrimitiveRoot (Multiplicative.ofAdd (1 : ZMod n)) n := by
  simpa using IsPrimitiveRoot.orderOf (Multiplicative.ofAdd (1 : ZMod n))

end ZMod

/-- *$`\mathbb{Z}/n` written multiplicatively has enough {lean}`n`-th roots of unity*:
$`\operatorname{ofAdd}(1)` is a primitive one, and its roots of unity form a cyclic group, being a
subgroup of the cyclic group of units of {lean}`Multiplicative (ZMod n)`. -/
instance instHasEnoughRootsOfUnityMultiplicativeZMod (n : ℕ) :
    HasEnoughRootsOfUnity (Multiplicative (ZMod n)) n where
  prim := ⟨_, ZMod.isPrimitiveRoot_ofAdd_one n⟩
  cyc := by
    have : IsCyclic (Multiplicative (ZMod n))ˣ :=
      isCyclic_of_surjective toUnits toUnits.surjective
    infer_instance

/-- *$`\mathbb{Z}/n` written multiplicatively has enough roots of unity for every monoid killed by
{lean}`n`*: the exponent of such a monoid divides {lean}`n`. This is the hypothesis of Mathlib's
duality theory for finite abelian groups,
{name (scope := "Mathlib.GroupTheory.FiniteAbelian.Duality")}`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`
and
{name (scope := "Mathlib.GroupTheory.FiniteAbelian.Duality")}`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`,
with the target {lean}`Multiplicative (ZMod n)`. -/
theorem hasEnoughRootsOfUnity_multiplicative_zmod_exponent {n : ℕ} [NeZero n] {M : Type*}
    [AddMonoid M] (hM : ∀ x : M, n • x = 0) :
    HasEnoughRootsOfUnity (Multiplicative (ZMod n)) (Monoid.exponent (Multiplicative M)) :=
  HasEnoughRootsOfUnity.of_dvd _ <|
    Monoid.exponent_multiplicative (G := M) ▸ AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hM

/-- Enough {lean}`n`-th roots of unity suffice for character orthogonality on any finite product
of {lean}`ZMod n`, since the exponent of the product divides {lean}`n`. -/
theorem hasEnoughRootsOfUnity_multiplicative_pi_zmod_exponent (M : Type*) [CommMonoid M]
    (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity M n] {ι : Type*} [Finite ι] :
    HasEnoughRootsOfUnity M (Monoid.exponent (Multiplicative (ι → ZMod n))) := by
  let := Fintype.ofFinite ι
  exact HasEnoughRootsOfUnity.of_dvd M (n := n) (by
    rw [Monoid.exponent_multiplicative, AddMonoid.exponent_pi]
    exact Finset.lcm_dvd fun i _ ↦ by rw [ZMod.exponent])

end TauCeti

namespace HasEnoughRootsOfUnity

variable {n : ℕ}

/-- Above level two, enough roots of unity for the exponent of $`(\mathbb{Z}/n)^x` include the
square roots of unity: $`-1` has order $`2` in $`(\mathbb{Z}/n)^x`, so $`2` divides that exponent.
-/
theorem two_of_two_lt (M : Type*) [CommMonoid M]
    [HasEnoughRootsOfUnity M (Monoid.exponent (ZMod n)ˣ)] (hn : 2 < n) :
    HasEnoughRootsOfUnity M 2 :=
  .of_dvd M (ZMod.two_dvd_exponent_units (n := n) (by omega) (by omega))

/-- Above level two, $`2` is nonzero in a domain with enough roots of unity for the exponent of
$`(\mathbb{Z}/n)^x`: the domain contains a primitive square root of unity. -/
theorem neZero_two_of_two_lt (R : Type*) [CommRing R] [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod n)ˣ)] (hn : 2 < n) : NeZero (2 : R) := by
  have := two_of_two_lt R hn
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot R 2
  exact_mod_cast hζ.neZero'

end HasEnoughRootsOfUnity

namespace IsPrimitiveRoot

variable {M : Type*} [CommMonoid M] {k : ℕ} [NeZero k] [IsCyclic (rootsOfUnity k M)] {ζ : Mˣ}

/-- *$`\mu_k` has exactly {lean}`k` elements once it is cyclic and contains a primitive {lean}`k`-th
root*. This extends Mathlib's {name}`IsPrimitiveRoot.card_rootsOfUnity'` from domains, where
$`\mu_k` is always cyclic, to any commutative monoid. -/
theorem natCard_rootsOfUnity_of_isCyclic (h : IsPrimitiveRoot ζ k) :
    Nat.card (rootsOfUnity k M) = k :=
  have : HasEnoughRootsOfUnity M k := ⟨⟨ζ, coe_units_iff.2 h⟩, ‹_›⟩
  HasEnoughRootsOfUnity.natCard_rootsOfUnity M k

/-- *A primitive {lean}`k`-th root of unity generates $`\mu_k` once $`\mu_k` is cyclic*. This
extends Mathlib's {name}`IsPrimitiveRoot.zpowers_eq` from domains, where $`\mu_k` is always cyclic,
to any commutative monoid. -/
theorem zpowers_eq_of_isCyclic (h : IsPrimitiveRoot ζ k) :
    Subgroup.zpowers ζ = rootsOfUnity k M := by
  have hcard := h.natCard_rootsOfUnity_of_isCyclic
  have : Finite (rootsOfUnity k M) := Nat.finite_of_card_ne_zero (hcard.trans_ne (NeZero.ne k))
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem h.pow_eq_one) ?_
  rw [hcard, Nat.card_zpowers, h.eq_orderOf]

/-- In a cyclic group of {lean}`k`-th roots of unity with $`k \ne 0`, written additively, every
element is an integer multiple of any primitive {lean}`k`-th root. -/
theorem mem_zmultiples_ofMul_of_isCyclic (h : IsPrimitiveRoot ζ k)
    (x : Additive (rootsOfUnity k M)) :
    x ∈ AddSubgroup.zmultiples (Additive.ofMul ⟨ζ, h.mem_rootsOfUnity⟩) := by
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (h.zpowers_eq_of_isCyclic.ge x.toMul.property)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨i, Additive.toMul.injective (Subtype.ext ?_)⟩
  rwa [toMul_zsmul, Subgroup.coe_zpow, toMul_ofMul]

/-- *$`\mathbb{Z}/k` is the group of {lean}`k`-th roots of unity*, written additively, once a
primitive {lean}`k`-th root of unity is chosen and $`\mu_k` is cyclic (as it is over a domain): that
root then generates $`\mu_k`, which therefore has {lean}`k` elements, so
{name}`zmodAddEquivOfGenerator` applies to it. -/
noncomputable def zmodEquivRootsOfUnity (h : IsPrimitiveRoot ζ k) :
    ZMod k ≃+ Additive (rootsOfUnity k M) :=
  zmodAddEquivOfGenerator h.mem_zmultiples_ofMul_of_isCyclic
    ((Nat.card_congr Additive.toMul).trans h.natCard_rootsOfUnity_of_isCyclic)

/-- *The equivalence sends the class of an integer {lean}`i` to $`\zeta^i`*, which determines it on
all of {lean}`ZMod k` since every class is the class of an integer. -/
@[simp]
theorem coe_zmodEquivRootsOfUnity_apply_intCast (h : IsPrimitiveRoot ζ k) (i : ℤ) :
    ((h.zmodEquivRootsOfUnity (i : ZMod k)).toMul : Mˣ) = ζ ^ i := by
  rw [zmodEquivRootsOfUnity, zmodAddEquivOfGenerator_apply_intCast, toMul_zsmul,
    Subgroup.coe_zpow, toMul_ofMul]

/-- *The equivalence sends the class of a natural number {lean}`i` to $`\zeta^i`*, the
natural-exponent reading of {name}`coe_zmodEquivRootsOfUnity_apply_intCast`. -/
@[simp]
theorem coe_zmodEquivRootsOfUnity_apply_natCast (h : IsPrimitiveRoot ζ k) (i : ℕ) :
    ((h.zmodEquivRootsOfUnity (i : ZMod k)).toMul : Mˣ) = ζ ^ i := by
  simpa using coe_zmodEquivRootsOfUnity_apply_intCast h i

/-- *The inverse sends $`\zeta^i` back to the class of {lean}`i`*, for an integer exponent. -/
@[simp]
theorem zmodEquivRootsOfUnity_symm_apply_zpow (h : IsPrimitiveRoot ζ k) (i : ℤ)
    (hi : ζ ^ i ∈ rootsOfUnity k M) :
    h.zmodEquivRootsOfUnity.symm (Additive.ofMul ⟨ζ ^ i, hi⟩) = (i : ZMod k) :=
  (AddEquiv.symm_apply_eq _).2 (Additive.toMul.injective (Subtype.ext
    (coe_zmodEquivRootsOfUnity_apply_intCast h i).symm))

/-- *The inverse sends $`\zeta^i` back to the class of {lean}`i`*, for a natural exponent. -/
@[simp]
theorem zmodEquivRootsOfUnity_symm_apply_pow (h : IsPrimitiveRoot ζ k) (i : ℕ)
    (hi : ζ ^ i ∈ rootsOfUnity k M) :
    h.zmodEquivRootsOfUnity.symm (Additive.ofMul ⟨ζ ^ i, hi⟩) = (i : ZMod k) :=
  (AddEquiv.symm_apply_eq _).2 (Additive.toMul.injective (Subtype.ext
    (coe_zmodEquivRootsOfUnity_apply_natCast h i).symm))

end IsPrimitiveRoot

namespace IsPrimitiveRoot

/-- For a primitive {lean}`k`-th root of unity {lean}`ζ` in a commutative monoid ($`k \ne 0`),
$`\zeta^a = \zeta^b` holds if and only if {lean}`(a : ZMod k) = (b : ZMod k)`. -/
theorem pow_eq_pow_iff_natCast_eq {M : Type*} [CommMonoid M] {k : ℕ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ k) (hk : k ≠ 0) (a b : ℕ) :
    ζ ^ a = ζ ^ b ↔ (a : ZMod k) = (b : ZMod k) := by
  rw [(hζ.isOfFinOrder hk).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ZMod.natCast_eq_natCast_iff]

/-- For a primitive {lean}`k`-th root of unity {lean}`ζ` in a commutative division monoid
($`k \ne 0`), integer powers satisfy $`\zeta^a = \zeta^b` if and only if
{lean}`(a : ZMod k) = (b : ZMod k)`. -/
theorem zpow_eq_zpow_iff_intCast_eq {M : Type*} [DivisionCommMonoid M] {k : ℕ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ k) (hk : k ≠ 0) (a b : ℤ) :
    ζ ^ a = ζ ^ b ↔ (a : ZMod k) = (b : ZMod k) := by
  obtain ⟨u, rfl⟩ := hζ.isUnit hk
  rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, Units.val_inj,
    zpow_eq_zpow_iff_modEq, ← (IsPrimitiveRoot.coe_units_iff.1 hζ).eq_orderOf,
    ZMod.intCast_eq_intCast_iff]

/-- For a primitive {lean}`k`-th root of unity {lean}`ζ` in a commutative division monoid
($`k \ne 0`), integer powers satisfy $`\zeta^a = \zeta^b` if and only if $`a / k = b / k` in
$`\mathbb{Q}/\mathbb{Z}`. -/
theorem zpow_eq_zpow_iff_ratAddCircle {M : Type*} [DivisionCommMonoid M] {k : ℕ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ k) (hk : k ≠ 0) (a b : ℤ) :
    ζ ^ a = ζ ^ b ↔ ((a / k : ℚ) : AddCircle (1 : ℚ)) = ((b / k : ℚ) : AddCircle (1 : ℚ)) := by
  have : NeZero k := ⟨hk⟩
  rw [hζ.zpow_eq_zpow_iff_intCast_eq hk, ← (ZMod.toRatAddCircle_injective k).eq_iff,
    ZMod.toRatAddCircle_intCast, ZMod.toRatAddCircle_intCast]

/-- *A primitive root modulo {lean}`n` generates the units of {lean}`ZMod n`.* If $`n \ne 0` and
{lean}`b` is a primitive $`\varphi(n)`-th root of unity in {lean}`ZMod n`, every unit {lean}`x` of
{lean}`ZMod n` is a power $`b^k`. -/
theorem exists_pow_eq_of_isUnit {n : ℕ} [NeZero n] {b x : ZMod n}
    (hb : IsPrimitiveRoot b n.totient) (hx : IsUnit x) : ∃ k : ℕ, b ^ k = x := by
  have hu := hb.isUnit (Nat.totient_pos.2 (NeZero.pos n)).ne'
  have htop : Subgroup.zpowers hu.unit = ⊤ :=
    ZMod.zpowers_eq_top_of_orderOf_eq_totient <| by
      rw [← orderOf_units, hu.unit_spec, ← hb.eq_orderOf]
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (htop ▸ Subgroup.mem_top hx.unit)
  exact ⟨k, by simpa using congrArg Units.val hk⟩

/-- A primitive root modulo $`n \ne 0` is prime to {lean}`n`: if the class of {lean}`b` is a
primitive $`\varphi(n)`-th root of unity in {lean}`ZMod n`, then {lean}`b` and {lean}`n` are
coprime. -/
theorem coprime_of_natCast {n b : ℕ} [NeZero n] (hb : IsPrimitiveRoot (b : ZMod n) n.totient) :
    b.Coprime n :=
  (ZMod.isUnit_iff_coprime b n).1 (hb.isUnit (Nat.totient_pos.2 (NeZero.pos n)).ne')

/-- *A primitive root modulo {lean}`n` generates $`(\mathbb{Z}/n)^x`.* If the class of {lean}`b` is
a primitive $`\varphi(n)`-th root of unity in {lean}`ZMod n`, every {lean}`c` prime to {lean}`n` is
congruent to a power of {lean}`b` modulo {lean}`n`. -/
theorem exists_pow_modEq_of_coprime {n b c : ℕ} (hb : IsPrimitiveRoot (b : ZMod n) n.totient)
    (hc : c.Coprime n) : ∃ k : ℕ, b ^ k ≡ c [MOD n] := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, by rw [(Nat.coprime_zero_right c).1 hc, pow_zero]⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨k, hk⟩ := exists_pow_eq_of_isUnit hb ((ZMod.isUnit_iff_coprime c n).2 hc)
  exact ⟨k, (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact hk)⟩

/-- *Half the order of a primitive root modulo {lean}`n` gives $`-1`.* If $`n \ne 0` and {lean}`b`
is a primitive $`\varphi(n)`-th root of unity in {lean}`ZMod n`, then $`b^{\varphi(n) / 2} = -1`.
For $`n \le 2` this is the identity $`1 = 1`, since then $`-1 = 1` in {lean}`ZMod n` and
$`\varphi(n) / 2 = 0`. -/
theorem pow_totient_div_two_eq_neg_one {n : ℕ} [NeZero n] {b : ZMod n}
    (hb : IsPrimitiveRoot b n.totient) : b ^ (n.totient / 2) = -1 := by
  rcases le_or_gt n 2 with hn | hn
  · have := NeZero.pos n
    have h0 : n.totient / 2 = 0 := by interval_cases n <;> simp
    rw [h0, pow_zero]
    interval_cases n <;> decide
  -- For `2 < n` the unit `-1 ≠ 1` is a power `b ^ i` with `i < φ(n)`, and `b ^ (2 * i) = 1`
  -- forces `2 * i = φ(n)`.
  have : Fact (2 < n) := ⟨hn⟩
  have hφ : 0 < n.totient := Nat.totient_pos.2 (NeZero.pos n)
  obtain ⟨j, hj⟩ := exists_pow_eq_of_isUnit hb isUnit_one.neg
  obtain ⟨i, hi, hbi⟩ : ∃ i < n.totient, b ^ i = -1 :=
    ⟨j % n.totient, Nat.mod_lt _ hφ, by rw [hb.eq_orderOf, pow_mod_orderOf, hj]⟩
  obtain ⟨m, hm⟩ := hb.dvd_of_pow_eq_one (2 * i) (by rw [pow_mul', hbi, neg_one_sq])
  have hm2 : m < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left n.totient h
    omega
  obtain ⟨r, hr⟩ := Nat.totient_even hn
  interval_cases m
  · exact absurd (by rwa [show i = 0 by omega, pow_zero, eq_comm] at hbi) ZMod.neg_one_ne_one
  · rwa [show n.totient / 2 = i by omega]

end IsPrimitiveRoot

end
