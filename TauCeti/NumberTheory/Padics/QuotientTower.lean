/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti AI contributors
-/
module

public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.Topology.Algebra.Group.Profinite.QuotientTower
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence towers of $`\mathbb{Z}_p^x` and $`\mathbb{Z}_p`

The reductions modulo $`p^n` present both the units $`\mathbb{Z}_p^x` and the additive group
$`\mathbb{Z}_p` as towers of finite quotients ({name}`TauCeti.FiniteQuotientTower`).

* {forward}`TauCeti.FiniteQuotientTower.unitTower` $`p`: the reductions
  {name}`PadicInt.unitsToZModPow` $`n : \mathbb{Z}_p^\times \to (\mathbb{Z}/p^n\mathbb{Z})^\times`
  with transition maps {name}`ZMod.unitsMap`. Its
  kernels are the principal unit groups $`U^n = 1 + p^n \mathbb{Z}_p`
  ({forward (full := TauCeti.FiniteQuotientTower.ker_unitTower)}`ker_unitTower`).
* {forward}`TauCeti.FiniteQuotientTower.padicTower` $`p`: the truncations {name}`PadicInt.toZModPow`
  $`n` of $`\mathbb{Z}_p`, written multiplicatively as homomorphisms
  $`\operatorname{Multiplicative}(\mathbb{Z}_p) \to \operatorname{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})`
  (the form in which $`\mathbb{Z}_p` is a group for convolution and for the completed group
  algebra), with transition maps the reductions {name}`ZMod.castHom`.

Both towers include $`p = 2` and the trivial level $`n = 0`.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, Ann. Math. Qué.
  (2024), Remarks 3.11–3.12 and Proposition 3.16.
-/

public section

namespace TauCeti

namespace FiniteQuotientTower

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The units -/

/-- The *congruence tower of $`\mathbb{Z}_p^x`*: the reductions
$`\mathbb{Z}_p^x \to (\mathbb{Z}/p^n\mathbb{Z})^x` modulo $`p^n`, with the reductions
$`(\mathbb{Z}/p^n\mathbb{Z})^x \to (\mathbb{Z}/p^m\mathbb{Z})^x` for $`m \le n` as transition maps.
-/
noncomputable def unitTower : FiniteQuotientTower ℤ_[p]ˣ fun n ↦ (ZMod (p ^ n))ˣ where
  q := PadicInt.unitsToZModPow
  surjective_q := PadicInt.unitsToZModPow_surjective
  t h := ZMod.unitsMap (pow_dvd_pow p h)
  t_q _ := PadicInt.unitsMap_unitsToZModPow _
  separates {u} hu := by
    by_contra! h
    refine hu ((Subgroup.mem_bot).mp ?_)
    rw [← iInf_unitsPrincipal_eq_bot (p := p), Subgroup.mem_iInf]
    exact fun n ↦ unitsToZModPow_eq_one_iff.mp (h n)

variable {p}

/-- The projections of the congruence tower of $`\mathbb{Z}_p^x` are the reductions modulo $`p^n`.
-/
@[simp]
theorem unitTower_q (n : ℕ) : (unitTower p).q n = PadicInt.unitsToZModPow n :=
  (rfl)

/-- The transition maps of the congruence tower of $`\mathbb{Z}_p^x` are the reductions of units. -/
@[simp]
theorem unitTower_t {m n : ℕ} (h : m ≤ n) :
    (unitTower p).t h = ZMod.unitsMap (pow_dvd_pow p h) :=
  (rfl)

/-- The kernels of the congruence tower of $`\mathbb{Z}_p^x` are the principal unit groups
$`U^n = 1 + p^n \mathbb{Z}_p`. -/
theorem ker_unitTower (n : ℕ) : ((unitTower p).ker n : Subgroup ℤ_[p]ˣ) = unitsPrincipal p n :=
  (toSubgroup_ker _ n).trans (ker_unitsToZModPow p n)

/-- A unit lies in the {lean}`n`-th kernel of the congruence tower of $`\mathbb{Z}_p^x` exactly when
it is a principal unit of level {lean}`n`. -/
theorem mem_ker_unitTower {n : ℕ} {u : ℤ_[p]ˣ} :
    u ∈ (unitTower p).ker n ↔ u ∈ unitsPrincipal p n :=
  (unitTower p).mem_ker.trans unitsToZModPow_eq_one_iff

/-! ### The additive group -/

variable (p) in
/-- The *congruence tower of $`\mathbb{Z}_p`*, written multiplicatively: the truncations
$`\mathbb{Z}_p \to \mathbb{Z}/p^n\mathbb{Z}` modulo $`p^n`, with the reductions
$`\mathbb{Z}/p^n\mathbb{Z} \to \mathbb{Z}/p^m\mathbb{Z}` for $`m \le n` as transition maps. -/
noncomputable def padicTower :
    FiniteQuotientTower (Multiplicative ℤ_[p]) fun n ↦ Multiplicative (ZMod (p ^ n)) where
  q n :=
    { toMonoidHom := AddMonoidHom.toMultiplicative (PadicInt.toZModPow n : ℤ_[p] →+* _)
      continuous_toFun := PadicInt.continuous_toZModPow n }
  surjective_q n := ZMod.ringHom_surjective (PadicInt.toZModPow n)
  t {m n} h := AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))
  t_q {m n} h x := PadicInt.cast_toZModPow m n h x.toAdd
  separates {x} hx := by
    by_contra! h
    refine hx (Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.mp fun n ↦ ?_))
    rw [toAdd_one, map_zero]
    -- The `n`-th projection is `toZModPow n` read through `Multiplicative`.
    exact congrArg Multiplicative.toAdd (h n)

/-- The projections of the congruence tower of $`\mathbb{Z}_p` are the truncations modulo $`p^n`. -/
@[simp]
theorem padicTower_q_apply (n : ℕ) (x : Multiplicative ℤ_[p]) :
    ((padicTower p).q n x).toAdd = PadicInt.toZModPow n x.toAdd :=
  (rfl)

/-- The projections of the congruence tower of $`\mathbb{Z}_p` send $`a \in \mathbb{Z}_p` to its
truncation modulo $`p^n`. -/
@[simp]
theorem padicTower_q_ofAdd (n : ℕ) (a : ℤ_[p]) :
    (padicTower p).q n (Multiplicative.ofAdd a) = Multiplicative.ofAdd (PadicInt.toZModPow n a) :=
  (rfl)

/-- The transition maps of the congruence tower of $`\mathbb{Z}_p` are the reductions
{name}`ZMod.cast`. -/
@[simp]
theorem padicTower_t_apply {m n : ℕ} (h : m ≤ n) (a : Multiplicative (ZMod (p ^ n))) :
    ((padicTower p).t h a).toAdd = ZMod.cast a.toAdd :=
  (rfl)

/-- The kernels of the congruence tower of $`\mathbb{Z}_p` are the ideals $`p^n \mathbb{Z}_p`. -/
theorem mem_ker_padicTower {n : ℕ} {x : Multiplicative ℤ_[p]} :
    x ∈ (padicTower p).ker n ↔ x.toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  rw [mem_ker, ← PadicInt.ker_toZModPow, RingHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff,
    padicTower_q_apply, toAdd_one]

end FiniteQuotientTower

end TauCeti
