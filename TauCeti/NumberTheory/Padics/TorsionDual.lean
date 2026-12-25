/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.Module
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}^1(-, \mathbb{Z}_p)` of a presented module is the dual of its $`p`-power
torsion

Let $`0 \to P_1 \to P_0 \to M \to 0` be an exact sequence of $`\mathbb{Z}_p`-modules, with first map
$`f`. Applying $`\operatorname{Hom}_{\mathbb{Z}_p}(-, \mathbb{Z}_p)` gives
$`\operatorname{Hom}(P_0, \mathbb{Z}_p) \to \operatorname{Hom}(P_1, \mathbb{Z}_p)`, whose cokernel
is $`\operatorname{Ext}^1_{\mathbb{Z}_p}(M, \mathbb{Z}_p)` when $`P_0` is projective. For $`M`
finitely generated this cokernel is the Pontryagin dual
$`\operatorname{Hom}_{\mathbb{Z}_p}(M[p^{\infty}], \mathbb{Q}_p / \mathbb{Z}_p)` of the $`p`-power
torsion $`M[p^{\infty}]` of $`M`. More generally, the comparison holds whenever $`M / M[p^{\infty}]`
is projective over $`\mathbb{Z}_p`; finite generation guarantees this because the quotient is
torsion-free.

The comparison is the connecting map of the long exact sequence for
$`0 \to \mathbb{Z}_p \to \mathbb{Q}_p \to \mathbb{Q}_p / \mathbb{Z}_p \to 0`, written out by hand: a
torsion element $`t` lifts to $`x \in P_0` with $`p^n \cdot x = f k` for some $`k \in P_1`, and a
functional $`\psi` on $`P_1` sends $`t` to the class of $`\psi k / p^n`. Its kernel consists of the
functionals extending along $`f`, because $`M[p^{\infty}]` is a direct summand of $`M` over
$`\mathbb{Z}_p`. Surjectivity needs only projectivity of $`P_0`, since
$`\mathbb{Q}_p / \mathbb{Z}_p` is injective over $`\mathbb{Z}_p` and every character of the torsion
extends to $`M`.

The construction and surjectivity allow an action of a semiring $`A`, compatible with that of
$`\mathbb{Z}_p`, for which the maps are $`A`-linear. The kernel and cokernel statements assume $`A`
is a ring. The connecting map is compatible with the contragredient actions of $`A`: precomposing a
functional on $`P_1` with the action of $`a \in A` corresponds to precomposing a character of
$`M[p^{\infty}]` with the action of $`a`. Applied to the group algebra $`A = \mathbb{Z}_p[G]` of a
finite group, this identifies $`E^1(M) = \operatorname{Ext}^1_{\mathbb{Z}_p[G]}(M, \mathbb{Z}_p[G])`
of a module of projective dimension one with the Pontryagin dual of its $`p`-power torsion.

## Main definitions

* {forward}`TauCeti.torsionDualMap`: the connecting map
  $`\operatorname{Hom}(P_1, \mathbb{Z}_p) \to \operatorname{Hom}(M[p^{\infty}], \mathbb{Q}_p / \mathbb{Z}_p)`.
* {forward}`TauCeti.torsionDualEquiv`: the induced isomorphism of its cokernel with the dual of the
  torsion.

## Main results

* {forward}`TauCeti.torsionDualMap_apply`: the connecting map on representatives.
* {forward}`TauCeti.torsionDualMap_apply_of_extension`: the connecting map at a functional extending
  along $`f` to a $`\mathbb{Q}_p`-valued functional $`\Phi` sends $`\pi x` to the class of
  $`\Phi x`.
* {forward}`TauCeti.ker_torsionDualMap`: its kernel is the range of
  $`\operatorname{Hom}(P_0, \mathbb{Z}_p) \to \operatorname{Hom}(P_1, \mathbb{Z}_p)`.
* {forward}`TauCeti.torsionDualMap_surjective`: it is surjective when $`P_0` is projective over
  $`\mathbb{Z}_p`.
* {forward}`TauCeti.torsionDualMap_comp_toLinearMap_apply`: it is compatible with the contragredient
  actions of $`A` on functionals and on characters.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Grundlehren 323,
  Springer (2008), (5.4.11) and (5.6.9).
-/

public section

noncomputable section

open Module

namespace TauCeti

section

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Semiring A] [SMul ℤ_[p] A]
  {P₁ P₀ M : Type*} [AddCommGroup P₁] [Module A P₁] [Module ℤ_[p] P₁] [IsScalarTower ℤ_[p] A P₁]
  [AddCommGroup P₀] [Module A P₀] [Module ℤ_[p] P₀] [IsScalarTower ℤ_[p] A P₀]
  [AddCommGroup M] [Module A M] {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] M}

section Extension

omit [Fact p.Prime] [SMul ℤ_[p] A] [Module ℤ_[p] P₁] [IsScalarTower ℤ_[p] A P₁] [Module ℤ_[p] P₀]
  [IsScalarTower ℤ_[p] A P₀] in
/-- Some power of {lean}`p` carries an element of the preimage of the {lean}`p`-power torsion into
the range of {lean}`f`. -/
private theorem exists_nsmul_eq (hf : Function.Exact f π) (y : (pPowerTorsion p A M).comap π) :
    ∃ nk : ℕ × P₁, p ^ nk.1 • (y : P₀) = f nk.2 := by
  obtain ⟨n, hn⟩ := mem_pPowerTorsion_iff.mp (Submodule.mem_comap.mp y.property)
  obtain ⟨k, hk⟩ := (hf _).mp (by rw [map_nsmul, hn])
  exact ⟨(n, k), hk.symm⟩

/-- The value at {lean}`y` of the $`\mathbb{Q}_p`-valued extension of {lean}`ψ`, through a chosen
$`p^n \cdot y = f k`. -/
private def extendDualFun (hf : Function.Exact f π) (ψ : Dual ℤ_[p] P₁)
    (y : (pPowerTorsion p A M).comap π) : ℚ_[p] :=
  (ψ (exists_nsmul_eq hf y).choose.2 : ℚ_[p]) / (p : ℚ_[p]) ^ (exists_nsmul_eq hf y).choose.1

omit [SMul ℤ_[p] A] [IsScalarTower ℤ_[p] A P₁] [Module ℤ_[p] P₀] [IsScalarTower ℤ_[p] A P₀] in
private theorem extendDualFun_eq (hf : Function.Exact f π) (hfi : Function.Injective f)
    (ψ : Dual ℤ_[p] P₁) (y : (pPowerTorsion p A M).comap π) {n : ℕ} {k : P₁}
    (h : p ^ n • (y : P₀) = f k) : extendDualFun hf ψ y = ψ k / (p : ℚ_[p]) ^ n := by
  have hspec := (exists_nsmul_eq hf y).choose_spec
  set nk := (exists_nsmul_eq hf y).choose
  -- The chosen representative `p ^ n' • y = f k'` satisfies `p ^ n • k' = p ^ n' • k`, since `f`
  -- is injective.
  have hkk : p ^ n • nk.2 = p ^ nk.1 • k := hfi <| by
    rw [map_nsmul, map_nsmul, ← hspec, ← h, smul_comm]
  have hcast := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (congrArg ψ hkk)
  push_cast [map_nsmul, nsmul_eq_mul] at hcast
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [extendDualFun, div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
  linear_combination hcast

variable (hf : Function.Exact f π) (hfi : Function.Injective f)

/-- The $`\mathbb{Q}_p`-valued extension of a functional on {lean}`P₁` to the preimage in {lean}`P₀`
of the {lean}`p`-power torsion, determined by $`p^n \cdot y = f k \mapsto \psi k / p^n`. -/
private def extendDual :
    Dual ℤ_[p] P₁ →ₗ[ℤ_[p]] (pPowerTorsion p A M).comap π →ₗ[ℤ_[p]] ℚ_[p] :=
  LinearMap.mk₂ ℤ_[p] (extendDualFun hf)
    (fun ψ₁ ψ₂ y ↦ by
      obtain ⟨⟨n, k⟩, h⟩ := exists_nsmul_eq hf y
      simp only [extendDualFun_eq hf hfi _ y h, LinearMap.add_apply, PadicInt.coe_add, add_div])
    (fun c ψ y ↦ by
      obtain ⟨⟨n, k⟩, h⟩ := exists_nsmul_eq hf y
      simp only [extendDualFun_eq hf hfi _ y h, LinearMap.smul_apply, smul_eq_mul,
        PadicInt.coe_mul, Algebra.smul_def, PadicInt.algebraMap_apply, mul_div_assoc])
    (fun ψ y₁ y₂ ↦ by
      obtain ⟨⟨n₁, k₁⟩, h₁⟩ := exists_nsmul_eq hf y₁
      obtain ⟨⟨n₂, k₂⟩, h₂⟩ := exists_nsmul_eq hf y₂
      have h : p ^ (n₁ + n₂) • ((y₁ + y₂ : (pPowerTorsion p A M).comap π) : P₀) =
          f (p ^ n₂ • k₁ + p ^ n₁ • k₂) := by
        rw [Submodule.coe_add, smul_add, map_add, map_nsmul, map_nsmul, ← h₁, ← h₂, pow_add,
          mul_comm, mul_smul, mul_comm, mul_smul, smul_comm (p ^ n₁)]
      have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [extendDualFun_eq hf hfi ψ _ h, extendDualFun_eq hf hfi ψ _ h₁,
        extendDualFun_eq hf hfi ψ _ h₂]
      -- Normalize the casts, then clear the powers of `p`.
      push_cast [map_add, map_nsmul, nsmul_eq_mul]
      field_simp
      ring)
    (fun c ψ y ↦ by
      obtain ⟨⟨n, k⟩, h⟩ := exists_nsmul_eq hf y
      have h' : p ^ n • ((c • y : (pPowerTorsion p A M).comap π) : P₀) = f (c • k) := by
        rw [Submodule.coe_smul_of_tower, smul_comm, h, LinearMap.map_smul_of_tower]
      rw [extendDualFun_eq hf hfi ψ _ h', extendDualFun_eq hf hfi ψ _ h, map_smul, smul_eq_mul,
        PadicInt.coe_mul, Algebra.smul_def, PadicInt.algebraMap_apply, mul_div_assoc])

private theorem extendDual_eq (ψ : Dual ℤ_[p] P₁) (y : (pPowerTorsion p A M).comap π) {n : ℕ}
    {k : P₁} (h : p ^ n • (y : P₀) = f k) :
    extendDual hf hfi ψ y = ψ k / (p : ℚ_[p]) ^ n :=
  extendDualFun_eq hf hfi ψ y h

/-- On the range of {lean}`f`, the extension of {lean}`ψ` takes the values of {lean}`ψ`. -/
private theorem extendDual_eq_of_eq (ψ : Dual ℤ_[p] P₁) (y : (pPowerTorsion p A M).comap π)
    {k : P₁} (h : (y : P₀) = f k) : extendDual hf hfi ψ y = ψ k := by
  rw [extendDual_eq hf hfi ψ y (n := 0) (by rw [pow_zero, one_smul, h]), pow_zero, div_one]

end Extension

section TorsionDual

variable (hf : Function.Exact f π) (hfi : Function.Injective f) (hπ : Function.Surjective π)

omit [Fact p.Prime] [SMul ℤ_[p] A] [Module ℤ_[p] P₁] [IsScalarTower ℤ_[p] A P₁] [Module ℤ_[p] P₀]
  [IsScalarTower ℤ_[p] A P₀] in
private theorem exists_lift (hπ : Function.Surjective π) (t : pPowerTorsion p A M) :
    ∃ y : (pPowerTorsion p A M).comap π, ⟨π y, y.property⟩ = t := by
  obtain ⟨x, hx⟩ := hπ t
  exact ⟨⟨x, by simp [hx]⟩, Subtype.ext hx⟩

/-- The class in $`\mathbb{Q}_p / \mathbb{Z}_p` of the extension of {lean}`ψ` at a chosen lift of
{lean}`t`. -/
private def torsionDualFun (ψ : Dual ℤ_[p] P₁) (t : pPowerTorsion p A M) :
    ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) :=
  Submodule.Quotient.mk (extendDual hf hfi ψ (exists_lift hπ t).choose)

private theorem torsionDualFun_eq (ψ : Dual ℤ_[p] P₁) (y : (pPowerTorsion p A M).comap π) :
    torsionDualFun hf hfi hπ ψ ⟨π y, y.property⟩ = Submodule.Quotient.mk (extendDual hf hfi ψ y)
        := by
  have hy : π (exists_lift hπ ⟨π y, y.property⟩).choose = π y :=
    congrArg Subtype.val (exists_lift hπ ⟨π y, y.property⟩).choose_spec
  set y' := (exists_lift hπ ⟨π y, y.property⟩).choose
  -- Two lifts differ by an element of the range of `f`, on which the extension is integral.
  obtain ⟨j, hj⟩ := (hf ((y' : P₀) - y)).mp (by rw [map_sub, hy, sub_self])
  have hy' : y' = y + ⟨f j, by simp [hf.apply_apply_eq_zero]⟩ :=
    Subtype.ext (by simp [hj])
  dsimp only [y'] at hy'
  rw [torsionDualFun, Submodule.Quotient.eq, hy', map_add, add_sub_cancel_left,
    extendDual_eq_of_eq hf hfi ψ _ (k := j) rfl]
  exact Submodule.mem_one.mpr ⟨ψ j, rfl⟩

variable [Module ℤ_[p] M] [IsScalarTower ℤ_[p] A M]

variable (p) in
/-- The *connecting map*
$`\operatorname{Hom}(P_1, \mathbb{Z}_p) \to \operatorname{Hom}(M[p^{\infty}], \mathbb{Q}_p / \mathbb{Z}_p)`
of a presentation $`0 \to P_1 \to P_0 \to M \to 0`: for $`t` in the {lean}`p`-power torsion of
{lean}`M`, choose $`x \in P_0` over $`t` and $`p^n \cdot x = f k`; then $`\psi` sends $`t` to the
class of $`\psi k / p^n`. When {lean}`M` is finitely generated over $`\mathbb{Z}_p`, its kernel
consists of the functionals extending along {lean}`f` ({forward}`TauCeti.ker_torsionDualMap`). It is
surjective whenever {lean}`P₀` is projective, without assuming finite generation
({forward}`TauCeti.torsionDualMap_surjective`). Together these identify
$`\operatorname{Ext}^1_{\mathbb{Z}_p}(M, \mathbb{Z}_p)` with the Pontryagin dual of the
{lean}`p`-power torsion of {lean}`M` ({forward}`TauCeti.torsionDualEquiv`). -/
def torsionDualMap :
    Dual ℤ_[p] P₁ →ₗ[ℤ_[p]] pPowerTorsion p A M →ₗ[ℤ_[p]] ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) :=
  LinearMap.mk₂ ℤ_[p] (torsionDualFun hf hfi hπ)
    (fun ψ₁ ψ₂ t ↦ by
      simp only [torsionDualFun, map_add, LinearMap.add_apply, Submodule.Quotient.mk_add])
    (fun c ψ t ↦ by
      simp only [torsionDualFun, map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul])
    (fun ψ t₁ t₂ ↦ by
      obtain ⟨y₁, rfl⟩ := exists_lift hπ t₁
      obtain ⟨y₂, rfl⟩ := exists_lift hπ t₂
      have h := torsionDualFun_eq hf hfi hπ ψ (y₁ + y₂)
      rw [torsionDualFun_eq, torsionDualFun_eq, ← Submodule.Quotient.mk_add, ← map_add, ← h]
      exact congrArg _ (Subtype.ext (by simp)))
    (fun c ψ t ↦ by
      obtain ⟨y, rfl⟩ := exists_lift hπ t
      have h := torsionDualFun_eq hf hfi hπ ψ (c • y)
      rw [torsionDualFun_eq, ← Submodule.Quotient.mk_smul, ← map_smul, ← h]
      exact congrArg _ (Subtype.ext (by simp)))

private theorem torsionDualMap_eq (ψ : Dual ℤ_[p] P₁) (y : (pPowerTorsion p A M).comap π) :
    torsionDualMap p hf hfi hπ ψ ⟨π y, y.property⟩ = Submodule.Quotient.mk (extendDual hf hfi ψ y)
        :=
  torsionDualFun_eq hf hfi hπ ψ y

omit [Fact p.Prime] [SMul ℤ_[p] A] [Module ℤ_[p] P₁] [IsScalarTower ℤ_[p] A P₁] [Module ℤ_[p] P₀]
  [IsScalarTower ℤ_[p] A P₀] in
/-- Every {lean}`p`-power torsion element of {lean}`M` has a lift $`x \in P_0` with $`p^n \cdot x`
in the range of {lean}`f`. -/
private theorem exists_lift_nsmul_eq (hf : Function.Exact f π) (hπ : Function.Surjective π)
    (t : pPowerTorsion p A M) :
    ∃ x : P₀, ∃ n : ℕ, ∃ k : P₁, π x = t ∧ p ^ n • x = f k := by
  obtain ⟨y, rfl⟩ := exists_lift hπ t
  obtain ⟨⟨n, k⟩, h⟩ := exists_nsmul_eq hf y
  exact ⟨y, n, k, rfl, h⟩

/-- The connecting map on a {lean}`p`-power torsion element {lean}`t`: if {lean}`π x = t` and
{lean}`p ^ n • x = f k`, then {lean}`ψ` sends {lean}`t` to the class of $`\psi k / p^n`. -/
theorem torsionDualMap_apply (ψ : Dual ℤ_[p] P₁) (t : pPowerTorsion p A M) {x : P₀} {n : ℕ}
    {k : P₁} (hx : π x = t) (hk : p ^ n • x = f k) :
    torsionDualMap p hf hfi hπ ψ t = Submodule.Quotient.mk ((ψ k : ℚ_[p]) / (p : ℚ_[p]) ^ n) := by
  have hy : x ∈ (pPowerTorsion p A M).comap π := by
    rw [Submodule.mem_comap, hx]
    exact t.property
  obtain rfl : (⟨π x, hy⟩ : pPowerTorsion p A M) = t := Subtype.ext hx
  rw [torsionDualMap_eq hf hfi hπ ψ ⟨x, hy⟩, extendDual_eq hf hfi ψ _ hk]

/-- The connecting map at a functional {lean}`ψ` that extends along {lean}`f` to a
$`\mathbb{Q}_p`-valued functional {lean}`Φ` on {lean}`P₀`: it sends {lean}`π x` to the class of
{lean}`Φ x`. -/
theorem torsionDualMap_apply_of_extension (ψ : Dual ℤ_[p] P₁) (Φ : P₀ →ₗ[ℤ_[p]] ℚ_[p])
    (hΦ : ∀ k, (ψ k : ℚ_[p]) = Φ (f k)) (t : pPowerTorsion p A M) {x : P₀} (hx : π x = t) :
    torsionDualMap p hf hfi hπ ψ t = Submodule.Quotient.mk (Φ x) := by
  have hy : x ∈ (pPowerTorsion p A M).comap π := by
    rw [Submodule.mem_comap, hx]
    exact t.property
  obtain ⟨⟨n, k⟩, hk⟩ := exists_nsmul_eq hf ⟨x, hy⟩
  rw [torsionDualMap_apply hf hfi hπ ψ t hx hk, hΦ]
  -- `Φ (f k) / p ^ n = Φ (p ^ n • x) / p ^ n = Φ x`.
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp [← hk, hp]

variable [SMulCommClass A ℤ_[p] P₁] in
/-- The connecting map is compatible with the contragredient actions of {lean}`A`: precomposing a
functional with the action of $`a \in A` on {lean}`P₁` corresponds to evaluating its image at
$`a \cdot t`. -/
@[simp]
theorem torsionDualMap_comp_toLinearMap_apply (ψ : Dual ℤ_[p] P₁) (a : A)
    (t : pPowerTorsion p A M) :
    torsionDualMap p hf hfi hπ (ψ ∘ₗ DistribSMul.toLinearMap ℤ_[p] P₁ a) t =
      torsionDualMap p hf hfi hπ ψ (a • t) := by
  obtain ⟨x, n, k, hx, hk⟩ := exists_lift_nsmul_eq hf hπ t
  rw [torsionDualMap_apply hf hfi hπ _ t hx hk,
    torsionDualMap_apply hf hfi hπ ψ (a • t) (x := a • x) (n := n) (k := a • k)
      (by rw [map_smul, hx, Submodule.coe_smul]) (by rw [smul_comm, hk, map_smul]),
    LinearMap.comp_apply, DistribSMul.toLinearMap_apply]

/-- The connecting map vanishes on the functionals that extend along {lean}`f`. -/
@[simp]
theorem torsionDualMap_dualMap (φ : Dual ℤ_[p] P₀) :
    torsionDualMap p hf hfi hπ ((f.restrictScalars ℤ_[p]).dualMap φ) = 0 := by
  ext t
  obtain ⟨x, hx⟩ := hπ t
  rw [torsionDualMap_apply_of_extension hf hfi hπ _ (Algebra.linearMap ℤ_[p] ℚ_[p] ∘ₗ φ)
    (fun _ ↦ rfl) t hx, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_one.mpr ⟨φ x, rfl⟩

/-- The connecting map is surjective when {lean}`P₀` is projective over $`\mathbb{Z}_p`: every
character of the {lean}`p`-power torsion of {lean}`M` comes from a functional on {lean}`P₁`, without
a finite-generation assumption on {lean}`M`. -/
theorem torsionDualMap_surjective [Module.Projective ℤ_[p] P₀] :
    Function.Surjective (torsionDualMap p hf hfi hπ) := by
  intro χ
  -- Restrict the torsion submodule to `ℤ_p` so it inherits an additive group structure.
  obtain ⟨χ', hχ'⟩ := Module.Injective.extension_property ℤ_[p] _ _ _
    ((pPowerTorsion p A M).restrictScalars ℤ_[p]).subtype (Submodule.subtype_injective _)
    (χ ∘ₗ ((pPowerTorsion p A M).restrictScalarsEquiv ℤ_[p] A M).restrictScalars ℤ_[p])
  obtain ⟨Φ, hΦ⟩ := projective_lifting_property (1 : Submodule ℤ_[p] ℚ_[p]).mkQ
    (χ' ∘ₗ π.restrictScalars ℤ_[p]) (Submodule.mkQ_surjective _)
  have hΦx (x : P₀) : Submodule.Quotient.mk (Φ x) = χ' (π x) := LinearMap.congr_fun hΦ x
  have hint (k : P₁) : (Φ ∘ₗ f.restrictScalars ℤ_[p]) k ∈ (1 : Submodule ℤ_[p] ℚ_[p]) := by
    rw [← Submodule.Quotient.mk_eq_zero, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      hΦx, hf.apply_apply_eq_zero, map_zero]
  refine ⟨LinearMap.padicIntCodRestrict _ hint, LinearMap.ext fun t ↦ ?_⟩
  obtain ⟨x, hx⟩ := hπ t
  rw [torsionDualMap_apply_of_extension hf hfi hπ _ Φ
    (LinearMap.coe_padicIntCodRestrict_apply _ hint) t hx, hΦx, hx]
  exact LinearMap.congr_fun hχ' t

end TorsionDual

end

section Bijective

/-!
## Kernel and cokernel of the connecting map

Throughout this section, the quotient $`M / M[p^{\infty}]` is assumed projective over
$`\mathbb{Z}_p`. Under this hypothesis, the kernel consists of the functionals extending along $`f`.
When $`P_0` is also projective, the connecting map induces the cokernel equivalence. Finite
generation of $`M` implies the common quotient-projectivity hypothesis.
-/

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Ring A] [SMul ℤ_[p] A]
  {P₁ P₀ M : Type*} [AddCommGroup P₁] [Module A P₁] [Module ℤ_[p] P₁] [IsScalarTower ℤ_[p] A P₁]
  [AddCommGroup P₀] [Module A P₀] [Module ℤ_[p] P₀] [IsScalarTower ℤ_[p] A P₀]
  [AddCommGroup M] [Module A M] [Module ℤ_[p] M] [IsScalarTower ℤ_[p] A M]
  {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] M}

variable [Module.Projective ℤ_[p] (M ⧸ pPowerTorsion p A M)]
  (hf : Function.Exact f π) (hfi : Function.Injective f) (hπ : Function.Surjective π)

omit [Module ℤ_[p] P₁] [IsScalarTower ℤ_[p] A P₁] in
/-- The surjection $`P_0 \to M` has a section over the projective quotient by {lean}`p`-power
torsion. -/
private theorem exists_section (hπ : Function.Surjective π) :
    ∃ σ : (M ⧸ pPowerTorsion p A M) →ₗ[ℤ_[p]] P₀,
      ∀ z, Submodule.Quotient.mk (π (σ z)) = z := by
  obtain ⟨σ, hσ⟩ := projective_lifting_property
    (((pPowerTorsion p A M).mkQ ∘ₗ π).restrictScalars ℤ_[p]) LinearMap.id
    ((Submodule.mkQ_surjective _).comp hπ)
  exact ⟨σ, fun z ↦ LinearMap.congr_fun hσ z⟩

/-- If the quotient of {lean}`M` by its {lean}`p`-power torsion is projective over $`\mathbb{Z}_p`,
the kernel of the connecting map consists exactly of the functionals that extend along {lean}`f`. In
particular, this holds when {lean}`M` is finitely generated over $`\mathbb{Z}_p`. -/
theorem ker_torsionDualMap :
    LinearMap.ker (torsionDualMap p hf hfi hπ) =
      LinearMap.range (f.restrictScalars ℤ_[p]).dualMap := by
  refine le_antisymm (fun ψ hψ ↦ ?_)
    (LinearMap.range_le_ker_iff.mpr (LinearMap.ext (torsionDualMap_dualMap hf hfi hπ)))
  obtain ⟨σ, hσ⟩ := exists_section (p := p) (A := A) hπ
  -- Subtracting the section projects `P₀` onto the preimage of the torsion.
  have hpr (x : P₀) : x - σ (Submodule.Quotient.mk (π x)) ∈ (pPowerTorsion p A M).comap π := by
    rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero, map_sub, Submodule.Quotient.mk_sub,
      hσ, sub_self]
  let pr : P₀ →ₗ[ℤ_[p]] (pPowerTorsion p A M).comap π :=
    { toFun x := ⟨_, hpr x⟩
      map_add' x y := Subtype.ext <| by
        simp only [map_add, Submodule.Quotient.mk_add, Submodule.coe_add]
        abel
      map_smul' c x := Subtype.ext <| by
        simp only [LinearMap.map_smul_of_tower, Submodule.Quotient.mk_smul, map_smul,
          Submodule.coe_smul_of_tower, RingHom.id_apply, smul_sub] }
  have hint (x : P₀) : extendDual hf hfi ψ (pr x) ∈ (1 : Submodule ℤ_[p] ℚ_[p]) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← torsionDualMap_eq hf hfi hπ, LinearMap.mem_ker.mp hψ,
      LinearMap.zero_apply]
  refine ⟨(extendDual hf hfi ψ ∘ₗ pr).padicIntCodRestrict hint,
    LinearMap.ext fun k ↦ Subtype.ext ?_⟩
  rw [LinearMap.dualMap_apply, LinearMap.restrictScalars_apply,
    LinearMap.coe_padicIntCodRestrict_apply, LinearMap.comp_apply]
  exact extendDual_eq_of_eq hf hfi ψ (pr (f k)) (k := k) (by
    simp [pr, hf.apply_apply_eq_zero])

variable (p) in
/-- *$`\operatorname{Ext}^1_{\mathbb{Z}_p}(M, \mathbb{Z}_p)` is the Pontryagin dual of the
{lean}`p`-power torsion of {lean}`M`.* For an exact sequence $`0 \to P_1 \to P_0 \to M \to 0` with
{lean}`P₀` and $`M / M[p^{\infty}]` projective over $`\mathbb{Z}_p`, the cokernel of
$`\operatorname{Hom}(P_0, \mathbb{Z}_p) \to \operatorname{Hom}(P_1, \mathbb{Z}_p)` is isomorphic to
$`\operatorname{Hom}_{\mathbb{Z}_p}(M[p^{\infty}], \mathbb{Q}_p / \mathbb{Z}_p)`, through the
connecting map {name}`TauCeti.torsionDualMap`. The projectivity of $`M / M[p^{\infty}]` holds in
particular when {lean}`M` is finitely generated over $`\mathbb{Z}_p`. -/
def torsionDualEquiv [Module.Projective ℤ_[p] P₀] :
    (Dual ℤ_[p] P₁ ⧸ LinearMap.range (f.restrictScalars ℤ_[p]).dualMap) ≃ₗ[ℤ_[p]]
      (pPowerTorsion p A M →ₗ[ℤ_[p]] ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) :=
  (Submodule.quotEquivOfEq _ _ (ker_torsionDualMap hf hfi hπ).symm).trans
    ((torsionDualMap p hf hfi hπ).quotKerEquivOfSurjective (torsionDualMap_surjective hf hfi hπ))

/-- {name}`TauCeti.torsionDualEquiv` sends the class of a functional to its image under the
connecting map. -/
@[simp]
theorem torsionDualEquiv_mk [Module.Projective ℤ_[p] P₀] (ψ : Dual ℤ_[p] P₁) :
    torsionDualEquiv p hf hfi hπ (Submodule.Quotient.mk ψ) = torsionDualMap p hf hfi hπ ψ := by
  simp [torsionDualEquiv]

end Bijective

end TauCeti
