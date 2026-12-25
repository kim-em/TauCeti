/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin
import scripts.DocRoles

set_option doc.verso true

/-!
# Modular symbols with values in a representation

Let $`\Delta_0 = \operatorname{Div}^0(\mathbb{P}^1(\mathbb{Q}))` be the integral degree-zero
divisors on the cusps ({lean}`TauCeti.ModularSymbols.degreeZero ℤ`), on which
$`\operatorname{GL}(2, \mathbb{Q})` acts by Möbius transformations. For a subgroup
$`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` and a representation $`\rho` of $`\Gamma` on an
$`R`-module $`V`, the *$`V`-valued modular symbols* for $`\Gamma` are the $`\Gamma`-equivariant
additive maps
$`\operatorname{Symb}_\Gamma(V) = \operatorname{Hom}_{\mathbb{Z}[\Gamma]}(\Delta_0, V)`, that is,
the additive maps $`\varphi : \Delta_0 \to V` with $`\varphi(\gamma D) = \rho(\gamma) (\varphi D)`
for all $`\gamma \in \Gamma` and $`D \in \Delta_0`. When $`\rho(\gamma) v = v \mid \gamma^{-1}`
comes from a right action, this is the condition $`\varphi(\gamma D) = \varphi(D) \mid \gamma^{-1}`
of Pollack–Stevens. They form an $`R`-submodule of the additive maps $`\Delta_0 \to V`. The divisors
stay integral while the coefficients are over $`R`, so this is not an instance of Mathlib's
{name}`Representation.IntertwiningMap` or of the invariants of {name}`Representation.linHom`, which
take both sides over one ring.

This is the cohomological counterpart of the homological module of modular symbols
{name}`TauCeti.ModularSymbols` (a module of coinvariants of $`\Delta_0 \otimes V`): its symbols are
functions on paths between cusps, which is the form in which the period symbol of a cusp form, the
boundary map to group cohomology, and the overconvergent symbols of $`p`-adic interpolation are
written.

The divisor $`\{b\} - \{a\}`, which is zero when $`a = b`, is the oriented path from $`a` to $`b`
({name}`TauCeti.ModularSymbols.divisor`). The unimodular divisors $`\{g(0)\} - \{g(\infty)\}`,
$`g \in \operatorname{SL}(2, \mathbb{Z})` ({name}`TauCeti.ModularSymbols.unimodularDivisor`), span
$`\Delta_0` by Manin's lemma ({name}`TauCeti.ModularSymbols.span_degreeZeroRep_eq_top`), so an
additive map on $`\Delta_0` is determined by its values on them
({name}`TauCeti.ModularSymbols.addMonoidHom_ext_unimodular`), and a modular symbol by its values on
the unimodular divisors of a set of representatives of the right cosets
$`\Gamma \backslash \operatorname{SL}(2, \mathbb{Z})`. With the two-term and three-term Manin
relations among them ({name}`TauCeti.ModularSymbols.unimodularDivisor_mul_S`,
{name}`TauCeti.ModularSymbols.unimodularDivisor_add_mul_T_mul_S_add_mul_T_mul_S_sq`), this shows
that the module of modular symbols of the full modular group with trivial coefficients is zero.

## Main definitions

* {forward}`TauCeti.ModularSymbol.symb`: for a representation $`\rho` of $`\Gamma` on $`V`, the
  $`R`-module $`\operatorname{Symb}_\Gamma(V)` of $`V`-valued modular symbols.

## Main results

* {forward}`TauCeti.ModularSymbol.mem_symb_iff_divisor`: equivariance may be checked on paths.
* {forward}`TauCeti.ModularSymbol.eq_of_forall_unimodularDivisor_eq`: a modular symbol is determined
  by its values on the unimodular divisors of representatives of
  $`\Gamma \backslash \operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.ModularSymbol.symb_le_symb_comp_inclusion`: for $`\Gamma' \le \Gamma`, every
  $`\Gamma`-symbol is a $`\Gamma'`-symbol.
* {forward}`TauCeti.ModularSymbol.toAddSubmonoid_symb_eq_toAddSubmonoid_symb`: the additive view of
  $`\operatorname{Symb}_\Gamma(V)`, forgetting scalars, depends only on the action of $`\Gamma` on
  $`V`.
* {forward}`TauCeti.ModularSymbol.symb_trivial_eq_bot`:
  $`\operatorname{Symb}_{\operatorname{SL}(2, \mathbb{Z})}(V) = 0` for a trivial action.

## References

* R. Pollack and G. Stevens, _Overconvergent modular symbols and $`p`-adic $`L`-functions_,
  Ann. Sci. Éc. Norm. Supér. (4) *44* (2011), 1–42, §§2.1–2.2.
* Y. I. Manin, _Parabolic points and zeta functions of modular curves_, Izv. Akad. Nauk SSSR
  Ser. Mat. *36* (1972), 19–66, §1.
-/

public section

open MonoidAlgebra Matrix.SpecialLinearGroup ModularGroup OnePoint
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

/-! ### Modular symbols -/

section Symbol

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

variable {Γ : Subgroup SL(2, ℤ)} (ρ : Representation R Γ V)

/-- *The module of {lean}`V`-valued modular symbols*
$`\operatorname{Symb}_\Gamma(V) = \operatorname{Hom}_{\mathbb{Z}[\Gamma]}(\Delta_0, V)` for a
representation {lean}`ρ` of a subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` on {lean}`V`:
the additive maps $`\varphi` on the integral degree-zero divisors on the cusps with
$`\varphi(\gamma D) = \rho(\gamma) (\varphi D)` for every $`\gamma \in \Gamma`, where {lean}`Γ` acts
on the divisors by Möbius transformations. They form an {lean}`R`-submodule of the additive maps. -/
def symb : Submodule R (degreeZero ℤ →+ V) where
  carrier := {φ | ∀ (γ : Γ) (D : degreeZero ℤ), φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D) = ρ γ (φ D)}
  add_mem' {φ ψ} hφ hψ γ D := by
    simp only [AddMonoidHom.add_apply, hφ γ D, hψ γ D, map_add]
  zero_mem' γ D := by simp
  smul_mem' a φ hφ γ D := by
    simp only [AddMonoidHom.smul_apply, hφ γ D, _root_.map_smul]

variable {ρ}

@[simp]
theorem mem_symb_iff {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔
      ∀ (γ : Γ) (D : degreeZero ℤ), φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D) = ρ γ (φ D) :=
  Iff.rfl

/-- The equivariance of a modular symbol: $`\varphi(\gamma D) = \rho(\gamma) (\varphi D)`. -/
theorem apply_degreeZeroRep {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) (γ : Γ)
    (D : degreeZero ℤ) : φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D) = ρ γ (φ D) :=
  hφ γ D

/-- The value of a modular symbol on the translate by $`\gamma \in \Gamma` of the path from
{lean}`a` to {lean}`b`. -/
theorem apply_divisor_smul {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) (γ : Γ)
    (a b : OnePoint ℚ) :
    φ (divisor ℤ (mapGL ℚ (γ : SL(2, ℤ)) • a) (mapGL ℚ (γ : SL(2, ℤ)) • b)) =
      ρ γ (φ (divisor ℤ a b)) := by
  rw [← apply_degreeZeroRep hφ, degreeZeroRep_apply, degreeZeroGLRep_divisor]

/-- The value of a modular symbol on the unimodular divisor of $`\gamma g`, for
$`\gamma \in \Gamma`. -/
theorem apply_unimodularDivisor_mul {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) (γ : Γ)
    (g : SL(2, ℤ)) :
    φ (unimodularDivisor ℤ ((γ : SL(2, ℤ)) * g)) = ρ γ (φ (unimodularDivisor ℤ g)) := by
  rw [← apply_degreeZeroRep hφ, degreeZeroRep_apply, degreeZeroGLRep_mapGL_unimodularDivisor]

/-- The equivariance of a modular symbol may be checked on paths: an additive map {lean}`φ` on
$`\Delta_0` is a modular symbol as soon as
$`\varphi(\{\gamma b\} - \{\gamma a\}) = \rho(\gamma) \varphi(\{b\} - \{a\})` for all
$`\gamma \in \Gamma` and cusps $`a`, $`b`. -/
theorem mem_symb_iff_divisor {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔ ∀ (γ : Γ) (a b : OnePoint ℚ),
      φ (divisor ℤ (mapGL ℚ (γ : SL(2, ℤ)) • a) (mapGL ℚ (γ : SL(2, ℤ)) • b)) =
        ρ γ (φ (divisor ℤ a b)) := by
  refine ⟨fun hφ ↦ apply_divisor_smul hφ, fun h γ ↦ ?_⟩
  -- Both sides of the equivariance are additive maps on `Δ₀` agreeing on unimodular divisors.
  refine DFunLike.congr_fun (addMonoidHom_ext_unimodular (V := V)
    (φ := φ.comp (degreeZeroRep ℤ (γ : SL(2, ℤ))).toAddMonoidHom)
    (ψ := (ρ γ).toAddMonoidHom.comp φ) fun g ↦ ?_)
  simpa [degreeZeroRep_apply, unimodularDivisor_def] using h γ _ _

/-- A modular symbol for {lean}`Γ` is determined by its values on the unimodular divisors
$`\{t(0)\} - \{t(\infty)\}` for $`t` running over a set {lean}`s` meeting every right coset
$`\Gamma g` of $`\operatorname{SL}(2, \mathbb{Z})`. -/
theorem eq_of_forall_unimodularDivisor_eq {s : Set SL(2, ℤ)}
    (hs : ∀ g : SL(2, ℤ), ∃ γ ∈ Γ, ∃ t ∈ s, γ * t = g) {φ ψ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb ρ) (hψ : ψ ∈ symb ρ)
    (h : ∀ t ∈ s, φ (unimodularDivisor ℤ t) = ψ (unimodularDivisor ℤ t)) : φ = ψ := by
  refine addMonoidHom_ext_unimodular fun g ↦ ?_
  obtain ⟨γ, hγ, t, ht, rfl⟩ := hs g
  rw [apply_unimodularDivisor_mul hφ ⟨γ, hγ⟩, apply_unimodularDivisor_mul hψ ⟨γ, hγ⟩, h t ht]

/-- For a subgroup $`\Gamma' \le \Gamma`, every modular symbol for {lean}`Γ` is a modular symbol for
{lean}`Γ'`, with the restricted representation. -/
theorem symb_le_symb_comp_inclusion {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    symb ρ ≤ symb (ρ.comp (Subgroup.inclusion h)) :=
  fun _ hφ γ D ↦ hφ (Subgroup.inclusion h γ) D

/-- Membership in $`\operatorname{Symb}_\Gamma(V)` depends only on the action of {lean}`Γ` on
{lean}`V`, not on the scalars: two representations of {lean}`Γ` on {lean}`V` over different
semirings with the same underlying maps have the same modular symbols, as an additive submonoid of
$`\Delta_0 \to V`. -/
theorem toAddSubmonoid_symb_eq_toAddSubmonoid_symb {S : Type*} [Semiring S] [Module S V]
    {σ : Representation S Γ V} (h : ∀ (γ : Γ) (v : V), ρ γ v = σ γ v) :
    (symb ρ).toAddSubmonoid = (symb σ).toAddSubmonoid := by
  ext φ
  simp only [Submodule.mem_toAddSubmonoid, mem_symb_iff, h]

/-- The modular symbols of the full modular group $`\operatorname{SL}(2, \mathbb{Z})` with values in
a trivial representation vanish. -/
theorem symb_trivial_eq_bot (ρ : Representation R (⊤ : Subgroup SL(2, ℤ)) V) [ρ.IsTrivial] :
    symb ρ = ⊥ := by
  refine eq_bot_iff.2 fun φ hφ ↦ (Submodule.mem_bot R).2 ?_
  -- Every unimodular divisor has the same value `v` as `{0} - {∞}`.
  have hconst (g : SL(2, ℤ)) : φ (unimodularDivisor ℤ g) = φ (unimodularDivisor ℤ 1) := by
    simpa [ρ.isTrivial_apply] using apply_unimodularDivisor_mul hφ ⟨g, Subgroup.mem_top g⟩ 1
  have hv : φ (unimodularDivisor ℤ 1) = 0 := by
    -- `2 v = 0` from the two-term relation.
    have h2 := congrArg φ (neg_add_cancel (unimodularDivisor ℤ 1))
    rw [map_add, map_zero, ← unimodularDivisor_mul_S, hconst (1 * S)] at h2
    -- `3 v = 0` from the three-term relation.
    have h3 := congrArg φ (unimodularDivisor_add_mul_T_mul_S_add_mul_T_mul_S_sq (R := ℤ) 1)
    rwa [map_add, map_add, map_zero, hconst (1 * (T * S)), hconst (1 * (T * S) ^ 2), h2,
      zero_add] at h3
  -- The values on the unimodular divisors determine the symbol.
  exact addMonoidHom_ext_unimodular fun g ↦ by rw [hconst, hv, AddMonoidHom.zero_apply]

end Symbol

end TauCeti.ModularSymbol
