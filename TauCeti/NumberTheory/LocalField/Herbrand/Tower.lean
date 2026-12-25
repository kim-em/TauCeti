/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Herbrand.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Herbrand.IntegralClosure
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitivity of the Herbrand functions

Let $`M/K` be a finite Galois extension of nonarchimedean local fields with group $`G`, and let $`L`
be an intermediate field Galois over $`K`, so that $`H = \operatorname{Gal}(M/L)` is normal in $`G`
and restriction to $`L` identifies $`\operatorname{Gal}(L/K)` with $`G / H`. Herbrand's theorem
gives the *transitivity of the Herbrand functions*

$`\varphi_{M/K} = \varphi_{L/K} \circ \varphi_{M/L}` and
$`\psi_{M/K} = \psi_{M/L} \circ \psi_{L/K}`,

together with its integral form
$`\psi\mathbb{N}_{M/K} = \psi\mathbb{N}_{M/L} \circ \psi\mathbb{N}_{L/K}`.

## Main results

All declarations live in the namespace of
{forward}`TauCeti.LocalFieldsRamification.herbrand_tower`.

* {forward (full := TauCeti.LocalFieldsRamification.herbrand_tower)}`herbrand_tower`:
  $`\varphi_{M/K} = \varphi_{L/K} \circ \varphi_{M/L}`, as the identity
  $`\operatorname{herbrandOrderIso}(K, M) = \operatorname{herbrandOrderIso}(K, L) \circ \operatorname{herbrandOrderIso}(L, M)`
  of bundled order isomorphisms.
* {forward (full := TauCeti.LocalFieldsRamification.inverseHerbrand_tower)}`inverseHerbrand_tower`:
  $`\psi_{M/K} = \psi_{M/L} \circ \psi_{L/K}`, as the identity of the inverse order isomorphisms.
* {forward (full := TauCeti.LocalFieldsRamification.psiNat_tower)}`psiNat_tower`:
  $`\psi\mathbb{N}_{M/K} = \psi\mathbb{N}_{M/L} \circ \psi\mathbb{N}_{L/K}`.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §3, Proposition 15.
-/

public section
noncomputable section

open ValuativeRel

namespace TauCeti.LocalFieldsRamification

variable (K L M : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
  [Algebra K M] [ValuativeExtension K M]
  [IsScalarTower K L M]

/-! ### Transitivity of the Herbrand functions

Here $`L/K` and $`M/K` are Galois, so $`M/L` is Galois as well
({name}`IsGalois.tower_top_of_isGalois`). Since $`L` is an arbitrary field rather than an
{lean}`IntermediateField K M`, instance synthesis cannot recover {lean}`IsGalois L M` from the
instance {lean}`IsGalois K M` or {lean}`Module.Finite K M` from $`L/K` and $`M/L`; the statements
below therefore install them with {tactic}`haveI`. -/

variable [IsGalois K L] [IsGalois K M]

/-- *Transitivity of the Herbrand function* in a tower $`M/L/K` of Galois extensions:
$`\varphi_{M/K} = \varphi_{L/K} \circ \varphi_{M/L}`, as an identity of the bundled order
isomorphisms of {name}`RamificationIndexDomain`. -/
theorem herbrand_tower :
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI := IsGalois.tower_top_of_isGalois K L M
    herbrandOrderIso K M = (herbrandOrderIso L M).trans (herbrandOrderIso K L) := by
  have : Module.Finite K M := Module.Finite.trans L M
  have := IsGalois.tower_top_of_isGalois K L M
  let _ := IsScalarTower.to₁₃₄ 𝒪[K] K L M
  refine OrderIso.ext <| funext fun u ↦ Subtype.ext ?_
  simp only [OrderIso.trans_apply, herbrandOrderIso_apply,
    coe_herbrand_eq_herbrandFun_integralClosure K K M,
    coe_herbrand_eq_herbrandFun_integralClosure K L M,
    coe_herbrand_eq_herbrandFun_integralClosure K K L]
  exact TauCeti.IsLocalRing.herbrandFun_integralClosure_tower 𝒪[K] L u

/-- *Transitivity of the inverse Herbrand function* in a tower $`M/L/K` of Galois extensions:
$`\psi_{M/K} = \psi_{M/L} \circ \psi_{L/K}`, as an identity of the inverse order isomorphisms.
Inverting the composite $`\varphi_{L/K} \circ \varphi_{M/L}` reverses its order. -/
theorem inverseHerbrand_tower :
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI := IsGalois.tower_top_of_isGalois K L M
    (herbrandOrderIso K M).symm =
      (herbrandOrderIso K L).symm.trans (herbrandOrderIso L M).symm := by
  have : Module.Finite K M := Module.Finite.trans L M
  have := IsGalois.tower_top_of_isGalois K L M
  rw [herbrand_tower K L M, OrderIso.symm_trans]

/-- *Transitivity of the integral inverse Herbrand function*:
$`\psi\mathbb{N}_{M/K} = \psi\mathbb{N}_{M/L} \circ \psi\mathbb{N}_{L/K}`. -/
theorem psiNat_tower :
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI := IsGalois.tower_top_of_isGalois K L M
    psiNat K M = psiNat L M ∘ psiNat K L := funext fun n ↦ by
  have : Module.Finite K M := Module.Finite.trans L M
  have := IsGalois.tower_top_of_isGalois K L M
  have h : (⟨(psiNat K L n : ℝ), Nat.cast_mem_ramificationIndexDomain _⟩ :
        RamificationIndexDomain) =
      inverseHerbrand K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ :=
    Subtype.ext (coe_psiNat K L n)
  apply Nat.cast_injective (R := ℝ)
  rw [Function.comp_apply, coe_psiNat, coe_psiNat, h, ← herbrandOrderIso_symm_apply,
    inverseHerbrand_tower K L M, OrderIso.trans_apply, herbrandOrderIso_symm_apply,
    herbrandOrderIso_symm_apply]

end TauCeti.LocalFieldsRamification
