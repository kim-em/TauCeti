/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Selmer modules of Galois cocycles unramified outside a set of places

Let $`E` be a field (a number field in the case of interest) inside a field $`\Omega`, and
$`G_E = \operatorname{Gal}(\Omega/E)`, the group $`\operatorname{Aut}_E(\Omega)` of $`E`-algebra
automorphisms of $`\Omega` with the Krull topology. For a set $`T` of finite places of $`E`,
$`I_T \subseteq G_E` ({name}`TauCeti.GaloisRep.inertiaAbove` applied to $`E`, $`\Omega` and $`T`, in
{module}`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above`) is the union of the
inertia groups at the places of $`\Omega` above the places of $`T`.

For a map $`\rho : G_E \to M_n(O)`, an $`O`-module $`B`, a set $`S` of finite places of $`E` and a
set $`L` of relations (finitely supported functions $`G_E \to M_n(O)`), the *Selmer module* of the
locally constant $`\rho`-cocycles $`c : G_E \to B^n` unramified outside $`S` and obeying $`L` is
{name}`TauCeti.cocycleSelmerModule` applied to $`O`, $`B^n`, $`\rho`, $`I_{S^c}` and $`L`, with
$`M_n(O)` acting on $`B^n` through the scoped instance {name}`Matrix.Module.matrixModule`: its
members are the locally constant $`c` with $`c(gh) = c(g) + \rho(g) c(h)` that vanish on the
inertia groups at the places of $`\Omega` over the places outside $`S` and satisfy
$`\sum_g R(g) c(g) = 0` for every $`R \in L`. The general theory of these modules, including
functoriality in $`B` and the comparison of the coefficients $`O/a` and $`K/O`, is in
{module}`TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic`; this file
records the consequences of the properties of $`I_T` for the dependence on $`S`.

## Main results

* {forward}`TauCeti.GaloisRep.apply_eq_zero_of_mem_cocycleSelmerModule_inertiaAbove_compl`: a member
  of the Selmer module unramified outside $`S` vanishes on the inertia group of every place of
  $`\Omega` over a finite place outside $`S`.
* {forward}`TauCeti.GaloisRep.cocycleSelmerModule_inertiaAbove_compl_mono`: enlarging $`S` and
  dropping relations enlarges the Selmer module.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] {O Λ V : Type*} [CommSemiring O]
  [Semiring Λ] [Algebra O Λ] [AddCommMonoid V] [Module Λ V] [Module O V] [IsScalarTower O Λ V]
  {ρ : (Ω ≃ₐ[E] Ω) → Λ} {S : Set (HeightOneSpectrum (𝓞 E))} {L : Set ((Ω ≃ₐ[E] Ω) →₀ Λ)}

/-- *A cocycle unramified outside {lean}`S` vanishes on inertia outside {lean}`S`*: a member of the
Selmer module unramified outside {lean}`S` vanishes on the inertia group of every place of {lean}`Ω`
above a finite place $`v \notin S`. -/
theorem apply_eq_zero_of_mem_cocycleSelmerModule_inertiaAbove_compl {c : (Ω ≃ₐ[E] Ω) → V}
    (hc : c ∈ cocycleSelmerModule O V ρ (inertiaAbove E Ω Sᶜ) L) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S) {A : ValuationSubring Ω} (hA : A.IsCenteredAt v.asIdeal)
    {σ : A.decompositionSubgroup E} (hσ : σ ∈ A.inertiaSubgroup E) : c σ = 0 :=
  apply_eq_zero_of_mem_cocycleSelmerModule hc
    (map_inertiaSubgroup_subset_inertiaAbove (T := Sᶜ) hv hA ⟨σ, hσ, rfl⟩)

/-- *Monotonicity in {lean}`S` and {lean}`L`*: allowing ramification at more places and dropping
relations enlarges the Selmer module. -/
theorem cocycleSelmerModule_inertiaAbove_compl_mono {S' : Set (HeightOneSpectrum (𝓞 E))}
    (hS : S ⊆ S') {L' : Set ((Ω ≃ₐ[E] Ω) →₀ Λ)} (hL : L' ⊆ L) :
    cocycleSelmerModule O V ρ (inertiaAbove E Ω Sᶜ) L ≤
      cocycleSelmerModule O V ρ (inertiaAbove E Ω S'ᶜ) L' :=
  cocycleSelmerModule_anti (inertiaAbove_mono (Set.compl_subset_compl.mpr hS)) hL

end TauCeti.GaloisRep
