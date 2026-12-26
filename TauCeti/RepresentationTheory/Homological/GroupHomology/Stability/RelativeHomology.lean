/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Stability.CoefficientSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative groups of a coefficient system

For a coefficient system $`\rho` over a ring $`R`, the stabilization
$`\operatorname{GL}_n(R) \longrightarrow \operatorname{GL}_{n+1}(R)`,
$`g \mapsto \operatorname{diag}(g, 1)`, together with the structure map
$`F_n : \rho_n \to \rho_{n+1}`, defines the relative group homology

$`\operatorname{Rel}_m^n(\rho) = H_m(\operatorname{GL}_{n+1}(R), \operatorname{GL}_n(R); \rho_{n+1}, \rho_n)`,

that is, {forward}`TauCeti.GLCoefficientSystem.relativeHomology` applied to $`\rho`, $`n` and
$`m` (van der Kallen 1980, §5, with the relative groups of 3.8). It sits in
the long exact sequence of relative group homology
({name}`TauCeti.relativeGroupHomology.exact_map_ι` and its siblings), whose first map is the
stabilization map
$`H_m(\operatorname{GL}_n(R); \rho_n) \longrightarrow H_m(\operatorname{GL}_{n+1}(R); \rho_{n+1})`
on homology. Homological stability with twisted coefficients is the vanishing of
$`\operatorname{Rel}_m^n(\rho)` for $`n` large compared with $`m`; through the long exact sequence
this makes the stabilization maps onto ({name}`TauCeti.relativeGroupHomology.epi_map_of_isZero`) and
injective ({name}`TauCeti.relativeGroupHomology.mono_map_of_isZero`).

Group homology with integral coefficients needs the groups $`\operatorname{GL}_n(R)` and the modules
$`\rho_n` to live in {lean}`Type`, the universe of $`\mathbb{Z}`, so the rings and coefficient
systems here do too.

In degree $`0` the relative groups of a constant system vanish, since its structure maps are the
identity ({forward}`TauCeti.GLCoefficientSystem.isZero_relativeHomology_const_zero`).

## Main definitions

* {forward}`TauCeti.GLCoefficientSystem.relativeHomology`: the relative groups
  $`\operatorname{Rel}_m^n(\rho)`.

## Main results

* {forward}`TauCeti.GLCoefficientSystem.isZero_relativeHomology_zero_of_surjective`:
  $`\operatorname{Rel}_0^n(\rho)` vanishes when the structure map $`F_n` is onto.
* {forward}`TauCeti.GLCoefficientSystem.isZero_relativeHomology_const_zero`:
  $`\operatorname{Rel}_0^n` of a constant system vanishes.

## References

* W. van der Kallen, _Homology stability for linear groups_, Invent. Math. 60 (1980), 269–295,
  3.8–3.10 and §5.
-/

public section

open CategoryTheory Limits

namespace TauCeti.GLCoefficientSystem

variable {R : Type} [Ring R] (ρ : GLCoefficientSystem.{0, 0} R)

/-- The *relative groups*
$`\operatorname{Rel}_m^n(\rho) = H_m(\operatorname{GL}_{n+1}(R), \operatorname{GL}_n(R); \rho_{n+1}, \rho_n)`
of a coefficient system {lean}`ρ`: the relative group homology of the stabilization
$`g \mapsto \operatorname{diag}(g, 1)` together with the structure map
$`F_n : \rho_n \to \rho_{n+1}`. -/
noncomputable abbrev relativeHomology (n m : ℕ) : ModuleCat ℤ :=
  relativeGroupHomology (stabilizeGL R (Nat.le_succ n)) (ρ.mapHom n) m

/-- If the structure map $`F_n : \rho_n \to \rho_{n+1}` is onto, then
$`\operatorname{Rel}_0^n(\rho)` vanishes. -/
theorem isZero_relativeHomology_zero_of_surjective {n : ℕ}
    (h : Function.Surjective (ρ.map n)) : IsZero (ρ.relativeHomology n 0) :=
  relativeGroupHomology.isZero_zero_of_surjective _ _ fun y => by
    obtain ⟨x, rfl⟩ := h y
    exact ⟨x, mapHom_hom_apply ρ n x⟩

/-- The relative groups $`\operatorname{Rel}_0^n` of a constant coefficient system vanish: the
stabilization map
$`H_0(\operatorname{GL}_n(R); A) \longrightarrow H_0(\operatorname{GL}_{n+1}(R); A)` is the identity
of {lean}`A`. -/
theorem isZero_relativeHomology_const_zero (A : Type) [AddCommGroup A] (n : ℕ) :
    IsZero ((const R A).relativeHomology n 0) :=
  isZero_relativeHomology_zero_of_surjective _ fun x => ⟨x, const_map_apply A n x⟩

end TauCeti.GLCoefficientSystem
