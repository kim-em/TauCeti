/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.Analysis.Polynomial.Monic.Ultrametric
import TauCeti.RepresentationTheory.Character.Charpoly.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Ultrametric characteristic-polynomial cancellation from trace identities

Over an additively torsion-free ultrametric normed commutative ring $`K` with multiplicative norm,
if two finite free representations $`\rho` and $`\sigma` of a monoid $`G` satisfy
$`\operatorname{tr}(\sigma(g)) = \operatorname{tr}(\rho(g)) - \sum_l \psi_l(g)` for a finite family
of scalar characters $`\psi_l`, monoid homomorphisms from $`G` to $`K`, then
$`\operatorname{charpoly}(\rho(g))` factors as
$`\operatorname{charpoly}(\sigma(g)) \cdot \prod_l (X - C(\psi_l(g)))`
({name}`Representation.charpoly_eq_mul_prod_of_trace_eq_sub_sum`). By ultrametric monic factor
cancellation ({name}`Polynomial.Monic.norm_coeff_le_of_mul`), any coefficientwise norm bound on
$`\operatorname{charpoly}(\rho(g)) - Q \cdot \prod_l (X - C(\psi_l(g)))` passes directly to
$`\operatorname{charpoly}(\sigma(g)) - Q`.

## Main results

* {forward}`Representation.norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum`: transfers a
  coefficientwise norm bound on
  $`\operatorname{charpoly}(\rho(g)) - Q \cdot \prod_l (X - C(\psi_l(g)))` to
  $`\operatorname{charpoly}(\sigma(g)) - Q` for finite free representations over an ultrametric
  normed commutative ring with multiplicative norm and unique division.
* {forward}`Representation.norm_coeff_charpoly_sub_le_of_character_eq_sub_sum`: specialization over
  a characteristic-zero ultrametric normed field taking {name}`Representation.character` and
  $`K^x`-valued characters $`\psi`, a family indexed by $`\iota` of monoid homomorphisms from $`G`
  to $`K^\times`.

## Provenance

Factored from [New.GaloisRep.Attached.exists\_attached\_of\_mul\_prod][AllRanks-303] in
[src/Lib/GaloisRep/Main/AllRanks.lean][AllRanks] of grh-lean (https://github.com/lsernau/grh-lean
at commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

[AllRanks]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/AllRanks.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[AllRanks-303]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/AllRanks.lean#L303
-/

public section

open Polynomial
open scoped Polynomial

namespace Representation

/-- If {lean}`ρ` and {lean}`σ` are finite free representations of a monoid {lean}`G` over an
ultrametric normed commutative ring {lean}`K` with multiplicative norm and unique division
satisfying $`\operatorname{tr}(\sigma(g)) = \operatorname{tr}(\rho(g)) - \sum_l \psi_l(g)` for a
finite family of scalar characters $`\psi_l`, monoid homomorphisms from $`G` to $`K`, then any
coefficientwise norm bound on {lean}`(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g))` passes to
{lean}`(σ g).charpoly - Q`. -/
theorem norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum {G K M N ι : Type*} [Monoid G]
    [NormedCommRing K] [NormMulClass K] [HasUniqueDiv K] [IsUltrametricDist K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Free K N] [Module.Finite K N] [Fintype ι]
    (ρ : Representation K G M) (σ : Representation K G N) {ψ : ι → G →* K}
    (hσ : ∀ g : G, LinearMap.trace K N (σ g) = LinearMap.trace K M (ρ g) - ∑ l : ι, ψ l g)
    {g : G} {Q : K[X]} {η : ℝ}
    (hbound : ∀ i : ℕ, ‖((ρ g).charpoly - Q * ∏ l : ι, (X - C (ψ l g))).coeff i‖ ≤ η)
    (i : ℕ) :
    ‖((σ g).charpoly - Q).coeff i‖ ≤ η := by
  have hcp := charpoly_eq_mul_prod_of_trace_eq_sub_sum (ρ := ρ) (σ := σ) (ψ := ψ) hσ g
  refine Polynomial.Monic.norm_coeff_le_of_mul (q := ∏ l : ι, (X - C (ψ l g)))
    (Polynomial.monic_prod_X_sub_C _ _) (fun j ↦ ?_) i
  rw [sub_mul, ← hcp]
  exact hbound j

/-- Specialization of {name}`Representation.norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum` over a
characteristic-zero ultrametric normed field taking a character identity
{lean}`σ.character g = ρ.character g - ∑ l, (ψ l g : K)` for $`K^x`-valued characters {lean}`ψ`. -/
theorem norm_coeff_charpoly_sub_le_of_character_eq_sub_sum {G K M N ι : Type*} [Monoid G]
    [NormedField K] [CharZero K] [IsUltrametricDist K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [Fintype ι]
    (ρ : Representation K G M) (σ : Representation K G N) {ψ : ι → G →* Kˣ}
    (hσ : ∀ g : G, σ.character g = ρ.character g - ∑ l : ι, (ψ l g : K))
    {g : G} {Q : K[X]} {η : ℝ}
    (hbound : ∀ i : ℕ, ‖((ρ g).charpoly - Q * ∏ l : ι, (X - C (ψ l g : K))).coeff i‖ ≤ η)
    (i : ℕ) :
    ‖((σ g).charpoly - Q).coeff i‖ ≤ η :=
  norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum ρ σ (ψ := fun l ↦ (Units.coeHom K).comp (ψ l))
    (fun g ↦ by
      simpa only [Representation.character, MonoidHom.comp_apply, Units.coeHom_apply] using hσ g)
    (fun j ↦ by simpa only [MonoidHom.comp_apply, Units.coeHom_apply] using hbound j) i

end Representation
