/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HigherColeman.BGGExclusion
public import TauCeti.NumberTheory.HigherColeman.SiegelThreefold.SlopeBound
import scripts.DocRoles

set_option doc.verso true

/-!
# The BGG exclusion region of the Siegel threefold

This file evaluates the BGG exclusion region {name}`TauCeti.plusBGGSafeRegion` on the Siegel
threefold, with the conventions of {module}`TauCeti.NumberTheory.HigherColeman.SiegelThreefold`: the
Siegel Levi has Weyl group $`W_M = \{1, s_0\}` with $`w_0,M = s_0`, so the BGG spectral sequence has
one nonidentity column, that of $`v = s_0`.

On the stratum $`w = 1` of length $`0`, the two thresholds of this column are the algebraic bounds
$`a_1(s_0 \cdot \kappa) = s_0 (s_0 \cdot \kappa)` and $`a_1(s_0 \cdot \kappa) + 2\rho_{nc}` at the
dot translate. For a lattice weight $`\kappa = (m, (k_1, k_2))` they take the values
$`-m - k_1 - k_2` and $`3 - m - k_1 - k_2` on the cocharacter
$`t_2 = \operatorname{diag}(p^{-1}, p^{-1}, 1, 1)`, since $`t_2` pairs trivially with the root
$`e_1 - e_2` of the Levi; for $`m = -k_1 - k_2` these are $`0` and $`3`. So a slope $`\lambda` with
$`\langle \lambda, t_2 \rangle < 3 - m - k_1 - k_2` lies in the $`+` BGG exclusion region of
$`\kappa` on this stratum
({forward}`TauCeti.SiegelThreefold.mem_plusBGGSafeRegion_kostantRep_zero_of_siegelSlope_lt`); for
$`m = -k_1 - k_2` the test reads $`\langle \lambda, t_2 \rangle < 3`, which is the value on $`t_2`
of the sharp bound $`A_1` of the identity stratum.

## Main results

* {forward}`TauCeti.SiegelThreefold.mem_plusBGGSafeRegion_kostantRep_zero_of_siegelSlope_lt`: the
  $`t_2`-slope test for the $`+` BGG exclusion region on the stratum of length $`0`, using the value
  $`-m - k_1 - k_2` of $`a_1(s_0 \cdot \kappa)` on $`t_2`
  ({name}`TauCeti.SiegelThreefold.siegelSlope_shortReflection_smul_dotAction_shortReflection`).

## References

* G. Boxer and V. Pilloni, _Higher Coleman theory_, §5.14.3, Theorem 6.8.3 and Corollary 6.8.4.
-/

public section

open TensorProduct

namespace TauCeti.SiegelThreefold

open GLSymplecticFin SymplecticSimilitude RootPairing

/-- *The $`t_2`-slope test for the BGG exclusion region* on the stratum of length $`0`: for
$`\kappa = (m, (k_1, k_2))`, every slope $`\lambda` whose value on $`t_2` is less than
$`3 - m - k_1 - k_2` lies in the $`+` BGG exclusion region of $`\kappa` on this stratum, as it fails
the second threshold $`a_1(s_0 \cdot \kappa) + 2\rho_{nc}` of the column $`s_0`. For
$`m = -k_1 - k_2` the test reads $`\langle \lambda, t_2 \rangle < 3`. -/
theorem mem_plusBGGSafeRegion_kostantRep_zero_of_siegelSlope_lt {m k₁ k₂ : ℤ}
    {s : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)} (hs : siegelSlope s < (3 - m - k₁ - k₂ : ℤ)) :
    s ∈ plusBGGSafeRegion rootPairing base leviSet shortReflection (kostantRep 0)
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) := by
  rw [mem_plusBGGSafeRegion_iff_smul_dotAction shortReflection_mul_self]
  rintro v hv hv1 ⟨-, h⟩
  obtain rfl := (eq_one_or_eq_shortReflection_of_mem_parabolic hv).resolve_left hv1
  have h' := (siegelSlope_le_of_rootConeLE h).trans_lt hs
  rw [map_add, siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector, kostantRep_zero] at h'
  simp [siegelSlope_shortReflection_smul_dotAction_shortReflection] at h'
  linarith

end TauCeti.SiegelThreefold
