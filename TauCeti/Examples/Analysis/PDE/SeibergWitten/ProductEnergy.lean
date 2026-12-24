/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the energy identity of a two-form on a product with a circle

On a product $`X = S^1 \times Y` with unit vector field $`T = \partial_s`, the unperturbed
Seiberg–Witten equations give the integrated identity
$`0 = \|\nabla_T \psi\|^2 + \|B_A \psi\|^2 + \|\iota_T F_A\|^2 + 2\pi^2 \langle c_1(L)^2, [X] \rangle`.
Its curvature terms come from the pointwise identity
$`2 \langle ds \land \iota_T F, F^+ \rangle \, \mathrm{dvol} = |\iota_T F|^2 \, \mathrm{dvol} + (F \land F) / 2`
for a real two-form $`F` ({name}`Orientation.inner_ιMulti_twoVectorContraction_add_hodgeStar`). This
file checks that identity on a two-form split along the circle, $`F = ds \land a + b`, where $`a` is
a covector and $`b` a two-vector of $`Y`, as $`F = i F_A` is for a connection pulled back to $`X` up
to its $`ds`-component.

Work in an oriented four-dimensional real inner product space $`V` with a unit vector $`s`, standing
for $`ds`, a vector $`a \perp s` and a two-vector $`b` with $`s \lrcorner b = 0`. Then, writing
$`s \land a` for
{forward_lean (ns := TauCeti.Examples.ProductEnergy)}`exteriorPower.ιMulti ℝ 2 ![(s : EuclideanSpace ℝ (Fin 4)), a]`:

* $`\iota_T F = a`: the contraction of $`F` by $`s` is $`a`
  ({forward (full := TauCeti.Examples.ProductEnergy.twoVectorContraction_ιMulti_add_apply)}`twoVectorContraction_ιMulti_add_apply`);
* $`F \land F = 2 ds \land a \land b`: the squares of $`s \land a` and of $`b` vanish, the latter
  because $`b` lives on the three-dimensional complement of $`s`, and the two-forms $`s \land a` and
  $`b` commute ({name}`TauCeti.ExteriorAlgebra.ι_mul_ι_add_mul_self`), so
  $`\operatorname{vol} (F \land F) = 2 \operatorname{vol} (s \land a \land b)` for any volume form
  $`\operatorname{vol}`
  ({forward (full := TauCeti.Examples.ProductEnergy.wedgePairing_ιMulti_add_self)}`wedgePairing_ιMulti_add_self`);
* hence
  $`2 \langle ds \land a, F^+ \rangle \, \mathrm{dvol} = |a|^2 \, \mathrm{dvol} + ds \land a \land b`,
  with $`2 F^+ = F + \star F`
  ({forward (full := TauCeti.Examples.ProductEnergy.inner_ιMulti_add_hodgeStar_ιMulti_add)}`inner_ιMulti_add_hodgeStar_ιMulti_add`):
  both sides of the pointwise identity equal $`|a|^2 \, \mathrm{dvol} + ds \land a \land b`.

## References

* S. Baldridge, _Seiberg–Witten invariants, orbifolds, and circle actions_, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti.Examples.ProductEnergy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {s a : V} {b : ⋀[ℝ]^2 V}

/-- *$`\iota_T F = a`.* If {lean}`s` is a unit vector, $`a \perp s` and $`s \lrcorner b = 0`, then
the contraction of $`F = s \land a + b` by {lean}`s` is {lean}`a`. -/
theorem twoVectorContraction_ιMulti_add_apply (hs : ‖s‖ = 1) (hsa : ⟪s, a⟫ = 0)
    (hb : twoVectorContraction b s = 0) :
    twoVectorContraction (ιMulti ℝ 2 ![s, a] + b) s = a := by
  rw [twoVectorContraction_add, LinearMap.add_apply, hb, twoVectorContraction_ιMulti]
  simp [hsa, hs]

variable [FiniteDimensional ℝ V]

/-- *$`F \land F = 2 ds \land a \land b`.* In a four-dimensional space with a volume equivalence
{lean}`vol`, if $`s \ne 0` and $`s \lrcorner b = 0`, then $`F = s \land a + b` satisfies
$`\operatorname{vol} (F \land F) = 2 \operatorname{vol} (s \land a \land b)`. -/
theorem wedgePairing_ιMulti_add_self (vol : ⋀[ℝ]^(finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (hkk : 2 + 2 = finrank ℝ V) (hs : s ≠ 0) (hb : twoVectorContraction b s = 0) :
    wedgePairing vol hkk (ιMulti ℝ 2 ![s, a] + b) (ιMulti ℝ 2 ![s, a] + b) =
      2 * wedgePairing vol hkk (ιMulti ℝ 2 ![s, a]) b := by
  -- The functional `‖s‖⁻² ⟪s, ·⟫` takes the value `1` on `s` and kills `b`.
  have hss : ((‖s‖ ^ 2)⁻¹ • innerₗ V s) s = 1 := by
    rw [LinearMap.smul_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
      inv_mul_cancel₀ (by positivity)]
  have hdb : CliffordAlgebra.contractLeft ((‖s‖ ^ 2)⁻¹ • innerₗ V s)
      (b : ExteriorAlgebra ℝ V) = 0 := by
    rw [map_smul, LinearMap.smul_apply, ← TauCeti.ι_twoVectorContraction, hb, map_zero, smul_zero]
  have hwedge : wedge ℝ V 2 2 (ιMulti ℝ 2 ![s, a] + b) (ιMulti ℝ 2 ![s, a] + b) =
      2 • wedge ℝ V 2 2 (ιMulti ℝ 2 ![s, a]) b := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, exteriorPower.coe_wedge, exteriorPower.coe_wedge,
      Submodule.coe_add, exteriorPower.coe_ιMulti_two]
    exact TauCeti.ExteriorAlgebra.ι_mul_ι_add_mul_self hss (by omega) a b.property hdb
  simp only [LinearMap.compr₂_apply, hwedge, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

variable {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))

/-- *The pointwise energy identity for $`F = ds \land a + b`.* In an oriented four-dimensional
space, if {lean}`s` is a unit vector, $`a \perp s` and $`s \lrcorner b = 0`, then
$`F = s \land a + b` satisfies
$`\langle s \land a, F + \star F \rangle = \|a\|^2 + \operatorname{vol}(s \land a \land b)`: both
sides of
$`2 \langle ds \land \iota_T F, F^+ \rangle \, \mathrm{dvol} = |\iota_T F|^2 \, \mathrm{dvol} + (F \land F) / 2`
equal $`|a|^2 \, \mathrm{dvol} + ds \land a \land b`. -/
theorem inner_ιMulti_add_hodgeStar_ιMulti_add (hkk : 2 + 2 = finrank ℝ V) (hs : ‖s‖ = 1)
    (hsa : ⟪s, a⟫ = 0) (hb : twoVectorContraction b s = 0) :
    ⟪ιMulti ℝ 2 ![s, a], ιMulti ℝ 2 ![s, a] + b + o.hodgeStar hkk (ιMulti ℝ 2 ![s, a] + b)⟫ =
      ‖a‖ ^ 2 + wedgePairing o.volumeEquiv hkk (ιMulti ℝ 2 ![s, a]) b := by
  have hs₀ : s ≠ 0 := norm_ne_zero_iff.1 (hs ▸ one_ne_zero)
  have h := o.inner_ιMulti_twoVectorContraction_add_hodgeStar hkk hs (ιMulti ℝ 2 ![s, a] + b)
  rw [twoVectorContraction_ιMulti_add_apply hs hsa hb,
    wedgePairing_ιMulti_add_self o.volumeEquiv hkk hs₀ hb] at h
  rw [h]
  ring

end TauCeti.Examples.ProductEnergy
