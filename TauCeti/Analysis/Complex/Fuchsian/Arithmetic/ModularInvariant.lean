/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.ModularInvariant
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Map
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The modular invariant on a modular curve

Let $`H \le \operatorname{SL}(2, \mathbb{Z})` be a subgroup. The modular invariant $`j` is invariant
under $`\operatorname{SL}(2, \mathbb{Z})`, so it defines a function {forward}`Subgroup.jQuotient` on
the coarse quotient $`Y(H) = H \backslash \mathbb{H}`: the pullback of the level-one function
{name}`TauCeti.ModularGroup.jQuotient` along the projection $`Y(H) \to Y(1)`.

When $`H` has finite index, this function is proper ({forward}`Subgroup.isProperMap_jQuotient`): the
preimage of every compact subset of $`\mathbb{C}` is compact. It factors through three proper maps.
First, $`Y(H)` is homeomorphic to the coarse quotient of $`\mathbb{H}` by the effective image of
$`H` in $`\operatorname{PSL}(2, \mathbb{R})` ({name}`Subgroup.orbitRelQuotientHomeomorphMap`).
Second, the projection from that quotient to $`Y(1)` is proper, since the compactified quotient
$`X(H)` is compact ({name}`Subgroup.isProperMap_map_of_le`). Third, the level-one function is
proper, since the only pole of $`j` on $`X(1)` is the cusp
({name}`TauCeti.ModularGroup.isProperMap_jQuotient`).

## Main definitions

* {forward}`Subgroup.jQuotient`: the modular invariant on the coarse quotient
  $`H \backslash \mathbb{H}`.

## Main results

* {forward}`Subgroup.jQuotient_mk`: {forward}`Subgroup.jQuotient` takes the value $`j(z)` at the
  orbit of $`z`.
* {forward}`Subgroup.isProperMap_jQuotient`: for $`H` of finite index, the modular invariant is a
  proper map {forward_lean}`H \ ℍ → ℂ`.

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, §§2.4 and 3.1 for the
  compactified modular curve, and §3.2, p. 73, for the behaviour of $`j` at the cusp.
-/

public noncomputable section

open MulAction UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- *The modular invariant on $`H \backslash \mathbb{H}`.* For a subgroup
$`H \le \operatorname{SL}(2, \mathbb{Z})`, the modular invariant $`j`, which is invariant under
$`\operatorname{SL}(2, \mathbb{Z})`, as a function on the coarse quotient of $`\mathbb{H}` by
{lean}`H`. -/
def jQuotient : orbitRel.Quotient H ℍ → ℂ :=
  Quotient.lift TauCeti.ModularForm.j fun z w h ↦ by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    rw [smul_def]
    exact TauCeti.ModularForm.j_smul_SL2Z g w

/-- {name}`Subgroup.jQuotient` takes the value $`j(z)` at the orbit of {lean}`z`. -/
@[simp]
theorem jQuotient_mk (z : ℍ) : H.jQuotient (Quotient.mk _ z) = TauCeti.ModularForm.j z :=
  (rfl)

/-- *The modular invariant is proper on $`H \backslash \mathbb{H}`.* For a finite-index subgroup
$`H \le \operatorname{SL}(2, \mathbb{Z})`, the modular invariant is a proper map
$`H \backslash \mathbb{H} \to \mathbb{C}`: the preimage of every compact set is compact. It is the
homeomorphism onto the coarse quotient by the effective image of {lean}`H` in
$`\operatorname{PSL}(2, \mathbb{R})`, followed by the proper projection to $`Y(1)` and the proper
level-one modular invariant. -/
theorem isProperMap_jQuotient [H.FiniteIndex] : IsProperMap H.jQuotient := by
  have h := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hj : H.jQuotient = TauCeti.ModularGroup.jQuotient ∘
      Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) h) ∘
      H.orbitRelQuotientHomeomorphMap sl2zToPSL2R_smul := by
    funext q
    induction q using Quotient.inductionOn with
    | h z => simp
  rw [hj]
  exact TauCeti.ModularGroup.isProperMap_jQuotient.comp
    ((isProperMap_map_of_le h).comp (H.orbitRelQuotientHomeomorphMap sl2zToPSL2R_smul).isProperMap)

end Subgroup
