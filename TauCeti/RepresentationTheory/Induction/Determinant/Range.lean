/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Determinant.Basic

import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RepresentationTheory.Coinduced
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of a representation induced along an injective homomorphism

For an injective homomorphism $`\iota : G' \to G` whose image has finite index and a representation
$`\rho` of $`G'`, the coinduced representation $`\operatorname{coind}(\iota, \rho)` is the coinduced
representation along the inclusion of the image $`\operatorname{range}(\iota)`, of $`\rho`
transported along $`G' \simeq_{*} \operatorname{range}(\iota)`: both live on the same functions
$`f : G \to V` with $`f(\iota(g') \cdot x) = \rho(g', f(x))`
({name}`Representation.coindV_range_subtype`). So the determinant formula for induction from a
subgroup ({name}`Representation.det_coind_apply`) gives

$`\det(\operatorname{Ind}_{G'}^G \rho)(g) = \operatorname{sgn}_{G/\iota G'}(g)^r \cdot \det\rho(\operatorname{Ver}(g))`,

where $`\operatorname{Ver}` is the transfer $`G \to \operatorname{range}(\iota)` followed by
$`\operatorname{range}(\iota) \simeq_{*} G'`
({forward}`Representation.det_coind_apply_of_injective`,
{forward}`Representation.detChar_coind_of_injective`).

## References

* P. Deligne, _Les constantes des équations fonctionnelles des fonctions L_, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §1, Prop. 1.2, p. 508.
-/

public section

open Module

namespace Representation

variable {k G G' V : Type*} [CommRing k] [Group G] [Group G'] [AddCommGroup V] [Module k V]
  (ι : G' →* G) (hι : Function.Injective ι) (ρ : Representation k G' V)

variable [ι.range.FiniteIndex]

/-- *The determinant of a representation induced along an injective homomorphism.* For
{lean}`ι : G' →* G` injective with image of finite index and {lean}`ρ` a representation of
{lean}`G'` on a finite free module of rank $`r`,
$`\det(\operatorname{Ind}_{G'}^G \rho)(g) = \operatorname{sgn}_{G/\iota G'}(g)^r \cdot \det\rho(\operatorname{Ver}(g))`,
where $`\operatorname{Ver}` is the transfer to the image followed by {lean}`ι.range ≃* G'`. -/
theorem det_coind_apply_of_injective [Module.Free k V] [Module.Finite k V] (g : G) :
    LinearMap.det (coind ι ρ g) =
      ((ι.range.quotientSign g : ℤ) : k) ^ finrank k V *
        (MonoidHom.transfer (ρ.detChar.comp (MonoidHom.ofInjective hι).symm.toMonoidHom) g :
          k) := by
  rw [← LinearMap.det_conj' _ (LinearEquiv.ofEq _ _ (coindV_range_subtype ι hι ρ)).symm,
    conj_coind_range_subtype, det_coind_apply, detChar_comp]

/-- *The determinant character of a representation induced along an injective homomorphism*,
$`\det(\operatorname{Ind}_{G'}^G \rho) = \operatorname{sgn}_{G/\iota G'}^r \cdot (\det\rho \circ \operatorname{Ver})`,
as characters {lean}`G →* kˣ`. -/
theorem detChar_coind_of_injective [Module.Free k V] [Module.Finite k V] :
    (coind ι ρ).detChar =
      (Units.map (Int.castRingHom k).toMonoidHom).comp ι.range.quotientSign ^ finrank k V *
        MonoidHom.transfer (ρ.detChar.comp (MonoidHom.ofInjective hι).symm.toMonoidHom) := by
  ext g
  rw [coe_detChar_apply, det_coind_apply_of_injective ι hι]
  simp

end Representation
