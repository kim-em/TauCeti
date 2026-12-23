/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative Grassmannian of the sheaf of a module

Let $`R` be a commutative ring, $`M` an $`R`-module and $`k` a natural number. The relative
Grassmannian $`G(k, \widetilde{M})` of the quasi-coherent sheaf $`\widetilde{M}` on
$`\operatorname{Spec} R` is Tau Ceti's Grassmannian scheme $`G(k, M)` of the module, over
$`\operatorname{Spec} R` ({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso`).

Over the affine open $`\top` of $`\operatorname{Spec} R` the relative Grassmannian is
$`G(k, \Gamma(\widetilde{M}, \top))` over $`\operatorname{Spec} \Gamma(\operatorname{Spec} R, \top)`
({name}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`), and the inclusion of
this part is an isomorphism because $`\operatorname{Spec} R` is affine
({name}`AlgebraicGeometry.Scheme.Modules.isIso_grassmannianι_top`). The change of base ring along
$`R \cong \Gamma(\operatorname{Spec} R, \top)` is a base change of modules
({name}`AlgebraicGeometry.isBaseChange_tildeToTop`), so the base change morphism
{name}`IsBaseChange.grassmannianSchemeHom` gives $`G(k, \Gamma(\widetilde{M}, \top)) \cong G(k, M)`.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso`:
  $`G(k, \widetilde{M}) \cong G(k, M)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianι_grassmannianTildeIso_hom`: on the part
  over $`\top` it is the base change morphism.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso_hom_toSpec`,
  {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso_inv_toBase`: it lies over
  $`\operatorname{Spec} R`.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (k : ℕ)

/-- Changing the base ring along {lean}`R ≅ Γ(Spec R, ⊤)` is an isomorphism of Grassmannians. -/
instance isIso_grassmannianSchemeHom_tildeToTop :
    IsIso ((isBaseChange_tildeToTop M).grassmannianSchemeHom k) :=
  (isBaseChange_tildeToTop M).isIso_grassmannianSchemeHom k bijective_algebraMap_Spec_top

/-- *The relative Grassmannian of $`\widetilde{M}` is the Grassmannian of {lean}`M`.* For a module
{lean}`M` over a commutative ring {lean}`R`, the relative Grassmannian $`G(k, \widetilde{M})` of the
quasi-coherent sheaf $`\widetilde{M}` on {lean}`Spec R` is isomorphic to the Grassmannian scheme
$`G(k, M)`, over {lean}`Spec R`
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso_hom_toSpec`). -/
noncomputable def grassmannianTildeIso :
    grassmannian (tilde M) k ≅ Module.Grassmannian.scheme R M k :=
  (asIso (grassmannianι (tilde M) k ⟨⊤, isAffineOpen_top _⟩)).symm ≪≫
    asIso ((isBaseChange_tildeToTop M).grassmannianSchemeHom k)

/-- On the part over $`\top`, the isomorphism $`G(k, \widetilde{M}) \cong G(k, M)` is the base
change morphism along {lean}`R ≅ Γ(Spec R, ⊤)`. -/
@[reassoc (attr := simp)]
theorem grassmannianι_grassmannianTildeIso_hom :
    grassmannianι (tilde M) k ⟨⊤, isAffineOpen_top _⟩ ≫ (grassmannianTildeIso M k).hom =
      (isBaseChange_tildeToTop M).grassmannianSchemeHom k := by
  rw [grassmannianTildeIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    IsIso.hom_inv_id_assoc]

/-- The isomorphism $`G(k, \widetilde{M}) \cong G(k, M)` lies over {lean}`Spec R`. -/
@[reassoc (attr := simp)]
theorem grassmannianTildeIso_hom_toSpec :
    (grassmannianTildeIso M k).hom ≫ Module.Grassmannian.toSpec R M k =
      grassmannianToBase (tilde M) k := by
  rw [← cancel_epi (grassmannianι (tilde M) k ⟨⊤, isAffineOpen_top _⟩),
    grassmannianι_grassmannianTildeIso_hom_assoc, IsBaseChange.grassmannianSchemeHom_toSpec,
    grassmannianι_toBase, Spec_map_algebraMap_Spec_top]
  -- The two sides differ only in how the base and the open are written: the chart over
  -- `⟨⊤, _⟩ : (Spec R).affineOpens` uses its projections `.val` and `.property`, and
  -- `Module.Grassmannian.toSpec` lands in `Spec (CommRingCat.of R)`, which is `Spec R` by the
  -- structure eta of `CommRingCat`.
  rfl

/-- The inverse of $`G(k, \widetilde{M}) \cong G(k, M)` lies over {lean}`Spec R`. -/
@[reassoc (attr := simp)]
theorem grassmannianTildeIso_inv_toBase :
    (grassmannianTildeIso M k).inv ≫ grassmannianToBase (tilde M) k =
      Module.Grassmannian.toSpec R M k := by
  rw [Iso.inv_comp_eq, grassmannianTildeIso_hom_toSpec]

end AlgebraicGeometry.Scheme.Modules
