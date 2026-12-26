/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Homotopy.Basic
import TauCeti.Topology.Category.TopCat.Limits.Basic
import TauCeti.Topology.Homotopy.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopies out of colimits in {name}`TopCat`

Let $`X : J \to \mathsf{TopCat}` be a diagram of spaces with a colimit cocone $`cX`, and let $`f`
and $`g` from the cocone point of $`cX` to $`W` be continuous maps. Homotopies $`H(j)` between the
restrictions of $`f` and $`g` to the spaces $`X(j)` which are compatible with the maps of the
diagram glue to a homotopy from $`f` to $`g`
({forward}`CategoryTheory.Limits.IsColimit.homotopyDesc`). Read as maps into the path space
$`C(I, W)`, compatible homotopies form a cocone, and since $`I` is locally compact the induced map
out of the colimit uncurries to a continuous homotopy.

For natural transformations $`\varphi \psi : X \longrightarrow Z`, homotopies from the component
{name}`CategoryTheory.NatTrans.app` of $`\varphi` at $`j` to the component
{name}`CategoryTheory.NatTrans.app` of $`\psi` at $`j` compatible with the maps of the diagrams give
a homotopy between the induced maps of colimits
({forward}`CategoryTheory.Limits.IsColimit.homotopic_map`). In particular, compatible homotopies
$`\psi \circ \varphi \simeq id` make the map of colimits induced by $`\psi` a left homotopy inverse
of the one induced by $`\varphi`
({forward}`CategoryTheory.Limits.IsColimit.map_comp_map_homotopic_id`).

The pushout case, with homotopies given on the two legs of a pushout square, is
{name (scope := "TauCeti.Topology.Category.TopCat.Pushout")}`CategoryTheory.IsPushout.homotopyDesc`.

For a coproduct $`\coprod X` in {name}`TopCat`, two maps $`\coprod X \longrightarrow Y` are
homotopic as soon as their composites with every coprojection are
({forward}`TauCeti.TopCat.homotopic_of_homotopic_ι_comp`).
-/

public section

open CategoryTheory Limits ContinuousMap unitInterval

universe w v u

namespace CategoryTheory.Limits.IsColimit

variable {J : Type w} [Category.{v} J] {X Z : J ⥤ TopCat.{u}}

section homotopyDesc

variable {cX : Cocone X} (hcX : IsColimit cX) {W : Type u} [TopologicalSpace W]
  {f g : C(cX.pt, W)} (H : ∀ j, (f.comp (cX.ι.app j).hom).Homotopy (g.comp (cX.ι.app j).hom))
  (hH : ∀ ⦃i j : J⦄ (u : i ⟶ j) (t : I) (x : X.obj i), H j (t, X.map u x) = H i (t, x))

/-- The map {lean}`cX.pt → C(I, W)` glued from the curried homotopies $`H(j)`. -/
private noncomputable def homotopyCurry : cX.pt ⟶ TopCat.of C(I, W) :=
  hcX.desc
    { pt := TopCat.of C(I, W)
      ι :=
        { app := fun j => TopCat.ofHom ((H j).toContinuousMap.comp prodSwap).curry
          naturality := fun i j u => by
            ext x
            refine ContinuousMap.ext fun t => ?_
            exact hH u t x } }

private theorem homotopyCurry_ι (j : J) (x : X.obj j) (t : I) :
    hcX.homotopyCurry H hH (cX.ι.app j x) t = H j (t, x) := by
  rw [homotopyCurry, ← ConcreteCategory.comp_apply, hcX.fac]
  rfl

/-- *Gluing homotopies on a colimit.* Let {lean}`cX` be a colimit cocone of a diagram {lean}`X` of
spaces, and let $`f` and $`g` from the cocone point of $`cX` to $`W` be continuous maps. Homotopies
$`H(j)` between the restrictions of {lean}`f` and {lean}`g` to the spaces $`X(j)` which are
compatible with the maps of the diagram glue to a homotopy from {lean}`f` to {lean}`g`. -/
noncomputable def homotopyDesc : f.Homotopy g where
  toContinuousMap := (hcX.homotopyCurry H hH).hom.uncurry.comp prodSwap
  map_zero_left x := by
    obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep X hcX x
    exact (hcX.homotopyCurry_ι H hH j y 0).trans ((H j).apply_zero y)
  map_one_left x := by
    obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep X hcX x
    exact (hcX.homotopyCurry_ι H hH j y 1).trans ((H j).apply_one y)

/-- On $`X(j)`, the glued homotopy {name}`CategoryTheory.Limits.IsColimit.homotopyDesc` is
{lean}`H j`. -/
@[simp]
theorem homotopyDesc_apply_ι (j : J) (t : I) (x : X.obj j) :
    hcX.homotopyDesc H hH (t, dsimp% cX.ι.app j x) = H j (t, x) :=
  hcX.homotopyCurry_ι H hH j x t

end homotopyDesc

/-- *Gluing homotopies of maps of diagrams on a colimit.* Let $`\varphi \psi : X \longrightarrow Z`
be maps of diagrams of spaces, and let $`H(j)` be homotopies from the component
{name}`CategoryTheory.NatTrans.app` of $`\varphi` at $`j` to the component
{name}`CategoryTheory.NatTrans.app` of $`\psi` at $`j` which are compatible with the maps of the
diagrams. Then for a colimit cocone {lean}`cX` of {lean}`X` and any cocone {lean}`cZ` of {lean}`Z`,
the induced maps {lean}`cX.pt → cZ.pt` are homotopic. -/
theorem homotopic_map {cX : Cocone X} (hcX : IsColimit cX) (cZ : Cocone Z) {φ ψ : X ⟶ Z}
    (H : ∀ j, (φ.app j).hom.Homotopy (ψ.app j).hom)
    (hH : ∀ ⦃i j : J⦄ (u : i ⟶ j) (t : I) (x : X.obj i),
      H j (t, X.map u x) = Z.map u (H i (t, x))) :
    (hcX.map cZ φ).hom.Homotopic (hcX.map cZ ψ).hom := by
  have hmap (α : X ⟶ Z) (j : J) :
      (hcX.map cZ α).hom.comp (cX.ι.app j).hom = (cZ.ι.app j).hom.comp (α.app j).hom := by
    rw [← TopCat.hom_comp, hcX.ι_map, TopCat.hom_comp]
  refine ⟨hcX.homotopyDesc
    (fun j => ((Homotopy.refl (cZ.ι.app j).hom).comp (H j)).cast (hmap φ j).symm (hmap ψ j).symm)
    fun i j u t x => ?_⟩
  simp only [Homotopy.cast_apply, Homotopy.comp_apply, Homotopy.refl_apply, hH]
  exact ConcreteCategory.congr_hom (cZ.w u) (H i (t, x))

/-- *Left homotopy inverses on a colimit.* Let $`\varphi : X \longrightarrow Z` and
$`\psi : Z \longrightarrow X` be maps of diagrams of spaces, and let
$`H(j) : \psi_j \circ \varphi_j \simeq \operatorname{id}` be homotopies which are compatible with
the maps of {lean}`X`. Then for colimit cocones {lean}`cX` of {lean}`X` and {lean}`cZ` of {lean}`Z`,
the map induced by {lean}`ψ` is a left homotopy inverse of the map induced by {lean}`φ`. -/
theorem map_comp_map_homotopic_id {cX : Cocone X} (hcX : IsColimit cX) {cZ : Cocone Z}
    (hcZ : IsColimit cZ) {φ : X ⟶ Z} {ψ : Z ⟶ X}
    (H : ∀ j, ((ψ.app j).hom.comp (φ.app j).hom).Homotopy (ContinuousMap.id (X.obj j)))
    (hH : ∀ ⦃i j : J⦄ (u : i ⟶ j) (t : I) (x : X.obj i),
      H j (t, X.map u x) = X.map u (H i (t, x))) :
    ((hcZ.map cX ψ).hom.comp (hcX.map cZ φ).hom).Homotopic (ContinuousMap.id cX.pt) := by
  -- The components of `φ ≫ ψ` and `𝟙 X` are by definition the composites and identities that
  -- the homotopies `H j` connect.
  have h := hcX.homotopic_map cX (φ := φ ≫ ψ) (ψ := 𝟙 X) H hH
  rwa [show hcX.map cX (φ ≫ ψ) = hcX.map cZ φ ≫ hcZ.map cX ψ from hcX.hom_ext fun j => by simp,
    show hcX.map cX (𝟙 X) = 𝟙 cX.pt from hcX.hom_ext fun j => by simp] at h

end CategoryTheory.Limits.IsColimit

namespace TauCeti.TopCat

/-- *Maps out of a coproduct in {name}`TopCat` are homotopic if their restrictions to the summands
are.* If the composite of the coprojection {lean}`Sigma.ι X` at $`i` with {lean}`φ` and the
composite of the coprojection {lean}`Sigma.ι X` at $`i` with {lean}`ψ` are homotopic for every $`i`,
then so are {lean}`φ` and {lean}`ψ` from {lean}`∐ X` to {lean}`Y`. -/
theorem homotopic_of_homotopic_ι_comp {ι : Type u} {X : ι → TopCat.{u}} {Y : TopCat.{u}}
    {φ ψ : ∐ X ⟶ Y}
    (h : ∀ i, (Sigma.ι X i ≫ φ).hom.Homotopic (Sigma.ι X i ≫ ψ).hom) :
    φ.hom.Homotopic ψ.hom := by
  rw [hom_eq_sigma_comp_sigmaIsoSigma_hom φ, hom_eq_sigma_comp_sigmaIsoSigma_hom ψ]
  exact (ContinuousMap.Homotopic.sigma h).comp (ContinuousMap.Homotopic.refl _)

end TauCeti.TopCat
