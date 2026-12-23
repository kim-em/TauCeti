/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Map
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Assoc
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition law for morphisms of covers on étale cohomology

Let $`h \gg p = p' \gg g` and $`h' \gg p' = p'' \gg g'` be commutative squares of schemes, with
$`p : Y \longrightarrow X`, $`p' : Y' \longrightarrow X'` and $`p'' : Y'' \longrightarrow X''`.
Pasting them gives the square $`(h' \gg h) \gg p = p'' \gg (g' \gg g)`, and the maps of covers
compose: $`(h \circ h')^\sharp = h'^\sharp \circ h^\sharp` on $`H^n(Y, p^{-1} F)`, up to the
identification $`g'^{-1} g^{-1} F \cong (g \circ g')^{-1} F` of
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackComp` on coefficients
({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_comp`).

This is the general {name}`CategoryTheory.Sheaf.H.coverMap_comp_apply`, transported along the
composition comparisons $`(h \circ h')^{-1} \cong h'^{-1} h^{-1}` on the top and
$`(g \circ g')^{-1} \cong g'^{-1} g^{-1}` on the bottom. Two inputs are needed. The coefficient
comparison of the pasted square is the pasting of the coefficient comparisons of the two squares
({name}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_hom_app_comp`); after writing every
comparison through the diagonals of the squares, this is three instances of the associativity of
inverse image
({name (full := AlgebraicGeometry.Scheme.Hom.sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app)}`sheafPullbackComp'_smallEtaleBaseChangeComp_assoc_app`).
The identifications of the constant sheaves compose
({name (full := AlgebraicGeometry.Scheme.Hom.smallEtalePullbackConstantSheafIso_comp)}`smallEtalePullbackConstantSheafIso_comp`).

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' X'' Y'' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (p'' : Y'' ⟶ X'')
  (g : X' ⟶ X) (h : Y' ⟶ Y) (w : h ≫ p = p' ≫ g)
  (g' : X'' ⟶ X') (h' : Y'' ⟶ Y') (w' : h' ≫ p' = p'' ≫ g')
  (w'' : (h' ≫ h) ≫ p = p'' ≫ (g' ≫ g))

noncomputable section

/-- *Composition law for morphisms of covers*: for squares $`h \gg p = p' \gg g` and
$`h' \gg p' = p'' \gg g'`, the map of the pasted square $`(h' \gg h) \gg p = p'' \gg (g' \gg g)` is
$`(h \circ h')^\sharp = h'^\sharp \circ h^\sharp`, followed by the identification
$`g'^{-1} g^{-1} F \cong (g \circ g')^{-1} F` of {name}`smallEtalePullbackComp` on coefficients (de
Jong–van der Put, §3.6). -/
theorem smallEtaleCoverMap_comp
    [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (smallEtaleTopology Y'') AddCommGrpCat.{u})]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p'' (g' ≫ g) (h' ≫ h) w'' F n x =
      Sheaf.H.map ((p''.smallEtalePullback AddCommGrpCat.{u}).map
          ((g'.smallEtalePullbackComp g AddCommGrpCat.{u}).inv.app F)) n
        (smallEtaleCoverMap p' p'' g' h' w' ((g.smallEtalePullback AddCommGrpCat.{u}).obj F) n
          (smallEtaleCoverMap p p' g h w F n x)) := by
  let M := AddCommGrpCat.of (ULift.{u} ℤ)
  let ψ := (g'.smallEtalePullbackComp g AddCommGrpCat.{u}).symm
  let e := g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w
  let e' := g'.smallEtalePullbackSquareIso p' h' p'' AddCommGrpCat.{u} w'
  let e₂ := (CatCommSq.vComp' ⟨e⟩ ⟨e'⟩).iso ≪≫
    Functor.isoWhiskerRight ψ (p''.smallEtalePullback AddCommGrpCat.{u})
  have he : (g' ≫ g).smallEtalePullbackSquareIso p (h' ≫ h) p'' AddCommGrpCat.{u} w'' =
      Functor.isoWhiskerLeft (p.smallEtalePullback AddCommGrpCat.{u})
        (h'.smallEtalePullbackComp h AddCommGrpCat.{u}) ≪≫ e₂ := by
    ext F
    simp [e₂, ψ, e, e',
      smallEtalePullbackSquareIso_hom_app_comp AddCommGrpCat.{u} p p' p'' g h w g' h' w' w'']
  have hεG : ((g' ≫ g).smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm =
      ((g'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm ≪≫
        (g'.smallEtalePullback AddCommGrpCat.{u}).mapIso
          (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm) ≪≫ ψ.app _ := by
    rw [smallEtalePullbackConstantSheafIso_comp]
    ext1
    simp [ψ]
  simp only [smallEtaleCoverMap_eq_coverMap]
  rw [hεG, he, Sheaf.H.coverMap_congr]
  refine (Sheaf.H.coverMap_congr_base _ _ _ _ _ _ _ (CatCommSq.vComp' ⟨e⟩ ⟨e'⟩).iso ψ F x).trans ?_
  rw [Sheaf.H.coverMap_comp_apply
    (ε' := (p'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm)]
  simp only [M, ψ, e, e', Iso.symm_hom]

end

end AlgebraicGeometry.Scheme.Hom
