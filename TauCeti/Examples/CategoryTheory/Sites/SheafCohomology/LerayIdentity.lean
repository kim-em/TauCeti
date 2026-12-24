/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Degeneration
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.SpectralSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray spectral sequence of the identity

For the identity functor $`𝟭` of the category of abelian sheaves on a site, the Leray spectral
sequence $`E_2^{p,q} = H^p(R^q \mathbb{1} F) \Rightarrow H^n(F)` is concentrated on the row
$`q = 0`, so it degenerates at $`E_2`: its page-two terms vanish off that row
({forward}`TauCeti.LerayIdentityExample.isZero_secondPage_of_pos`), as the identity is exact and has
no positive right derived functors, and all its differentials vanish
({forward}`TauCeti.LerayIdentityExample.degeneratesAt_two`). The row $`q = 0` and the abutment in
degree $`n` are each identified with $`H^n(F)`
({forward}`TauCeti.LerayIdentityExample.secondPageXIso` and, through the identity adjunction,
{forward}`TauCeti.LerayIdentityExample.abutmentIso`).

The spectral sequence degenerates to the identity: through these identifications, the edge morphism
$`E_2^{n,0} \twoheadrightarrow E_{\infty}^{n,0} \hookrightarrow H^n(F)` from the bottom row to the
abutment is the identity of $`H^n(F)`
({forward}`TauCeti.LerayIdentityExample.secondPageXIso_inv_comp_edge_comp_abutmentIso_hom`). Its two
factors are isomorphisms by
{name}`CategoryTheory.Functor.isIso_leraySpectralObject_spectralSequencePageXToEInfty` and
{name}`CategoryTheory.Functor.isIso_leraySpectralObject_EInftyToAbutment`.
-/

public section

noncomputable section

open CategoryTheory Limits Functor

universe v w

namespace TauCeti.LerayIdentityExample

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
/-- *The Leray spectral sequence of the identity is concentrated on the row $`q = 0`.* For
$`q > 0` the page-two term $`H^p(R^q \mathbb{1} F)` vanishes. -/
theorem isZero_secondPage_of_pos (F : Sheaf J AddCommGrpCat.{v}) (p q : ℕ) (hq : 0 < q) :
    IsZero (((leraySpectralSequence (𝟭 (Sheaf J AddCommGrpCat.{v})) F).page 2).X (p, q)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hq
  exact (𝟭 _).isZero_rightDerivedSpectralSequence_page_two_X _ F p _
    (by rw [Int.toNat_natCast]; exact (𝟭 _).isZero_rightDerived_succ F (0 + q))

/-- *The row $`q = 0` of the Leray spectral sequence of the identity is the cohomology of
{lean}`F`.*
-/
def secondPageXIso (F : Sheaf J AddCommGrpCat.{v}) (p : ℕ) :
    ((leraySpectralSequence (𝟭 (Sheaf J AddCommGrpCat.{v})) F).page 2).X (p, 0) ≅
      (Sheaf.functorH J p).obj F :=
  leraySpectralSequenceSecondPageXIso _ F p 0 ≪≫
    (Sheaf.functorH J p).mapIso ((𝟭 _).rightDerivedZeroIsoSelf.app F)

/-- *The abutment of the Leray spectral sequence of the identity is the cohomology of {lean}`F`.* -/
def abutmentIso (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    (leraySpectralObject (𝟭 (Sheaf J AddCommGrpCat.{v})) F).abutment n ≅
      (Sheaf.functorH J n).obj F :=
  leraySpectralObjectCohomologyAbutmentIso (𝟭 _) Adjunction.id (Iso.refl _) F n

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{v})] in
/-- *The Leray spectral sequence of the identity degenerates at $`E_2`.* All its differentials
from the page $`2` on vanish. -/
theorem degeneratesAt_two (F : Sheaf J AddCommGrpCat.{v}) :
    (leraySpectralSequence (𝟭 (Sheaf J AddCommGrpCat.{v})) F).DegeneratesAt 2 :=
  leraySpectralSequence_degeneratesAt_two _ F fun _ hq ↦
    Nat.succ_pred_eq_of_pos hq ▸ (𝟭 _).isZero_rightDerived_succ F _

/-- *The Leray spectral sequence of the identity degenerates to the identity.* In total degree
{lean}`n`, the edge morphism $`E_2^{n,0} \twoheadrightarrow E_{\infty}^{n,0} \hookrightarrow H^n(F)`
from the bottom row to the abutment, read through the identifications {name}`secondPageXIso` of
$`E_2^{n,0}` and {name}`abutmentIso` of the abutment with $`H^n(F)`, is the identity of $`H^n(F)`.
-/
theorem secondPageXIso_inv_comp_edge_comp_abutmentIso_hom (F : Sheaf J AddCommGrpCat.{v})
    (n : ℕ) :
    (secondPageXIso J F n).inv ≫
        (leraySpectralObject (𝟭 _) F).spectralSequencePageXToEInfty 2 le_rfl ((n : ℤ), 0) n
          (add_zero _).symm
          ((leraySpectralObject (𝟭 _) F).isZero₁_of_isFirstQuadrant _ _ _ (by simp) _) ≫
        (leraySpectralObject (𝟭 _) F).EInftyToAbutment 0 n
          ((leraySpectralObject (𝟭 _) F).isZero_abutmentFiltration
            ((leraySpectralObject (𝟭 _) F).isZero₁_of_isFirstQuadrant _ _ _ le_rfl _)) ≫
        (abutmentIso J F n).hom =
      𝟙 _ := by
  -- the composite is the Leray edge map of the identity (`Sheaf.H.ofHom_lerayEdge`), which is the
  -- identity (`Sheaf.H.lerayEdge_id`)
  have h := Sheaf.H.ofHom_lerayEdge (pf := 𝟭 (Sheaf J AddCommGrpCat.{v})) Adjunction.id
    (Iso.refl _) F n
  rw [Iso.refl_hom, Sheaf.H.lerayEdge_id, AddCommGrpCat.ofHom_id] at h
  have h' : ((𝟭 (Sheaf J AddCommGrpCat.{v})).rightDerivedZeroIsoSelf.app F).inv =
      (𝟭 (Sheaf J AddCommGrpCat.{v})).toRightDerivedZero.app F :=
    Iso.inv_ext (rightDerivedZeroIsoSelf_hom_inv_id_app _ F)
  simp only [secondPageXIso, abutmentIso, Iso.trans_inv, Functor.mapIso_inv, h', Category.assoc]
  -- `h` writes the bottom row as `((0 : ℕ) : ℤ)`, which is `0` by `Nat.cast_zero`, definitionally
  exact h.symm

end TauCeti.LerayIdentityExample
