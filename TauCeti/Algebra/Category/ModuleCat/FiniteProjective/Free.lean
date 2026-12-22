/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import scripts.DocRoles

set_option doc.verso true

/-!
# Free right modules of columns

For a finite type $`\iota`, the columns $`\iota \to R` form a free right $`R`-module $`R^{\iota}`,
an object of the category {name}`TauCeti.FiniteProjectiveRight` R of finitely generated projective
right $`R`-modules. An invertible matrix $`u` over $`R` acts on it by $`v \mapsto u v`, which
commutes with right scalar multiplication, and every automorphism of $`R^{\iota}` is of this form
for a unique $`u`. A block diagonal matrix acts on
$`R^{\iota \oplus \kappa} \cong R^{\iota} \oplus R^{\kappa}` as the biproduct of its blocks, and
reindexing a matrix conjugates its action by the relabelling of coordinates. Every finitely
generated projective right module is a direct summand of some $`R^n`.

## Main definitions

* {forward}`TauCeti.FiniteProjectiveRight.free` R ι: the free right module $`R^{\iota}` of columns.
* {forward}`TauCeti.FiniteProjectiveRight.freeSumIso` R ι κ: the isomorphism
  $`R^{\iota} \oplus R^{\kappa} \cong R^{\iota \oplus \kappa}`.
* {forward}`TauCeti.FiniteProjectiveRight.freeCongr` R e: the isomorphism
  $`R^{\iota} \cong R^{\kappa}` relabelling the coordinates along $`e : \iota \simeq \kappa`.
* {forward}`TauCeti.FiniteProjectiveRight.autFreeEquiv` R ι: invertible matrices are the
  automorphisms of $`R^{\iota}`.

## Main results

* {forward}`TauCeti.FiniteProjectiveRight.exists_biprod_iso_free`: every finitely generated
  projective right module is a direct summand of some $`R^n`.
* {forward}`TauCeti.FiniteProjectiveRight.autFreeEquiv_fromBlocksGL`: a block diagonal matrix acts
  as the biproduct of its blocks.
* {forward}`TauCeti.FiniteProjectiveRight.autFreeEquiv_reindexGL`: reindexing a matrix conjugates
  its action by the relabelling of coordinates.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace TauCeti

universe u

variable {R : Type u} [Ring R]

namespace FiniteProjectiveRight

-- An abbreviation, so that the underlying module of `free R ι` is `ι → R` and its morphisms apply
-- to columns.
variable (R) in
/-- The free right {lean}`R`-module $`R^{\iota}` of columns, as a finitely generated projective
module. -/
abbrev free (ι : Type) [Finite ι] : FiniteProjectiveRight R :=
  ⟨ModuleCat.of Rᵐᵒᵖ (ι → R), by
    have : Module.Finite Rᵐᵒᵖ R := .equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
    have : Module.Free Rᵐᵒᵖ R := .of_equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
    exact finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩⟩

variable (R) in
/-- The free module on $`\iota \oplus \kappa` is the biproduct of the free modules on {lean}`ι` and
on {lean}`κ`. -/
def freeSumIso (ι κ : Type) [Finite ι] [Finite κ] : free R ι ⊞ free R κ ≅ free R (ι ⊕ κ) :=
  ObjectProperty.isoMk _ ((FiniteProjectiveModules.biprodLinearEquiv (free R ι) (free R κ)).trans
    (LinearEquiv.sumArrowLequivProdArrow ι κ Rᵐᵒᵖ R).symm).toModuleIso

-- The `biprodLinearEquiv` lemmas below are instantiated at `free R ι` and `free R κ`: `simp` reads
-- the carrier of `free R ι` as `ι → R`, which their general statements do not match.
@[reassoc (attr := simp)]
theorem inl_freeSumIso_hom (ι κ : Type) [Finite ι] [Finite κ] :
    biprod.inl ≫ (freeSumIso R ι κ).hom =
      ObjectProperty.homMk (ModuleCat.ofHom ((LinearEquiv.sumArrowLequivProdArrow ι κ Rᵐᵒᵖ R).symm
        ∘ₗ LinearMap.inl Rᵐᵒᵖ (ι → R) (κ → R))) := by
  ext v
  simp [freeSumIso,
    FiniteProjectiveModules.biprodLinearEquiv_apply_inl (X := free R ι) (Y := free R κ)]

@[reassoc (attr := simp)]
theorem inr_freeSumIso_hom (ι κ : Type) [Finite ι] [Finite κ] :
    biprod.inr ≫ (freeSumIso R ι κ).hom =
      ObjectProperty.homMk (ModuleCat.ofHom ((LinearEquiv.sumArrowLequivProdArrow ι κ Rᵐᵒᵖ R).symm
        ∘ₗ LinearMap.inr Rᵐᵒᵖ (ι → R) (κ → R))) := by
  ext v
  simp [freeSumIso,
    FiniteProjectiveModules.biprodLinearEquiv_apply_inr (X := free R ι) (Y := free R κ)]

@[reassoc (attr := simp)]
theorem freeSumIso_inv_fst (ι κ : Type) [Finite ι] [Finite κ] :
    (freeSumIso R ι κ).inv ≫ biprod.fst =
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.funLeft Rᵐᵒᵖ R Sum.inl)) := by
  ext v
  simp [freeSumIso,
    FiniteProjectiveModules.fst_biprodLinearEquiv_symm_apply (X := free R ι) (Y := free R κ)]

@[reassoc (attr := simp)]
theorem freeSumIso_inv_snd (ι κ : Type) [Finite ι] [Finite κ] :
    (freeSumIso R ι κ).inv ≫ biprod.snd =
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.funLeft Rᵐᵒᵖ R Sum.inr)) := by
  ext v
  simp [freeSumIso,
    FiniteProjectiveModules.snd_biprodLinearEquiv_symm_apply (X := free R ι) (Y := free R κ)]

variable (R) in
/-- Relabelling the coordinates along $`e : \iota \simeq \kappa` identifies the free modules
$`R^{\iota}` and $`R^{\kappa}`. -/
def freeCongr {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) : free R ι ≅ free R κ :=
  ObjectProperty.isoMk _ (LinearEquiv.funCongrLeft Rᵐᵒᵖ R e.symm).toModuleIso

@[simp]
theorem freeCongr_hom_hom_hom {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) :
    (freeCongr R e).hom.hom.hom = LinearMap.funLeft Rᵐᵒᵖ R e.symm :=
  (rfl)

@[simp]
theorem freeCongr_inv_hom_hom {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) :
    (freeCongr R e).inv.hom.hom = LinearMap.funLeft Rᵐᵒᵖ R e :=
  (rfl)

/-- Every finitely generated projective right module is a direct summand of some $`R^n`. -/
theorem exists_biprod_iso_free (X : FiniteProjectiveRight R) :
    ∃ (Y : FiniteProjectiveRight R) (n : ℕ), Nonempty (X ⊞ Y ≅ free R (Fin n)) := by
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.1 X.property
  obtain ⟨N, _, _, _, _, n, ⟨e⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin Rᵐᵒᵖ X.obj
  let Y : FiniteProjectiveRight R :=
    ⟨ModuleCat.of Rᵐᵒᵖ N, finiteProjectiveModules_iff.2 ⟨‹_›, ‹_›⟩⟩
  exact ⟨Y, n, ⟨ObjectProperty.isoMk _ ((FiniteProjectiveModules.biprodLinearEquiv X Y).trans
    (e.trans (.piCongrRight fun _ ↦ (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm))).toModuleIso⟩⟩

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (R ι) in
/-- Invertible matrices are the automorphisms of the free module $`R^{\iota}` of columns: $`u` acts
by $`v \mapsto u v`. -/
def autFreeEquiv : GL ι R ≃* Aut (free R ι) :=
  -- Invertible matrices are the right-linear automorphisms of `ι → R`, which are the units of the
  -- endomorphism ring of `R^ι` in `ModuleCat Rᵐᵒᵖ`, that is its automorphisms there, hence in the
  -- full subcategory `FiniteProjectiveRight R`.
  matrixLinearEquivOp.trans <|
    (LinearMap.GeneralLinearGroup.generalLinearEquiv Rᵐᵒᵖ (ι → R)).symm.trans <|
      (Units.mapEquiv (ModuleCat.endRingEquiv (free R ι).obj).symm.toMulEquiv).trans <|
        (Aut.unitsEndEquivAut (free R ι).obj).trans
          ((finiteProjectiveModules Rᵐᵒᵖ).fullyFaithfulι.autMulEquivOfFullyFaithful (free R ι)).symm

-- `simp` evaluates `autFreeEquiv` one equivalence at a time. It unfolds the Mathlib equivalences
-- whose `simp` lemmas do not apply here: `generalLinearEquiv` and `ModuleCat.endRingEquiv` have
-- none for their inverses, and the `simps` lemmas of `autMulEquivOfFullyFaithful` and `isoEquiv`,
-- stated for `F.obj X`, do not match the object `(free R ι).obj` of the composite.
@[simp]
theorem autFreeEquiv_asIso_hom_hom_hom (u : GL ι R) :
    (autFreeEquiv R ι u).asIso.hom.hom.hom = mulVecBilin R Rᵐᵒᵖ (u : Matrix ι ι R) := by
  refine LinearMap.ext fun v ↦ ?_
  simp [autFreeEquiv, LinearMap.GeneralLinearGroup.generalLinearEquiv, ModuleCat.endRingEquiv,
    Functor.FullyFaithful.autMulEquivOfFullyFaithful, Functor.FullyFaithful.isoEquiv]

@[simp]
theorem autFreeEquiv_asIso_inv_hom_hom (u : GL ι R) :
    (autFreeEquiv R ι u).asIso.inv.hom.hom =
      mulVecBilin R Rᵐᵒᵖ ((u⁻¹ : GL ι R) : Matrix ι ι R) := by
  rw [← autFreeEquiv_asIso_hom_hom_hom, map_inv, Aut.inv_asIso, Iso.symm_hom]

/-- The {lean}`j`-th column of the matrix of an automorphism {lean}`a` of $`R^{\iota}` is $`a e_j`.
-/
@[simp]
theorem coe_autFreeEquiv_symm_apply (a : Aut (free R ι)) (i j : ι) :
    ((autFreeEquiv R ι).symm a : Matrix ι ι R) i j = a.asIso.hom.hom.hom (Pi.single j 1) i := by
  simp [autFreeEquiv, LinearMap.GeneralLinearGroup.generalLinearEquiv, ModuleCat.endRingEquiv,
    Functor.FullyFaithful.autMulEquivOfFullyFaithful, Functor.FullyFaithful.isoEquiv]

/-- A block diagonal matrix acts on $`R^{\iota \oplus \kappa} \cong R^{\iota} \oplus R^{\kappa}` as
the biproduct of its blocks. -/
theorem autFreeEquiv_fromBlocksGL (u : GL ι R) (v : GL κ R) :
    (autFreeEquiv R (ι ⊕ κ) (fromBlocksGL (u, v))).asIso =
      (freeSumIso R ι κ).symm ≪≫ biprod.mapIso (autFreeEquiv R ι u).asIso
        (autFreeEquiv R κ v).asIso ≪≫ freeSumIso R ι κ := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom]
  rw [← Category.assoc, ← Iso.comp_inv_eq]
  apply biprod.hom_ext <;>
    simp only [Category.assoc, freeSumIso_inv_fst, freeSumIso_inv_snd, biprod.map_fst,
      biprod.map_snd, freeSumIso_inv_fst_assoc, freeSumIso_inv_snd_assoc] <;>
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext fun w ↦ funext fun i ↦ ?_)) <;>
    simp [fromBlocks_mulVec, mulVec, dotProduct]

/-- Reindexing an invertible matrix conjugates its action by the relabelling of coordinates. -/
theorem autFreeEquiv_reindexGL (e : ι ≃ κ) (u : GL ι R) :
    (autFreeEquiv R κ (e.reindexGL R u)).asIso =
      (freeCongr R e).symm ≪≫ (autFreeEquiv R ι u).asIso ≪≫ freeCongr R e := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp]
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun w ↦ funext fun k ↦ ?_))
  have hw : LinearMap.funLeft Rᵐᵒᵖ R e.symm w ∘ e = w := funext fun j ↦ by simp
  simp [submatrix_mulVec_equiv, hw]

end FiniteProjectiveRight

end TauCeti
