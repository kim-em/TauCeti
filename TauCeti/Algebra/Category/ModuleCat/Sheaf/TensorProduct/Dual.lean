/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite free sheaves of modules are self-dual

Let $`R` be a sheaf of commutative rings on a small site. In the symmetric monoidal category of
sheaves of $`R`-modules, the free sheaf $`\operatorname{free}(I)` on a finite type $`I` is
dualizable, with dual $`\operatorname{free}(I)` itself. Writing $`e_i` $`=`
{name}`SheafOfModules.ιFree` $`i` for the basis sections, the evaluation
$`\operatorname{free}(I) \otimes \operatorname{free}(I) \longrightarrow R` sends $`e_i \otimes e_j`
to $`\delta_{ij}`, and the coevaluation
$`R \longrightarrow \operatorname{free}(I) \otimes \operatorname{free}(I)` sends $`1` to
$`\sum_i e_i \otimes e_i`.

The pairing is obtained from {name}`TauCeti.ExactPairing.biproduct`: the basic free-sheaf API in
{module}`TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic` identifies $`\operatorname{free}(I)`
with the biproduct of $`I` copies of the unit $`R`
({name}`TauCeti.SheafOfModules.biproductIsoFree`), and the unit is canonically self-dual. Finite
free sheaves are the local models of finite locally free sheaves, so this is the local input for
showing that finite locally free sheaves are dualizable.

Combining the pairing with the closed structure of sheaves of modules identifies the internal Hom
out of $`\operatorname{free}(I)` with tensoring by $`\operatorname{free}(I)`, and in particular the
dual sheaf $`\mathcal{H}om(\operatorname{free}(I), \mathcal{O})` with $`\operatorname{free}(I)`
itself. Its basis sections are the dual basis: paired against the basis sections of
$`\operatorname{free}(I)` they give $`\delta_{ij}`.

## Main declarations

* {forward}`TauCeti.SheafOfModules.exactPairingFree`: the exact pairing between
  $`\operatorname{free}(I)` and itself;
* {forward}`TauCeti.SheafOfModules.ιFree_tensorHom_ιFree_evaluation`,
  {forward}`TauCeti.SheafOfModules.ιFree_tensorHom_ιFree_evaluation_of_ne` and
  {forward}`TauCeti.SheafOfModules.coevaluation_free`: its evaluation and coevaluation on basis
  sections;
* {forward}`TauCeti.SheafOfModules.ihomFreeIso` and {forward}`TauCeti.SheafOfModules.dualFreeIso`:
  the internal Hom out of $`\operatorname{free}(I)`, and the dual sheaf of
  $`\operatorname{free}(I)`;
* {forward}`TauCeti.SheafOfModules.dualFreeι`: the basis sections of the dual sheaf;
* {forward}`TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev` and
  {forward}`TauCeti.SheafOfModules.ιFree_tensorHom_dualFreeι_comp_ev_of_ne`: the dual basis;
* {forward}`SheafOfModules.isIso_evaluation_dual_of_iso_freePUnit`: evaluation against the dual is
  an isomorphism for a sheaf isomorphic to the standard free rank-one sheaf.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {R : Sheaf J CommRingCat.{u}}

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

section Pairing

variable (I : Type u) [Finite I]

/-- The free sheaf of modules on a finite type is self-dual: the evaluation pairs the basis sections
{name}`ιFree` $`i` and {name}`ιFree` $`j` to $`\delta_{ij}`, and the coevaluation is
$`\sum_i \iota\mathrm{Free}(i) \otimes \iota\mathrm{Free}(i)`. -/
instance exactPairingFree :
    ExactPairing (free (R := ringCatSheaf R) I) (free (R := ringCatSheaf R) I) :=
  have := Fintype.ofFinite I
  exactPairingCongr (biproductIsoFree I).symm (biproductIsoFree I).symm

variable {I}

/-- The evaluation of $`\operatorname{free}(I)` is the evaluation of the biproduct of copies of the
unit, transported along {name}`biproductIsoFree`. -/
private theorem evaluation_free_eq :
    ε_ (free (R := ringCatSheaf R) I) (free I) =
      ((biproductIsoFree I).inv ⊗ₘ (biproductIsoFree I).inv) ≫
        ε_ (⨁ fun _ : I ↦ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) (⨁ fun _ ↦ 𝟙_ _) := by
  rw [tensorHom_def', Category.assoc]
  exact exactPairingCongr_evaluation (biproductIsoFree I).symm (biproductIsoFree I).symm

/-- The coevaluation of $`\operatorname{free}(I)` is the coevaluation of the biproduct of copies of
the unit, transported along {name}`biproductIsoFree`. -/
private theorem coevaluation_free_eq :
    η_ (free (R := ringCatSheaf R) I) (free I) =
      η_ (⨁ fun _ : I ↦ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) (⨁ fun _ ↦ 𝟙_ _) ≫
        ((biproductIsoFree I).hom ⊗ₘ (biproductIsoFree I).hom) := by
  rw [tensorHom_def']
  exact exactPairingCongr_coevaluation (biproductIsoFree I).symm (biproductIsoFree I).symm

/-- The evaluation of the free sheaf on a finite type pairs each basis section with itself to
$`1`. -/
@[reassoc (attr := simp)]
theorem ιFree_tensorHom_ιFree_evaluation (i : I) :
    (ιFree i ⊗ₘ ιFree i) ≫ ε_ (free (R := ringCatSheaf R) I) (free I) =
      (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom := by
  rw [evaluation_free_eq, tensorHom_comp_tensorHom_assoc,
    ιFree_biproductIsoFree_inv (R := R) i,
    ExactPairing.biproduct_ι_tensorHom_biproduct_ι_evaluation, ExactPairing.unit_evaluation]

/-- The evaluation of the free sheaf on a finite type pairs distinct basis sections to $`0`. -/
@[reassoc (attr := simp)]
theorem ιFree_tensorHom_ιFree_evaluation_of_ne {i j : I} (h : i ≠ j) :
    (ιFree i ⊗ₘ ιFree j) ≫ ε_ (free (R := ringCatSheaf R) I) (free I) = 0 := by
  rw [evaluation_free_eq, tensorHom_comp_tensorHom_assoc,
    ιFree_biproductIsoFree_inv (R := R) i, ιFree_biproductIsoFree_inv (R := R) j,
    ExactPairing.biproduct_ι_tensorHom_biproduct_ι_evaluation_of_ne h]

end Pairing

/-- The coevaluation of the free sheaf on a finite type is the sum of the tensor squares of the
basis sections. -/
theorem coevaluation_free {I : Type u} [Fintype I] :
    η_ (free (R := ringCatSheaf R) I) (free I) =
      ∑ i, (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫ (ιFree i ⊗ₘ ιFree i) := by
  rw [coevaluation_free_eq, ExactPairing.biproduct_coevaluation, Preadditive.sum_comp]
  simp only [ExactPairing.unit_coevaluation, Category.assoc, tensorHom_comp_tensorHom]
  simp only [tensorUnit_eq, biproduct_ι_biproductIsoFree_hom (R := R)]

variable (I : Type u) [Finite I]

/-- The internal Hom out of a finite free sheaf of modules is tensoring with that sheaf, since
the free sheaf is its own dual. -/
def ihomFreeIso (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (ihom (free (R := ringCatSheaf R) I)).obj M ≅ free (R := ringCatSheaf R) I ⊗ M :=
  (ihomIsoTensorLeft (free I) (free I)).app M

/-- The dual of a finite free sheaf of modules, that is, the internal Hom into the structure
sheaf, is free on the same index type. It is {name}`TauCeti.SheafOfModules.ihomFreeIso` at the
structure sheaf, followed by the right unitor. -/
def dualFreeIso :
    (ihom (free (R := ringCatSheaf R) I)).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≅
      free (R := ringCatSheaf R) I :=
  ihomUnitIso (free I) (free I)

variable {I}

/-- The {lean}`i`-th basis section of the dual of $`\operatorname{free}(I)`, obtained by
transporting the corresponding basis section along {name}`TauCeti.SheafOfModules.dualFreeIso`. -/
def dualFreeι (i : I) :
    𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) ⟶
      (ihom (free (R := ringCatSheaf R) I)).obj
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) :=
  ιFree i ≫ (dualFreeIso (R := R) I).inv

/-- Transporting a dual basis section back along {name}`TauCeti.SheafOfModules.dualFreeIso` recovers
the corresponding basis section of the free sheaf. -/
@[reassoc (attr := simp)]
theorem dualFreeι_comp_dualFreeIso_hom (i : I) :
    dualFreeι (R := R) i ≫ (dualFreeIso (R := R) I).hom = ιFree i := by
  rw [dualFreeι, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The basis sections of the dual sheaf are the dual basis: the {lean}`i`-th one evaluates on the
{lean}`i`-th basis section of $`\operatorname{free}(I)` to $`1`. -/
@[reassoc, simp]
theorem ιFree_tensorHom_dualFreeι_comp_ev (i : I) :
    ((ιFree i ⊗ₘ dualFreeι (R := R) i) :
      unit (ringCatSheaf R) ⊗ unit (ringCatSheaf R) ⟶
        free (R := ringCatSheaf R) I ⊗
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
          ((ihom (free (R := ringCatSheaf R) I).val).obj (unit (ringCatSheaf R)).val)) ≫
      (ihom.ev (free (R := ringCatSheaf R) I)).app
        (unit (ringCatSheaf R)) =
      (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom := by
  simpa only [dualFreeι, dualFreeIso, tensorUnit_eq, SheafOfModules.ihom_obj] using
    (tensorHom_ihomUnitIso_inv_comp_ev (D := free I) (Y := free I) (ιFree i) (ιFree i)).trans
      (ιFree_tensorHom_ιFree_evaluation (R := R) i)

/-- The basis sections of the dual sheaf are the dual basis: the {lean}`j`-th one evaluates on the
{lean}`i`-th basis section of $`\operatorname{free}(I)` to $`0` when $`i \ne j`. -/
@[reassoc, simp]
theorem ιFree_tensorHom_dualFreeι_comp_ev_of_ne {i j : I} (h : i ≠ j) :
    ((ιFree i ⊗ₘ dualFreeι (R := R) j) :
      unit (ringCatSheaf R) ⊗ unit (ringCatSheaf R) ⟶
        free (R := ringCatSheaf R) I ⊗
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
          ((ihom (free (R := ringCatSheaf R) I).val).obj (unit (ringCatSheaf R)).val)) ≫
      (ihom.ev (free (R := ringCatSheaf R) I)).app
        (unit (ringCatSheaf R)) = 0 := by
  simpa only [dualFreeι, dualFreeIso, tensorUnit_eq, SheafOfModules.ihom_obj] using
    (tensorHom_ihomUnitIso_inv_comp_ev (D := free I) (Y := free I) (ιFree i) (ιFree j)).trans
      (ιFree_tensorHom_ιFree_evaluation_of_ne (R := R) h)

end TauCeti.SheafOfModules

namespace SheafOfModules

open TauCeti.SheafOfModules (ringCatSheaf dualFreeι dualFreeι_comp_dualFreeIso_hom
  ιFree_tensorHom_dualFreeι_comp_ev freePUnitIsoUnit_inv)

/-- Evaluation of the standard free rank-one sheaf against its dual is an isomorphism. -/
instance isIso_evaluation_dual_freePUnit :
    IsIso ((ihom.ev (free (R := ringCatSheaf R) PUnit)).app
      (unit (ringCatSheaf R))) := by
  let ι := ιFree (R := ringCatSheaf R) PUnit.unit
  have : IsIso ι := by
    dsimp only [ι]
    rw [← freePUnitIsoUnit_inv]
    infer_instance
  let ιdual := dualFreeι (R := R) PUnit.unit
  have : IsIso ιdual :=
    IsIso.of_isIso_fac_right (dualFreeι_comp_dualFreeIso_hom (R := R) PUnit.unit)
  have : IsIso (ι ⊗ₘ ιdual) := inferInstance
  have hevaluation := ιFree_tensorHom_dualFreeι_comp_ev (R := R) PUnit.unit
  have : IsIso ((ι ⊗ₘ ιdual) ≫
      (ihom.ev (free (R := ringCatSheaf R) PUnit)).app (unit (ringCatSheaf R))) :=
    hevaluation ▸ inferInstance
  exact IsIso.of_isIso_comp_left (ι ⊗ₘ ιdual)
    ((ihom.ev (free (R := ringCatSheaf R) PUnit)).app (unit (ringCatSheaf R)))

/-- Evaluation against the dual is an isomorphism for a sheaf isomorphic to the standard free
rank-one sheaf. -/
theorem isIso_evaluation_dual_of_iso_freePUnit
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (e : free (R := ringCatSheaf R) PUnit ≅ M) :
    IsIso ((ihom.ev M).app (unit (ringCatSheaf R))) := by
  have h := id_tensor_pre_app_comp_ev e.hom (unit (ringCatSheaf R))
  have : IsIso (free (R := ringCatSheaf R) PUnit ◁
      (pre e.hom).app (unit (ringCatSheaf R)) ≫
        (ihom.ev (free (R := ringCatSheaf R) PUnit)).app (unit (ringCatSheaf R))) :=
    inferInstance
  have : IsIso (e.hom ▷ M.dual ≫
      (ihom.ev M).app (unit (ringCatSheaf R))) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (e.hom ▷ M.dual)
    ((ihom.ev M).app (unit (ringCatSheaf R)))

end SheafOfModules

end
