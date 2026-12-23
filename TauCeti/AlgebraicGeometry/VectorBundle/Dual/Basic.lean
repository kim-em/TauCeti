/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Duals of finite locally free sheaves

A finite locally free sheaf $`E` on a scheme $`X` is dualizable, with left dual its internal Hom
$`\mathcal{H}om(E, \mathcal{O}_X)` into the structure sheaf. The evaluation
$`E \otimes \mathcal{H}om(E, \mathcal{O}_X) \to \mathcal{O}_X` is the evaluation of the internal
Hom, and the coevaluation is the preimage of the identity of $`E` under the dual-tensor comparison
$`\mathcal{H}om(E, \mathcal{O}_X) \otimes E \to \mathcal{H}om(E, E)`, which is invertible because
$`E` is finite locally free
({name}`AlgebraicGeometry.Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree`).

Consequently the symmetric monoidal category
{forward_lean (ns := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf)}`FiniteLocallyFreeSheaf X` is
rigid, and a quasicoherent sheaf whose underlying module is finite locally free has the left dual
$`\mathcal{H}om(E, \mathcal{O}_X)` in the symmetric monoidal category
{forward_lean (ns := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf)}`QuasicoherentSheaf X`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual`: the dual
  $`\mathcal{H}om(E, \mathcal{O}_X)` of a finite locally free sheaf;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingDual`: the exact pairing
  between $`E` and its dual;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingDualObj` and
  {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingObjDual`: the same pairing,
  and its swap, between the underlying sheaves of modules;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rigidCategory`: finite locally free
  sheaves form a rigid category;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeIsoDual`: the free sheaf on a
  finite type is isomorphic to its dual;
* {forward}`TauCeti.AlgebraicGeometry.QuasicoherentSheaf.nonempty_hasLeftDual_of_isFiniteLocallyFree`:
  a finite locally free quasicoherent sheaf is dualizable in
  {forward_lean (ns := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf)}`QuasicoherentSheaf X`;
* {forward}`AlgebraicGeometry.Scheme.Modules.shortExact_map_tensorLeft`: tensoring with a finite
  locally free sheaf preserves short exact sequences of sheaves of modules.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

namespace FiniteLocallyFreeSheaf

/-- The dual $`\mathcal{H}om(E, \mathcal{O}_X)` of a finite locally free sheaf {lean}`E`: the
internal Hom from {lean}`E` into the structure sheaf, which is again finite locally free.

This is an abbreviation so that instance search sees its underlying internal Hom, and hence the
exact pairing of that sheaf with {lean}`E`. -/
abbrev dual (E : FiniteLocallyFreeSheaf X) : FiniteLocallyFreeSheaf X :=
  ⟨(ihom E.obj).obj (𝟙_ X.Modules),
    _root_.SheafOfModules.isFiniteLocallyFree_ihom_unit (R := X.sheaf) E.obj⟩

/-- The underlying sheaf of the dual of {lean}`E` is the internal Hom from {lean}`E` into
$`\mathcal{O}_X`. -/
@[simp]
theorem dual_obj (E : FiniteLocallyFreeSheaf X) :
    (dual E).obj = (ihom E.obj).obj (𝟙_ X.Modules) :=
  (rfl)

/-! Instance search sees through the abbreviation {forward_lean}`dual E` to the internal Hom, so the
instances for the underlying sheaf of a finite locally free sheaf do not apply to
{forward_lean}`(dual E).obj`; they are restated for it here. -/

/-- The dual of a finite locally free sheaf is locally free. -/
instance (E : FiniteLocallyFreeSheaf X) : (dual E).obj.IsLocallyFree :=
  (dual E).property.1

/-- The dual of a finite locally free sheaf is of finite presentation. -/
instance (E : FiniteLocallyFreeSheaf X) : (dual E).obj.IsFinitePresentation :=
  (dual E).property.2

/-- The dual of a finite locally free sheaf is of finite type. -/
instance (E : FiniteLocallyFreeSheaf X) : (dual E).obj.IsFiniteType :=
  -- As for any finite locally free sheaf, the underlying object is rebound with the type of
  -- sheaves of modules so that finite type follows from finite presentation.
  let F : _root_.SheafOfModules X.ringCatSheaf := (dual E).obj
  inferInstanceAs F.IsFiniteType

/-- The dual of a finite locally free sheaf is quasi-coherent. -/
instance (E : FiniteLocallyFreeSheaf X) : (dual E).obj.IsQuasicoherent :=
  (dual E).obj.isQuasicoherent_of_isFiniteLocallyFree (dual E).property

/-- In the category of sheaves of modules, the underlying sheaf of a finite locally free sheaf
{lean}`E` has left dual $`\mathcal{H}om(E, \mathcal{O}_X)`. The evaluation is the evaluation of the
internal Hom, and the coevaluation is the preimage of the identity of {lean}`E` under the invertible
dual-tensor comparison. -/
abbrev exactPairingDualObj (E : FiniteLocallyFreeSheaf X) : ExactPairing (dual E).obj E.obj :=
  exactPairingOfIsIsoDualTensorIhom (Y := E.obj)

/-- In the category of sheaves of modules, the underlying sheaf of a finite locally free sheaf
{lean}`E` is left dual to $`\mathcal{H}om(E, \mathcal{O}_X)`, through the symmetry from
{name}`exactPairingDualObj`. Tensoring with $`\mathcal{H}om(E, \mathcal{O}_X)` is then left adjoint
to tensoring with {lean}`E`. -/
abbrev exactPairingObjDual (E : FiniteLocallyFreeSheaf X) : ExactPairing E.obj (dual E).obj :=
  letI := exactPairingDualObj E
  BraidedCategory.exactPairing_swap _ _

/-- A finite locally free sheaf {lean}`E` has left dual $`\mathcal{H}om(E, \mathcal{O}_X)`. The
evaluation is the evaluation of the internal Hom, and the coevaluation is the preimage of the
identity of {lean}`E` under the invertible dual-tensor comparison. -/
instance exactPairingDual (E : FiniteLocallyFreeSheaf X) : ExactPairing (dual E) E :=
  letI := exactPairingDualObj E
  ObjectProperty.exactPairingFullSubcategory _ _

/-- Finite locally free sheaves form a rigid category: the left and right duals of $`E` are both
$`\mathcal{H}om(E, \mathcal{O}_X)`, the right duality obtained from the left one through the
symmetry. -/
instance rigidCategory : RigidCategory (FiniteLocallyFreeSheaf X) :=
  letI : LeftRigidCategory (FiniteLocallyFreeSheaf X) := { leftDual E := ⟨dual E⟩ }
  BraidedCategory.rigidCategoryOfLeftRigidCategory

/-- The chosen left dual of a finite locally free sheaf is its dual
$`\mathcal{H}om(E, \mathcal{O}_X)`. -/
@[simp]
theorem leftDual_eq_dual (E : FiniteLocallyFreeSheaf X) : (ᘁE) = dual E :=
  (rfl)

/-- The chosen right dual of a finite locally free sheaf is its dual
$`\mathcal{H}om(E, \mathcal{O}_X)`. -/
@[simp]
theorem rightDual_eq_dual (E : FiniteLocallyFreeSheaf X) : (Eᘁ) = dual E :=
  (rfl)

/-- The evaluation $`E \otimes {}^{\vee}E \to \mathcal{O}_X` of the rigid structure is the
evaluation of the internal Hom $`\mathcal{H}om(E, \mathcal{O}_X)`. -/
theorem evaluation_leftDual_hom (E : FiniteLocallyFreeSheaf X) :
    (ε_ (ᘁE) E).hom = (ihom.ev E.obj).app (𝟙_ X.Modules) := by
  -- The chosen left dual is `dual E` by definition, but `ᘁE` cannot be rewritten under the
  -- dependent exact-pairing instance.
  change (ε_ (dual E) E).hom = _
  rw [ObjectProperty.exactPairingFullSubcategory_evaluation_hom]
  exact exactPairingOfIsIsoDualTensorIhom_evaluation

/-- The coevaluation $`\mathcal{O}_X \to {}^{\vee}E \otimes E` of the rigid structure is the
preimage of the identity of {lean}`E` under the dual-tensor comparison
$`\mathcal{H}om(E, \mathcal{O}_X) \otimes E \to \mathcal{H}om(E, E)`. -/
theorem coevaluation_leftDual_hom (E : FiniteLocallyFreeSheaf X) :
    (η_ (ᘁE) E).hom = MonoidalClosed.id E.obj ≫ inv ((dualTensorIhom E.obj).app E.obj) := by
  -- As for the evaluation, the chosen left dual is `dual E` by definition.
  change (η_ (dual E) E).hom = _
  rw [ObjectProperty.exactPairingFullSubcategory_coevaluation_hom]
  exact exactPairingOfIsIsoDualTensorIhom_coevaluation

variable (X) in
/-- The free sheaf $`\mathcal{O}_X^I` on a finite type is isomorphic to its dual
$`\mathcal{H}om(\mathcal{O}_X^I, \mathcal{O}_X)`: the inverse of
{name}`TauCeti.SheafOfModules.dualFreeIso`, which sends the basis sections of $`\mathcal{O}_X^I` to
the dual basis sections {name}`TauCeti.SheafOfModules.dualFreeι`. -/
def freeIsoDual (I : Type u) [Finite I] : free X I ≅ dual (free X I) :=
  ObjectProperty.isoMk _ (eqToIso (free_obj X I) ≪≫
    (SheafOfModules.dualFreeIso (R := X.sheaf) I).symm ≪≫ eqToIso (by rw [dual_obj, free_obj]; rfl))

/-- The underlying map of {lean}`freeIsoDual X I` is the inverse of
{name}`TauCeti.SheafOfModules.dualFreeIso`, up to the identification {name}`free_obj` of the
underlying sheaf of {lean}`free X I` with the free sheaf of modules. -/
theorem freeIsoDual_hom_hom (I : Type u) [Finite I] :
    (freeIsoDual X I).hom.hom =
      eqToHom (free_obj X I) ≫ (SheafOfModules.dualFreeIso (R := X.sheaf) I).inv ≫
        eqToHom (by rw [dual_obj, free_obj]; rfl) :=
  (rfl)

end FiniteLocallyFreeSheaf

namespace QuasicoherentSheaf

/-- A quasicoherent sheaf whose underlying module is finite locally free has a left dual in the
symmetric monoidal category {lean}`QuasicoherentSheaf X`, namely $`\mathcal{H}om(E, \mathcal{O}_X)`
with the exact pairing of {name}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingDual`.
-/
theorem nonempty_hasLeftDual_of_isFiniteLocallyFree (E : QuasicoherentSheaf X)
    (hE : Scheme.Modules.isFiniteLocallyFree X E.obj) : Nonempty (HasLeftDual E) :=
  let F : FiniteLocallyFreeSheaf X := ⟨E.obj, hE⟩
  -- `QuasicoherentSheaf X` is a full subcategory of `X.Modules`, so the pairing is restricted
  -- from the underlying pairing in `X.Modules` of the finite locally free sheaf `F`.
  letI : ExactPairing (FiniteLocallyFreeSheaf.dual F).obj F.obj :=
    exactPairingOfIsIsoDualTensorIhom (Y := F.obj)
  ⟨{ leftDual := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj (FiniteLocallyFreeSheaf.dual F)
     exact := @ObjectProperty.exactPairingFullSubcategory X.Modules _ _ _
      (Scheme.Modules.isMonoidal_isQuasicoherent X) _ E this }⟩

end QuasicoherentSheaf

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

/-- Tensoring with a finite locally free sheaf {lean}`E` preserves short exact sequences of sheaves
of modules: {lean}`E` is dualizable, so tensoring with it is right adjoint to tensoring with its
dual, as well as a left adjoint. -/
theorem shortExact_map_tensorLeft (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) : (S.map (tensorLeft E)).ShortExact := by
  let : ExactPairing ((ihom E).obj (𝟙_ X.Modules)) E :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := E)
  let : ExactPairing E ((ihom E).obj (𝟙_ X.Modules)) :=
    BraidedCategory.exactPairing_swap _ _
  have : Limits.PreservesLimits (tensorLeft E) :=
    (tensorLeftAdjunction E ((ihom E).obj (𝟙_ X.Modules))).rightAdjoint_preservesLimits
  exact hS.map_of_exact (tensorLeft E)

end AlgebraicGeometry.Scheme.Modules
