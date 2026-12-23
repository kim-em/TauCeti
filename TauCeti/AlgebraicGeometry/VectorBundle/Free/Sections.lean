/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of the pullback of a free sheaf

For a finite type $`I` and a scheme $`q : T \longrightarrow X` over $`X`, the global sections
$`\mathcal{O}_T \longrightarrow q^* \mathcal{O}_X^I` of the pullback of the free sheaf on $`I`
correspond to $`I`-indexed families of global functions on $`T`
({forward (full := TauCeti.AlgebraicGeometry.pullbackFreeSectionsEquiv)}`pullbackFreeSectionsEquiv`).
A section $`s` goes to the values on the basis sections of $`\mathcal{O}_X^I` of the transpose of
the linear functional
$`q^* \mathcal{O}_X^I \cong q^* \mathcal{H}om(\mathcal{O}_X^I, \mathcal{O}_X) \cong \mathcal{H}om(q^* \mathcal{O}_X^I, \mathcal{O}_T) \longrightarrow \mathcal{O}_T`
given by evaluation at $`s`
({forward (full := TauCeti.AlgebraicGeometry.pullbackFreeSectionsEquiv_apply)}`pullbackFreeSectionsEquiv_apply`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.pullbackFreeSectionsEquiv`: global sections of
  $`q^* \mathcal{O}_X^I` are $`I`-indexed families of global functions on $`T`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} (I : Type u) [Finite I]

/-- *Sections of the pullback of a free sheaf.* For a finite type {lean}`I` and a scheme
$`q : T \longrightarrow X` over {lean}`X`, global sections
$`\mathcal{O}_T \longrightarrow q^* \mathcal{O}_X^I` correspond to {lean}`I`-indexed families of
global functions on {lean}`T`. A section $`s` goes to the values on the basis sections of
$`\mathcal{O}_X^I` of the transpose $`\mathcal{O}_X^I \longrightarrow q_* \mathcal{O}_T` of the
linear functional on $`q^* \mathcal{O}_X^I` that pairs with $`s`: the pullback of the self-duality
$`\mathcal{O}_X^I \cong \mathcal{H}om(\mathcal{O}_X^I, \mathcal{O}_X)`, the base-change isomorphism
$`q^* \mathcal{H}om(\mathcal{O}_X^I, \mathcal{O}_X) \cong \mathcal{H}om(q^* \mathcal{O}_X^I, \mathcal{O}_T)`,
and evaluation at $`s` ({forward}`pullbackFreeSectionsEquiv_apply`). -/
def pullbackFreeSectionsEquiv (T : Over X) :
    (𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj (free X I).obj) ≃
      (I → Γ(T.left, ⊤)) :=
  (Scheme.Modules.dualHomUnitEquiv
      ((Scheme.Modules.pullback T.hom).obj (free X I).obj)).symm.trans <|
    (((Scheme.Modules.isFiniteLocallyFree X).ι ⋙ Scheme.Modules.pullback T.hom).mapIso
        (freeIsoDual X I) ≪≫
      asIso (((Scheme.Modules.pullback T.hom).ihomComparison (free X I).obj).app
          (𝟙_ X.Modules) ≫
        (ihom ((Scheme.Modules.pullback T.hom).obj (free X I).obj)).map
          (Scheme.Modules.pullbackObjUnitIso T.hom).hom)).symm.homFromEquiv.trans <|
    ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _).trans <|
    (eqToIso (free_obj X I)).homFromEquiv.trans (T.hom.freeHomPushforwardEquiv I)

/-- The coordinates of a section {lean}`s` of $`q^* \mathcal{O}_X^I` are the values on the basis
sections of the transpose of the functional
$`q^* \mathcal{O}_X^I \cong q^* \mathcal{H}om(\mathcal{O}_X^I, \mathcal{O}_X) \cong \mathcal{H}om(q^* \mathcal{O}_X^I, \mathcal{O}_T) \longrightarrow \mathcal{O}_T`
given by evaluation at {lean}`s`. -/
lemma pullbackFreeSectionsEquiv_apply (T : Over X)
    (s : 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj (free X I).obj) :
    pullbackFreeSectionsEquiv I T s = T.hom.freeHomPushforwardEquiv I
      (eqToHom (free_obj X I).symm ≫
        (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
          ((Scheme.Modules.pullback T.hom).map (freeIsoDual X I).hom.hom ≫
            (((Scheme.Modules.pullback T.hom).ihomComparison (free X I).obj).app
                (𝟙_ X.Modules) ≫
              (ihom ((Scheme.Modules.pullback T.hom).obj (free X I).obj)).map
                (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
            (Scheme.Modules.dualHomUnitEquiv _).symm s)) :=
  congrArg (fun φ ↦ T.hom.freeHomPushforwardEquiv I
    (eqToHom (free_obj X I).symm ≫ (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
      _ _ φ)) (Category.assoc ((Scheme.Modules.pullback T.hom).map (freeIsoDual X I).hom.hom)
        (((Scheme.Modules.pullback T.hom).ihomComparison (free X I).obj).app (𝟙_ X.Modules) ≫
          (ihom ((Scheme.Modules.pullback T.hom).obj (free X I).obj)).map
            (Scheme.Modules.pullbackObjUnitIso T.hom).hom)
        ((Scheme.Modules.dualHomUnitEquiv _).symm s))

end

end TauCeti.AlgebraicGeometry
