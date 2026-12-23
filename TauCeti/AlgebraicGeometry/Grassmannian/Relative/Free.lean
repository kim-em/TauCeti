/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Grassmannians of finite free sheaves

For a finite type $`I` and a scheme $`X`, the sections of the free sheaf $`\mathcal{O}_X^I` over
every affine open are free
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_freeSections)}`FiniteLocallyFreeSheaf.free_freeSections`),
of rank $`\#I` at every prime
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rankAtStalk_freeSections)}`FiniteLocallyFreeSheaf.rankAtStalk_freeSections`).
So the extreme ranks of the relative Grassmannian give the computations

* $`G(\#I, \mathcal{O}_X^I) = X`: its structure morphism is an isomorphism
  ({forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isIso_grassmannianToBase_free)}`FiniteLocallyFreeSheaf.isIso_grassmannianToBase_free`);
* $`G(k, \mathcal{O}_X^I) = \emptyset` for $`k > \#I`
  ({forward (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isEmpty_grassmannian_free_of_lt)}`FiniteLocallyFreeSheaf.isEmpty_grassmannian_free_of_lt`).

Together with $`G(0, E) = X` for every quasi-coherent $`E`
({name}`AlgebraicGeometry.Scheme.Modules.isIso_grassmannianToBase_zero`) these compute the
Grassmannian of the trivial bundle $`\mathcal{O}_X^n` in the extreme ranks:
$`\operatorname{Grass}_n(\mathcal{O}_X^n) = X` and
$`\operatorname{Grass}_N(\mathcal{O}_X^n) = \emptyset` for $`N > n`.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}} (I : Type u) [Finite I]

/-- *$`G(\#I, \mathcal{O}_X^I) = X`.* The relative Grassmannian of rank-$`\#I` quotients of the free
sheaf $`\mathcal{O}_X^I` is the base. -/
instance isIso_grassmannianToBase_free : IsIso (grassmannianToBase (free X I).obj (Nat.card I)) :=
  isIso_grassmannianToBase_of_rankAtStalk_eq (fun _ ↦ inferInstance)
    fun U p ↦ rankAtStalk_freeSections I U.val p

/-- *$`G(k, \mathcal{O}_X^I) = \emptyset` for $`k > \#I`.* The free sheaf $`\mathcal{O}_X^I` has no
locally free quotients of rank larger than $`\#I`. -/
theorem isEmpty_grassmannian_free_of_lt {k : ℕ} (hk : Nat.card I < k) :
    IsEmpty (grassmannian (free X I).obj k) :=
  isEmpty_grassmannian_of_rankAtStalk_lt (fun _ ↦ inferInstance)
    fun U p ↦ (rankAtStalk_freeSections I U.val p).trans_lt hk

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
