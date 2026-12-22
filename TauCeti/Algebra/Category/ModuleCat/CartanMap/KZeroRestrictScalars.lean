/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan map commutes with restriction of scalars

Let $`f` from $`R` to $`S` be a ring homomorphism making $`S` a finitely generated projective
$`R`-module. Restriction of scalars along $`f` then induces a homomorphism
{name}`RingHom.finiteProjectiveModulesK0Restrict` between the split Grothendieck groups of
finitely generated projective modules, and a homomorphism
{name}`RingHom.finiteModulesK0Restrict` between the exact Grothendieck groups of finitely
generated modules. The Cartan maps of $`R` and $`S` intertwine the two:

```
K₀(proj S) --restrict--> K₀(proj R)
    |                       |
 cartan                  cartan
    v                       v
G₀(mod S)  --restrict--> G₀(mod R)
```

This file is kept separate from
{module}`TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars` so that the transfer on
projective $`K_0` is not pulled into the import closure of every consumer of restriction of scalars
on $`G_0`.

## Main results

* {forward}`RingHom.cartanMap_comp_fromSplit_comp_finiteProjectiveModulesK0Restrict`: the
  commutation, as an equality of homomorphisms, with the projective $`K_0`-groups in their split
  description compared with the exact $`K_0`-groups through
  {name (full := TauCeti.ExactK0.fromSplit)}`ExactK0.fromSplit`.
* {forward}`RingHom.cartanMap_fromSplit_finiteProjectiveModulesK0Restrict`: the pointwise form.
-/

public section

open CategoryTheory CategoryTheory.ObjectProperty TauCeti

universe u

namespace RingHom

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
  (hfin : letI := f.toModule; Module.Finite R S)
  (hproj : letI := f.toModule; Module.Projective R S)

/-- *Restriction of scalars commutes with the Cartan map.* Let {lean}`f : R →+* S` be a ring
homomorphism making {lean}`S` a finitely generated projective {lean}`R`-module. Restricting a
finitely generated projective {lean}`S`-module along {lean}`f` and then applying the Cartan map of
{lean}`R` agrees with applying the Cartan map of {lean}`S` and then restricting the resulting
finitely generated module along {lean}`f`. The projective $`K_0`-groups are taken in their split
description, compared with the exact $`K_0`-groups through {name}`ExactK0.fromSplit`. -/
theorem cartanMap_comp_fromSplit_comp_finiteProjectiveModulesK0Restrict :
    (cartanMap R).comp
        ((ExactK0.fromSplit.{u} (finiteProjectiveModulesExactStructure R)).comp
          (f.finiteProjectiveModulesK0Restrict hfin hproj)) =
      (f.finiteModulesK0Restrict hfin).comp
        ((cartanMap S).comp (ExactK0.fromSplit.{u} (finiteProjectiveModulesExactStructure S))) := by
  apply SplitK0.hom_ext
  intro P
  simp only [AddMonoidHom.comp_apply, finiteProjectiveModulesK0Restrict_of,
    ExactK0.fromSplit_of, cartanMap_of, finiteModulesK0Restrict_of]
  refine ExactK0.of_congr (ObjectProperty.isoMk _ ?_)
  exact (f.finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).app P ≪≫
    ((f.finiteModulesRestrictScalarsCompιIso hfin).app
      ⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
        (finiteProjectiveModules_iff.mp P.property).1⟩).symm

/-- Pointwise form of
{name}`RingHom.cartanMap_comp_fromSplit_comp_finiteProjectiveModulesK0Restrict`: the Cartan map
commutes with restriction of scalars on the class of every finitely generated projective
{lean}`S`-module. -/
@[simp]
theorem cartanMap_fromSplit_finiteProjectiveModulesK0Restrict
    (x : SplitK0.{u} (finiteProjectiveModules S).FullSubcategory) :
    cartanMap R (ExactK0.fromSplit.{u} (finiteProjectiveModulesExactStructure R)
        (f.finiteProjectiveModulesK0Restrict hfin hproj x)) =
      f.finiteModulesK0Restrict hfin
        (cartanMap S (ExactK0.fromSplit.{u} (finiteProjectiveModulesExactStructure S) x)) :=
  DFunLike.congr_fun
    (f.cartanMap_comp_fromSplit_comp_finiteProjectiveModulesK0Restrict hfin hproj) x

end RingHom
