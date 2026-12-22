/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of a universal derivation of presheaves

Mathlib's {name}`PresheafOfModulesOfCommRing.Derivation.Universal` records that a derivation
$`d : \operatorname{Derivation}(M, \varphi)`, relative to a morphism of presheaves of commutative
rings $`\varphi : S \longrightarrow F^{\mathrm{op}} \ggg R`, is universal: every derivation $`d'`
into a presheaf of $`R`-modules $`N` factors as $`\operatorname{postcomp}(d, f)` for a unique
morphism $`f : M \longrightarrow N`. This file packages that universal property as a bijection
$`(M \longrightarrow N) \simeq \operatorname{Derivation}(N, \varphi)`, natural in $`N`, which is the
form in which it is transported along adjunctions, for instance to sheaves of modules through
sheafification.

## Main declarations

* {forward}`PresheafOfModulesOfCommRing.Derivation.postcomp_comp`: postcomposing a derivation is
  functorial;
* {forward}`PresheafOfModulesOfCommRing.Derivation.Universal.homEquiv`: for a universal derivation
  $`d : \operatorname{Derivation}(M, \varphi)`, the bijection
  $`(M \longrightarrow N) \simeq \operatorname{Derivation}(N, \varphi)` sending $`f` to
  $`\operatorname{postcomp}(d, f)`.
-/

public section

open CategoryTheory

namespace PresheafOfModulesOfCommRing.Derivation

universe v u v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {S : Cᵒᵖ ⥤ CommRingCat.{u}} {F : C ⥤ D} {R : Dᵒᵖ ⥤ CommRingCat.{u}}
  {φ : S ⟶ F.op ⋙ R} {M N P : PresheafOfModulesOfCommRing.{v} R}

/-- Postcomposing a derivation with a composite of morphisms of presheaves of modules is
postcomposing with each in turn. -/
@[simp]
lemma postcomp_comp (d : M.Derivation φ)
    (f : M ⟶ N) (g : N ⟶ P) :
    d.postcomp (f ≫ g) = (d.postcomp f).postcomp g :=
  (rfl)

/-- The universal property of a universal derivation {lean}`d : M.Derivation φ`: morphisms
$`M \longrightarrow N` of presheaves of modules correspond to derivations into {lean}`N`, by
postcomposition with {name}`d`. -/
noncomputable def Universal.homEquiv
    {d : M.Derivation φ} (hd : d.Universal) (N : PresheafOfModulesOfCommRing.{v} R) :
    (M ⟶ N) ≃ N.Derivation φ where
  toFun f := d.postcomp f
  invFun d' := hd.desc d'
  left_inv _ := hd.postcomp_injective _ _ (hd.fac _)
  right_inv d' := hd.fac d'

/-- The bijection of a universal derivation {name}`d` sends a morphism {lean}`f` to
{lean}`d.postcomp f`. -/
@[simp]
lemma Universal.homEquiv_apply
    {d : M.Derivation φ} (hd : d.Universal) (f : M ⟶ N) :
    hd.homEquiv N f = d.postcomp f :=
  (rfl)

/-- The inverse bijection of a universal derivation is its descent map. -/
@[simp]
lemma Universal.homEquiv_symm_apply
    {d : M.Derivation φ} (hd : d.Universal) (d' : N.Derivation φ) :
    (hd.homEquiv N).symm d' = hd.desc d' :=
  (rfl)

end PresheafOfModulesOfCommRing.Derivation
