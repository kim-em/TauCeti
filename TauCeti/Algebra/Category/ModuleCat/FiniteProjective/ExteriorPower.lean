/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior powers of finite projective modules

The exterior powers $`\bigwedge^n M` of a finite projective module $`M` are finite projective, so
they are objects {forward_lean (ns := TauCeti)}`FiniteProjectiveModules.exteriorPower M n` of the
full subcategory of {name}`ModuleCat` over $`R` on finite projective modules, next to the duals
{name (scope := "TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal")}`TauCeti.FiniteProjectiveModules.dual`.

Over commutative rings, extension of scalars along a ring homomorphism $`f \colon R \to S` commutes
with exterior powers: {forward}`RingHom.balancedExtensionExteriorPowerEquiv` identifies
$`S \otimes_R \bigwedge^n P` with $`\bigwedge^n (S \otimes_R P)`, by Mathlib's
{name}`exteriorPower.baseChangeEquiv`.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteProjectiveModules

universe u

variable {R : Type u} [CommRing R]

/-- The {lean}`n`-th exterior power of a finite projective module, as a finite projective module. -/
@[expose]
def exteriorPower (M : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    (finiteProjectiveModules R).FullSubcategory :=
  ⟨M.obj.exteriorPower n, finiteProjectiveModules_iff.mpr
    ⟨inferInstanceAs (Module.Finite R (⋀[R]^n M.obj)),
      inferInstanceAs (Module.Projective R (⋀[R]^n M.obj))⟩⟩

/-- The underlying module of {lean}`FiniteProjectiveModules.exteriorPower M n` is $`\bigwedge^n M`.
-/
@[simp]
theorem exteriorPower_obj (M : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    (exteriorPower M n).obj = M.obj.exteriorPower n :=
  (rfl)

end TauCeti.FiniteProjectiveModules

namespace RingHom

open TauCeti FiniteProjectiveModules

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Extension of scalars along {lean}`f : R →+* S` commutes with exterior powers of finite
projective modules: $`S \otimes_R \bigwedge^n P \simeq \bigwedge^n (S \otimes_R P)`. -/
noncomputable def balancedExtensionExteriorPowerEquiv (f : R →+* S)
    (P : (finiteProjectiveModules R).FullSubcategory) (n : ℕ) :
    BalancedExtension f (exteriorPower P n).obj ≃ₗ[S]
      (exteriorPower (f.finiteProjectiveModulesExtendScalars.obj P) n).obj :=
  letI := f.toAlgebra
  (f.finiteProjectiveModulesExtendScalarsObjEquiv (exteriorPower P n)).symm.trans <|
    (_root_.exteriorPower.baseChangeEquiv R P.obj S n).trans
      ((f.finiteProjectiveModulesExtendScalarsObjEquiv P).exteriorPower n)

end RingHom
