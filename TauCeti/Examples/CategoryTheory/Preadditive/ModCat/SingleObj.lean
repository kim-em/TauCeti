/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

set_option doc.verso true

/-!
# Modules over the one-object category of $`k[X]`

Let $`k` be a ring and $`F` a module over $`\operatorname{SingleObj}(k[X]^{\mathrm{mop}})`. The
action of $`X` on $`F(*)` commutes with the action of every polynomial, in particular with the
actions of the constants $`c \in k`; the first two examples check this. Through
{name}`TauCeti.moduleCatEquivModCat`, $`F(*)` is a $`k[X]`-module, so for commutative $`k` it is a
$`k`-module on which $`X` acts as a $`k`-linear endomorphism.

Conversely, for a commutative ring $`k`, a $`k`-module $`V` with an endomorphism $`\varphi` gives
the $`k[X]`-module {name}`Module.AEval'` applied to φ, and its image under
{name}`TauCeti.moduleCatEquivModCat` is a module over
$`\operatorname{SingleObj}(k[X]^{\mathrm{mop}})` on which $`X` acts as $`\varphi` and each constant
$`c` as $`c \cdot -`; the two examples at the end of this file check these action formulas.

On {forward_lean}`CategoryTheory.SingleObj A` itself, contravariant functors follow the right-module
multiplication convention $`F(a b) = F(b) \circ F(a)`; this is checked by the example stating that
$`F(\operatorname{op}(a \cdot b)) = F(\operatorname{op}(a)) \gg F(\operatorname{op}(b))`, in
{module}`TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj`.
-/

public section

open CategoryTheory Opposite Polynomial

universe u v

namespace TauCeti

/-- On a module over `SingleObj k[X]ᵐᵒᵖ`, the action of `X` commutes with the action of every
polynomial `p`. -/
example {k : Type u} [Ring k] (F : ModCat.{v} (SingleObj k[X]ᵐᵒᵖ)) (p : k[X]) :
    F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op p)) ≫
      F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op X)) =
    F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op X)) ≫
      F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op p)) := by
  simp only [← F.obj.map_comp, ← op_comp, SingleObj.comp_as_mul]
  congr 2
  exact (commute_X p).op.symm.eq

/-- The actions of a constant `c ∈ k` and of `X` commute. -/
example {k : Type u} [Ring k] (F : ModCat.{v} (SingleObj k[X]ᵐᵒᵖ)) (c : k) :
    F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op (C c))) ≫
      F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op X)) =
    F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op X)) ≫
      F.obj.map (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op (C c))) := by
  simp only [← F.obj.map_comp, ← op_comp, SingleObj.comp_as_mul]
  congr 2
  exact (commute_X (C c)).op.symm.eq

/-- On the module of a `k`-module `V` with an endomorphism `φ`, the variable `X` acts as `φ`. -/
example {k : Type u} [CommRing k] {V : Type v} [AddCommGroup V] [Module k V]
    (φ : Module.End k V) (x : V) :
    (((moduleCatEquivModCat k[X]).functor.obj (ModuleCat.of k[X] (Module.AEval' φ))).obj.map
      (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op X))).hom (Module.AEval'.of φ x) =
      Module.AEval'.of φ (φ x) := by
  rw [moduleCatEquivModCat_functor_obj_obj_map]
  -- The action of `op X` is `X • -` on the carrier `Module.AEval' φ` of `ModuleCat.of`.
  exact Module.AEval'.X_smul_of φ x

/-- On the module of a `k`-module `V` with an endomorphism `φ`, a constant `c` acts as `c • -`. -/
example {k : Type u} [CommRing k] {V : Type v} [AddCommGroup V] [Module k V]
    (φ : Module.End k V) (c : k) (x : V) :
    (((moduleCatEquivModCat k[X]).functor.obj (ModuleCat.of k[X] (Module.AEval' φ))).obj.map
      (Quiver.Hom.op (X := SingleObj.star k[X]ᵐᵒᵖ) (Y := SingleObj.star k[X]ᵐᵒᵖ)
        (MulOpposite.op (C c)))).hom (Module.AEval'.of φ x) =
      Module.AEval'.of φ (c • x) := by
  rw [moduleCatEquivModCat_functor_obj_obj_map, map_smul]
  -- The action of `op (C c)` is `C c • -` on the carrier `Module.AEval' φ` of `ModuleCat.of`.
  exact Module.AEval.C_smul φ c (Module.AEval'.of φ x)

end TauCeti
