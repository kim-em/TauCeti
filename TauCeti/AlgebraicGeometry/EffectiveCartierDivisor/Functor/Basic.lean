/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor
public import Mathlib.CategoryTheory.Subfunctor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The functor of relative effective Cartier divisors

Let $`f : X \longrightarrow S` be a morphism of schemes. For a scheme $`T` over $`S`, write
$`X_T = T \times_S X` for the base change of $`X`, viewed over $`T` through the first projection. A
morphism $`T' \longrightarrow T` over $`S` induces $`X_{T'} \longrightarrow X_T`, and pulling back
ideal sheaves along it makes $`T \mapsto \{\text{ideal sheaves on } X_T\}` a functor
$`(\operatorname{Over} S)^{\mathrm{op}} \longrightarrow \mathrm{Type}`. The relative effective
Cartier divisors on $`X_T` over $`T` form a subfunctor: since the square formed by
$`X_{T'} \longrightarrow X_T` and the two projections is a pullback square, pullback along
$`X_{T'} \longrightarrow X_T` preserves relative effective Cartier divisors
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeEffectiveCartier.comap_of_isPullback)}`Scheme.IdealSheafData.IsRelativeEffectiveCartier.comap_of_isPullback`),
with no flatness assumption on $`T' \longrightarrow T` or on $`f`.

This is the functor $`\operatorname{Div}_{X/S}` of relative effective Cartier divisors. For a smooth
proper curve over a field, its subfunctor of divisors of degree $`d` is the functor represented by
the symmetric power $`\operatorname{Sym}^d X`, and $`D \mapsto \mathcal{O}(D)` defines the Abel maps
from it to the Picard functor; neither the degree, the representability nor the Abel maps are
treated here. The empty divisor is a relative effective Cartier divisor on every base change, so the
functor has a distinguished point.

The base change $`X_T = T \times_S X` and the induced morphisms the left components of the maps on
$`\varphi` of {name (full := CategoryTheory.Over.pullback)}`Over.pullback` applied to $`f` are those
used by
{name (scope := "TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Basic")}`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.relativeEffectiveCartierSubfunctor`: the subfunctor of
  relative effective Cartier divisors on $`X_T` over $`T` of the functor
  {name}`TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor` of ideal sheaves on base changes
  (from {module}`TauCeti.AlgebraicGeometry.IdealSheaf.Functor`), whose
  {name (full := CategoryTheory.Subfunctor.toFunctor)}`Subfunctor.toFunctor` is
  $`\operatorname{Div}_{X/S}`;
* {forward}`TauCeti.AlgebraicGeometry.top_mem_relativeEffectiveCartierSubfunctor_obj`: the empty
  divisor.
* {forward}`TauCeti.AlgebraicGeometry.relativeEffectiveCartierFieldEquiv`: field-valued points are
  effective Cartier divisors on the base change.

## References

* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.3.
* The Stacks Project, _Divisors_, section _Relative effective Cartier divisors_, and *Picard
  Schemes of Curves*, section _Moduli of divisors on smooth curves_.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- *The functor of relative effective Cartier divisors* of $`f : X \longrightarrow S`, as a
subfunctor of {lean}`baseChangeIdealSheafFunctor f`: at a scheme $`T` over {lean}`S` it consists of
the relative effective Cartier divisors on $`X_T = T \times_S X` over $`T`. -/
def relativeEffectiveCartierSubfunctor : Subfunctor (baseChangeIdealSheafFunctor f) where
  obj T := {I | I.IsRelativeEffectiveCartier (pullback.fst T.unop.hom f)}
  map φ _ hI := hI.comap_of_isPullback (Over.isPullback_pullback_map_left f φ.unop)

/-- An ideal sheaf on $`T \times_S X` lies in {lean}`relativeEffectiveCartierSubfunctor f` exactly
when it is a relative effective Cartier divisor over {lean}`T`. -/
@[simp]
lemma mem_relativeEffectiveCartierSubfunctor_obj_iff {T : (Over S)ᵒᵖ}
    {I : (baseChangeIdealSheafFunctor f).obj T} :
    I ∈ (relativeEffectiveCartierSubfunctor f).obj T ↔
      Scheme.IdealSheafData.IsRelativeEffectiveCartier I (pullback.fst T.unop.hom f) :=
  Iff.rfl

variable {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)

/-- Relative effective Cartier divisors over a field are the effective Cartier divisors on
the base change to that field. -/
def relativeEffectiveCartierFieldEquiv :
    (relativeEffectiveCartierSubfunctor f).toFunctor.obj (Opposite.op (Over.mk g)) ≃
      {I : (pullback g f).IdealSheafData // I.IsEffectiveCartier} :=
  (Equiv.refl ((pullback g f).IdealSheafData)).subtypeEquiv fun I ↦
    (mem_relativeEffectiveCartierSubfunctor_obj_iff (f := f)).trans
      (I.isRelativeEffectiveCartier_iff_isEffectiveCartier (pullback.fst g f))

/-- The field-point equivalence preserves the underlying ideal. -/
@[simp↓]
theorem relativeEffectiveCartierFieldEquiv_apply_coe
    (I : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (Opposite.op (Over.mk g))) :
    (relativeEffectiveCartierFieldEquiv f g I).val = I.val :=
  (rfl)

/-- The inverse field-point equivalence preserves the underlying ideal. -/
@[simp↓]
theorem relativeEffectiveCartierFieldEquiv_symm_apply_coe
    (I : {I : (pullback g f).IdealSheafData // I.IsEffectiveCartier}) :
    ((relativeEffectiveCartierFieldEquiv f g).symm I).val = I.val :=
  (rfl)

/-- The empty divisor is a relative effective Cartier divisor on every base change of {lean}`X`. -/
lemma top_mem_relativeEffectiveCartierSubfunctor_obj (T : (Over S)ᵒᵖ) :
    (⊤ : (pullback T.unop.hom f).IdealSheafData) ∈
      (relativeEffectiveCartierSubfunctor f).obj T :=
  Scheme.IdealSheafData.isRelativeEffectiveCartier_top _

end

end AlgebraicGeometry

end TauCeti
