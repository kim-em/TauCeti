/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import Mathlib.LinearAlgebra.PID
import TauCeti.Algebra.MonoidAlgebra.Trace
import TauCeti.LinearAlgebra.Trace.Idempotent
import scripts.DocRoles

set_option doc.verso true

/-!
# Intertwining maps out of, and the character of, the left ideal of a quasi-idempotent

Let $`\sigma` be a representation of a monoid $`G` on $`V` over a commutative semiring $`k`, and let
$`a` be an element of the monoid algebra $`k[G]` that is *quasi-idempotent*:
$`a \cdot a = \kappa \cdot a` for a unit $`\kappa` of $`k`. The left ideal $`k[G] a` is a
representation of $`G` by left multiplication, and this file identifies the intertwining maps out of
it:

$`\operatorname{Hom}_G(k[G] a, V) \simeq_{k} a V`, by $`f \mapsto f a`,

where $`a V` is the image of $`a` acting on $`V` through $`\sigma`.

This identifies the intertwiner space with a subspace of $`V` itself, the image of $`a`. In a split
semisimple setting, when $`k[G] a` is irreducible, this intertwiner space is its multiplicity space
in $`V`. The identification is natural in $`V`
({forward}`Representation.spanSingletonHomEquivRange_comp`), so any operator on $`V` commuting with
$`G` acts compatibly on both sides.

Allowing a scalar $`\kappa` rather than asking for an idempotent is what the applications need: the
Young symmetrizer $`c_t` satisfies $`c_t \cdot c_t = \kappa \cdot c_t` with
$`\kappa = n! / \dim (k[S_n] c_t)`, and it is $`c_t` itself, not its normalization, whose image cuts
out the Weyl module.

Both directions are elementary. The monoid-algebra linear map corresponding to an intertwining map
commutes with the whole of $`k[G]`, so its value on an element $`r a` of the ideal is $`r` applied
to its value at $`a`, which therefore determines it; and that value lies in $`a V` because
$`a = \kappa^{-1} a a`. Conversely a vector $`a v` of $`a V` defines the intertwining map
$`x \mapsto \kappa^{-1} x (a v)`, which sends $`a` to $`\kappa^{-1} a a v = a v`.

For a finite group over a field the character of $`k[G] a` is read off from the coefficients of
$`a` ({forward}`Representation.mul_char_ofModule'_span_singleton`):

$`\kappa \cdot \chi(g) = \sum_{\sigma} a_{\sigma^{-1} g^{-1} \sigma}`.

Right multiplication by $`a` maps $`k[G]` into the ideal and acts on it as $`\kappa`, so composing
it with left multiplication by $`g` gives an endomorphism of $`k[G]` whose trace is
$`\kappa \cdot \chi(g)` ({name}`TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range`); the
right-hand side is the same trace computed in the basis of group elements.

## Main definitions

* {forward}`Representation.spanSingletonHomEquivRange`: *the dictionary*
  $`\operatorname{Hom}_G(k[G] a, V) \simeq_{k} a V`, evaluation at the generator $`a`.

## Main results

* {forward}`Representation.coe_spanSingletonHomEquivRange_apply`: the dictionary evaluates at
  the generator.
* {forward}`Representation.spanSingletonHomEquivRange_symm_apply_smul_generator`: its inverse
  sends a vector of $`a V` to the intertwining map taking $`r a` to $`r` applied to that vector.
* {forward}`Representation.spanSingletonHomEquivRange_comp`: naturality in the target.
* {forward}`Representation.mul_char_ofModule'_span_singleton`: the character of $`k[G] a`,
  multiplied by $`\kappa`, is a sum of coefficients of $`a` over the conjugates of $`g^{-1}`.

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, Section I.4, for the idempotent case $`\operatorname{Hom}_A(Ae, M) \cong eM`.
* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 6, where the
  quasi-idempotent Young symmetrizers are the case that matters.
-/

public section

namespace Representation

open scoped MonoidAlgebra
open TauCeti (spanSingletonGenerator coe_spanSingletonGenerator
  exists_smul_spanSingletonGenerator smul_spanSingletonGenerator_self)

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
variable (σ : Representation k G V) {a : k[G]} {κ : k}

/-- The representation of `G` on the left ideal `k[G] a` by left multiplication. -/
local notation "ρₐ" a =>
  ofModule' (k := k) (G := G) (Ideal.span {a} : Ideal k[G])

/-- An intertwining map out of $`k[G] a` sends $`r a` to {lean}`r` applied to its value at
{lean}`a`.
-/
private theorem intertwining_apply_smul_generator (f : IntertwiningMap (ρₐ a) σ) (r : k[G]) :
    f (r • spanSingletonGenerator a) = σ.asAlgebraHom r (f (spanSingletonGenerator a)) := by
  rw [← TauCeti.Representation.asAlgebraHom_ofModule'_apply]
  exact (IntertwiningMap.equivLinearMapAsModule _ _ f).map_smul' r _

/-- The value of an intertwining map out of $`k[G] a` at the generator lies in the image of
{lean}`a`. -/
private theorem intertwining_apply_generator_mem_range (hκ : IsUnit κ) (ha : a * a = κ • a)
    (f : IntertwiningMap (ρₐ a) σ) :
    f (spanSingletonGenerator a) ∈ LinearMap.range (σ.asAlgebraHom a) := by
  refine ⟨(↑hκ.unit⁻¹ : k) • f (spanSingletonGenerator a), ?_⟩
  rw [map_smul, ← intertwining_apply_smul_generator, smul_spanSingletonGenerator_self ha, map_smul,
    smul_smul, hκ.val_inv_mul, one_smul]

/-- The intertwining map out of $`k[G] a` attached to a vector {lean}`v`: it sends $`x` to
$`\kappa^{-1} x v`. -/
private noncomputable def intertwiningOfVector (hκ : IsUnit κ) (v : V) :
    IntertwiningMap (ρₐ a) σ where
  toFun x := (↑hκ.unit⁻¹ : k) • σ.asAlgebraHom (x : k[G]) v
  map_add' x y := by simp only [Submodule.coe_add, map_add, LinearMap.add_apply, smul_add]
  map_smul' c x := by
    rw [Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply, RingHom.id_apply,
      smul_comm c]
  isIntertwining' g := by
    ext x
    simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      TauCeti.Representation.ofModule'_apply, Submodule.coe_smul, smul_eq_mul, map_mul,
      mul_apply_eq_comp, asAlgebraHom_single_one, map_smul]

private theorem intertwiningOfVector_apply (hκ : IsUnit κ) (v : V)
    (x : (Ideal.span {a} : Ideal k[G])) :
    intertwiningOfVector σ hκ v x = (↑hκ.unit⁻¹ : k) • σ.asAlgebraHom (x : k[G]) v :=
  rfl

/-- *Intertwining maps out of the left ideal of a quasi-idempotent.* If
$`a \cdot a = \kappa \cdot a` with {lean}`κ` a unit, evaluation at the generator identifies the
intertwining maps from $`k[G] a` to {lean}`V` with the image of {lean}`a` acting on {lean}`V`. -/
noncomputable def spanSingletonHomEquivRange (hκ : IsUnit κ) (ha : a * a = κ • a) :
    IntertwiningMap (ρₐ a) σ ≃ₗ[k] LinearMap.range (σ.asAlgebraHom a) where
  toFun f := ⟨f (spanSingletonGenerator a), intertwining_apply_generator_mem_range σ hκ ha f⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun v := intertwiningOfVector σ hκ v
  left_inv f := by
    refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    obtain ⟨r, rfl⟩ := exists_smul_spanSingletonGenerator x
    dsimp only
    rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply,
      intertwiningOfVector_apply,
      intertwining_apply_smul_generator, Submodule.coe_smul, smul_eq_mul,
      coe_spanSingletonGenerator, map_mul, mul_apply_eq_comp]
    -- `a` applied to the value at `a` is the value at `a • a = κ • a`, so `κ⁻¹` cancels
    rw [← intertwining_apply_smul_generator, smul_spanSingletonGenerator_self ha, map_smul,
      map_smul, smul_smul, hκ.val_inv_mul, one_smul]
  right_inv := by
    rintro ⟨_, u, rfl⟩
    refine Subtype.ext ?_
    dsimp only
    rw [intertwiningOfVector_apply, coe_spanSingletonGenerator, ← mul_apply_eq_comp,
      ← map_mul, ha, map_smul, LinearMap.smul_apply, smul_smul, hκ.val_inv_mul, one_smul]

/-- The dictionary evaluates an intertwining map at the generator {lean}`a`. -/
@[simp]
theorem coe_spanSingletonHomEquivRange_apply (hκ : IsUnit κ) (ha : a * a = κ • a)
    (f : IntertwiningMap (ρₐ a) σ) :
    (spanSingletonHomEquivRange σ hκ ha f : V) = f (spanSingletonGenerator a) :=
  (rfl)

/-- The intertwining map attached to a vector {lean}`w` of $`a V` sends $`r a` to $`r w`. -/
theorem spanSingletonHomEquivRange_symm_apply_smul_generator (hκ : IsUnit κ)
    (ha : a * a = κ • a) (w : LinearMap.range (σ.asAlgebraHom a)) (r : k[G]) :
    (spanSingletonHomEquivRange σ hκ ha).symm w (r • spanSingletonGenerator a) =
      σ.asAlgebraHom r w := by
  rw [intertwining_apply_smul_generator, ← coe_spanSingletonHomEquivRange_apply σ hκ ha,
    LinearEquiv.apply_symm_apply]

/-- The intertwining map attached to a vector {lean}`w` of $`a V` sends the generator {lean}`a` to
{lean}`w`. -/
@[simp]
theorem spanSingletonHomEquivRange_symm_apply_generator (hκ : IsUnit κ) (ha : a * a = κ • a)
    (w : LinearMap.range (σ.asAlgebraHom a)) :
    (spanSingletonHomEquivRange σ hκ ha).symm w (spanSingletonGenerator a) = w := by
  simpa using spanSingletonHomEquivRange_symm_apply_smul_generator σ hκ ha w 1

/-- *Naturality in the target.* Composing with an intertwining map $`T : V \to W` corresponds, on
the images of {lean}`a`, to applying {lean}`T`. -/
theorem spanSingletonHomEquivRange_comp {W : Type*} [AddCommMonoid W] [Module k W]
    {τ : Representation k G W} (hκ : IsUnit κ) (ha : a * a = κ • a)
    (T : IntertwiningMap σ τ) (f : IntertwiningMap (ρₐ a) σ) :
    (spanSingletonHomEquivRange τ hκ ha (T.comp f) : W) =
      T (spanSingletonHomEquivRange σ hκ ha f) :=
  (rfl)

/-! ### The character of the left ideal -/

section Character

variable {k G : Type*} [Field k] [Group G] [Fintype G] {a : k[G]} {κ : k}

/-- *The character of the left ideal of a quasi-idempotent.* If $`a \cdot a = \kappa \cdot a`, then
{lean}`κ` times the character of $`k[G] a` at {lean}`g` is
$`\sum_{\sigma} a_{\sigma^{-1} g^{-1} \sigma}`, the sum of the coefficients of {lean}`a` over the
conjugates of $`g^{-1}`, each counted once for every element of {lean}`G` conjugating $`g^{-1}` to
it. -/
theorem mul_char_ofModule'_span_singleton (ha : a * a = κ • a) (g : G) :
    κ * (ofModule' (k := k) (G := G) (Ideal.span {a} : Ideal k[G])).character g =
      ∑ σ : G, a.coeff (σ⁻¹ * g⁻¹ * σ) := by
  set I : Ideal k[G] := Ideal.span {a}
  -- right multiplication by `a` is essentially idempotent, with range the ideal `I`
  have hc : LinearMap.mulRight k a * LinearMap.mulRight k a = κ • LinearMap.mulRight k a :=
    LinearMap.ext fun x => by simp [mul_assoc, ha]
  have hrange : LinearMap.range (LinearMap.mulRight k a) = I.restrictScalars k := by
    ext x; simp [I, Ideal.mem_span_singleton', eq_comm]
  -- the identity of carriers between `range (mulRight a)` and `I`
  let e := (LinearEquiv.ofEq _ _ hrange).trans ((I.restrictScalarsEquiv k).restrictScalars k)
  -- left multiplication by `g` commutes with right multiplication by `a`, so preserves its range
  have hg : ∀ x ∈ LinearMap.range (LinearMap.mulRight k a),
      LinearMap.mulLeft k (MonoidAlgebra.single g 1) x ∈ LinearMap.range (LinearMap.mulRight k a) :=
    Function.Semiconj.mapsTo_range <| LinearMap.congr_fun
      (LinearMap.commute_mulLeft_right _ a).symm.eq
  rw [← MonoidAlgebra.trace_mulLeft_single_mul_mulRight, (LinearMap.commute_mulLeft_right _ a).eq,
    TauCeti.LinearMap.trace_mul_eq_mul_trace_restrict_range hc hg, character,
    ← LinearMap.trace_conj' _ e]
  -- transported along `e`, left multiplication by `g` on the range is the action on `I`
  congr 2

end Character

end Representation
