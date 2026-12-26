/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Induced
import TauCeti.RepresentationTheory.Induction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection formula for induced representations

For a group homomorphism $`\varphi : G \to H`, a $`G`-representation $`A` and an $`H`-representation
$`B`, the _projection formula_ (or _tensor identity_) is the isomorphism of $`H`-representations

$`\operatorname{Ind}_{\varphi}(A \otimes \operatorname{Res}_{\varphi} B) \cong (\operatorname{Ind}_{\varphi} A) \otimes B`.

It says that induction is a morphism of modules over the representation ring of $`H`: an induced
representation may be tensored with an $`H`-representation either before or after inducing.

Mathlib has only the shadow of this statement obtained by taking $`H`-coinvariants of both sides,
{name}`Rep.coinvariantsTensorIndNatIso`, which it uses for Shapiro's lemma. The isomorphism of
representations itself is not a formal consequence of the induction--restriction adjunction:
{name}`Representation.ind` is built as the coinvariants of $`k[H] \otimes_{k} A`, so the map has to
be produced by hand on representatives and then shown to descend and to be equivariant. That is what
this file does, over an arbitrary commutative ring, at the generality of a group homomorphism rather
than a subgroup inclusion.

The two directions are

$`[h \otimes (a \otimes b)] \mapsto [h \otimes a] \otimes \rho_B(h^{-1})(b)`,
$`[h \otimes a] \otimes b \mapsto [h \otimes (a \otimes \rho_B(h)(b))]`.

The inverse $`h^{-1}` is not decorative. In Mathlib's model, $`g : G` identifies
$`h \otimes (a \otimes b)` with $`\varphi(g)h \otimes (\rho_A(g)(a) \otimes \rho_B(\varphi(g))(b))`,
so a twist $`\rho_B(f h)` by a function $`f : H \to H` descends to the coinvariants as soon as
$`f (\varphi(g) h) \cdot \varphi(g) = f h` for all $`g` and $`h` — a condition on $`f` alone, which
does not mention $`B`. The canonical solution is $`f h = h^{-1}`, and it is also the one that makes
the map $`H`-equivariant, because $`H` acts on $`\operatorname{Ind}_{\varphi} A` by
$`h_1 \cdot [h \otimes a] = [h h_1^{-1} \otimes a]`.

## Main definitions

* {forward}`TauCeti.indProjection`: *the projection formula*,
  $`\operatorname{Ind}_{\varphi}(X \otimes \operatorname{Res}_{\varphi} Y) \cong \operatorname{Ind}_{\varphi} X \otimes Y`
  in $`\operatorname{Rep}(k, H)`.
* {forward}`TauCeti.indProjectionEquiv`, {forward}`TauCeti.indProjectionLEquiv`: the same
  isomorphism as an equivalence of {name}`Representation`s and as a $`k`-linear equivalence of the
  underlying modules, built from the two explicit maps {forward}`TauCeti.indProjectionHom` and
  {forward}`TauCeti.indProjectionInv`.
* {forward}`TauCeti.indProjectionNatIsoLeft`, {forward}`TauCeti.indProjectionNatIsoRight`: the
  projection formula as a natural isomorphism of functors, in the left tensor factor (the
  $`\operatorname{Rep}(k, G)` argument) and in the right one (the $`\operatorname{Rep}(k, H)`
  argument) respectively.
* {forward}`TauCeti.indTensorUnitHom`: the morphism
  $`X \otimes \operatorname{Res}_{\varphi} Y \longrightarrow \operatorname{Res}_{\varphi}(\operatorname{Ind}_{\varphi} X \otimes Y)`,
  $`x \otimes y \mapsto [1 \otimes x] \otimes y`. It is the adjunct of the projection formula.

The classical corollary for a subgroup $`S \le G`,
$`\operatorname{Ind}_S^G(\operatorname{Res}_S^G Y) \cong k[G / S] \otimes Y`, needs the
identification of $`\operatorname{Ind}_S^G(\text{trivial})` with the permutation representation and
therefore lives downstream, as
{name (scope := "TauCeti.RepresentationTheory.Induction.Permutation")}`TauCeti.indResProjection` in
{module -checked}`TauCeti.RepresentationTheory.Induction.Permutation`.

## Main statements

* {forward}`TauCeti.indProjectionHom_apply_mk`, {forward}`TauCeti.indProjectionInv_apply_mk`: the
  two $`k`-linear maps on generators. Every proof below about the projection formula goes through
  these two rules rather than through the definitions.
* {forward}`TauCeti.indProjection_hom_hom_apply`, {forward}`TauCeti.indProjection_inv_hom_apply`:
  the two directions of the $`\operatorname{Rep}(k, H)` isomorphism on generators.
* {forward}`TauCeti.indProjection_hom_naturality_left`,
  {forward}`TauCeti.indProjection_hom_naturality_right`: naturality in each variable.
* {forward}`TauCeti.coinvariantsTensorIndHom_map_indProjection_mk`: the comparison with Mathlib's
  coinvariants shadow. Taking $`H`-coinvariants of
  {forward (full := TauCeti.indProjection)}`indProjection` and following with Mathlib's
  {name}`Rep.coinvariantsTensorIndHom` sends $`[[h \otimes z]]` to {forward_lean}`⟦z⟧`, with no
  trace of $`h` left.

## Implementation notes

{name}`Representation.IndV.mk` at $`\varphi`, $`\rho`, $`h` is a reducible abbreviation for
the composite of {name}`Representation.Coinvariants.mk` with {name}`TensorProduct.mk` applied to
{name}`MonoidAlgebra.single` $`h` $`1`, which {tactic}`simp` unfolds. The generator lemmas
below are therefore stated with
{name (full := Representation.IndV.mk)}`IndV.mk`, the readable form, but are not {tactic}`simp`
lemmas: their left-hand sides are not in {tactic}`simp`-normal form and they never fire. This
matches Mathlib's own {name}`Rep.coinvariantsTensorIndHom_mk_tmul_indVMk`. They are applied by
explicit {tactic}`rw`/{name}`Eq.trans` instead, so that only the two definitions
{forward}`TauCeti.indProjectionHom` and {forward}`TauCeti.indProjectionInv` are ever unfolded, and
only in their own generator lemmas. For the same reason the proofs below reach the generators by an
explicit {name}`Representation.IndV.hom_ext`/{name}`TensorProduct.ext'` chain and peel the resulting
compositions one at a time with {name}`LinearMap.comp_apply` under
{tactic}`conv_lhs`/{tactic}`conv_rhs`: an unrestricted {tactic}`ext`/{tactic}`simp` step also
unfolds {name (full := Representation.IndV.mk)}`IndV.mk`, after which the generator lemmas no longer
match.

The {name}`Representation`-level constructions are universe-polymorphic in $`k`, $`G`, $`H` and the
two carrier modules. The $`\operatorname{Rep}(k, H)` layer is not, and cannot be: {name}`Rep` $`k`
$`G` at universe level $`w` is monoidal only for $`w` the universe of $`k`
({name (scope := "Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic")}`ModuleCat.monoidalCategory`
is stated for {name}`ModuleCat` $`R` at universe level $`u` with $`R : \operatorname{Type} u`),
while $`\operatorname{Ind}_{\varphi}` lands in {name}`Rep` $`k` $`H` at universe level
$`\max(u, v', w)` for $`H : \operatorname{Type} v'`. Tensoring $`\operatorname{Ind}_{\varphi} X`
with $`Y` therefore forces $`H` into the universe of $`k`, exactly as in Mathlib's own
{name}`Rep.coinvariantsTensorIndHom` section; only the source group $`G` stays free.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, §3.3.
* C. W. Curtis, I. Reiner, _Methods of Representation Theory, Vol. I_, §10.
-/

public section

open CategoryTheory MonoidalCategory Representation TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u v v' w w'

section Linear

variable {k : Type u} {G : Type v} {H : Type v'} [CommRing k] [Group G] [Group H] (φ : G →* H)
  {A : Type w} {B : Type w'} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  (ρ : Representation k G A) (τ : Representation k H B)

/-- The forward map of the projection formula,
$`[h \otimes (a \otimes b)] \mapsto [h \otimes a] \otimes \tau(h^{-1})(b)`. The twist by
$`\tau h^{-1}` is what makes the expression independent of the representative: it undoes the
translation of the group coordinate recorded by {name}`Representation.Coinvariants.mk_self_apply`.
-/
noncomputable def indProjectionHom :
    IndV φ (ρ.tprod (τ.comp φ)) →ₗ[k] IndV φ ρ ⊗[k] B :=
  Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.lift _ k H fun h => TensorProduct.map (IndV.mk φ ρ h) (τ h⁻¹)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g => by
    ext h a b
    simpa using congrArg (· ⊗ₜ[k] τ h⁻¹ b)
      (Coinvariants.mk_self_apply (tprod ((leftRegular k H).comp φ) ρ) g
        (MonoidAlgebra.single h 1 ⊗ₜ[k] a))

/-- {name}`TauCeti.indProjectionHom` on generators. This is the only place the definition is
unfolded; every later proof rewrites with this rule instead. -/
theorem indProjectionHom_apply_mk (h : H) (a : A) (b : B) :
    indProjectionHom φ ρ τ (IndV.mk φ (ρ.tprod (τ.comp φ)) h (a ⊗ₜ[k] b))
      = IndV.mk φ ρ h a ⊗ₜ[k] τ h⁻¹ b := by
  simp [indProjectionHom]

/-- The backward map of the projection formula,
$`[h \otimes a] \otimes b \mapsto [h \otimes (a \otimes \tau(h)(b))]`. -/
noncomputable def indProjectionInv :
    IndV φ ρ ⊗[k] B →ₗ[k] IndV φ (ρ.tprod (τ.comp φ)) :=
  TensorProduct.lift <| Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.lift _ k H fun h =>
      ((TensorProduct.mk k A B).compr₂ (IndV.mk φ (ρ.tprod (τ.comp φ)) h)).compl₂ (τ h)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g => by
    ext h a b
    simpa using Coinvariants.mk_self_apply (tprod ((leftRegular k H).comp φ) (ρ.tprod (τ.comp φ)))
      g (MonoidAlgebra.single h 1 ⊗ₜ[k] (a ⊗ₜ[k] τ h b))

/-- {name}`TauCeti.indProjectionInv` on generators. This is the only place the definition is
unfolded; every later proof rewrites with this rule instead. -/
theorem indProjectionInv_apply_mk (h : H) (a : A) (b : B) :
    indProjectionInv φ ρ τ (IndV.mk φ ρ h a ⊗ₜ[k] b)
      = IndV.mk φ (ρ.tprod (τ.comp φ)) h (a ⊗ₜ[k] τ h b) := by
  simp [indProjectionInv]

/-- The projection formula as a {lean}`k`-linear equivalence of the underlying modules: the two maps
above are mutually inverse because $`\tau h` and $`\tau h^{-1}` cancel. -/
noncomputable def indProjectionLEquiv :
    IndV φ (ρ.tprod (τ.comp φ)) ≃ₗ[k] IndV φ ρ ⊗[k] B :=
  LinearEquiv.ofLinearMap (indProjectionHom φ ρ τ) (indProjectionInv φ ρ τ)
    (by
      ext h a b
      exact (congrArg (indProjectionHom φ ρ τ) (indProjectionInv_apply_mk φ ρ τ h a b)).trans <|
        (indProjectionHom_apply_mk φ ρ τ h a (τ h b)).trans <| by simp)
    (by
      ext h a b
      exact (congrArg (indProjectionInv φ ρ τ) (indProjectionHom_apply_mk φ ρ τ h a b)).trans <|
        (indProjectionInv_apply_mk φ ρ τ h a (τ h⁻¹ b)).trans <| by simp)

/-- {name}`TauCeti.indProjectionLEquiv` is {name}`TauCeti.indProjectionHom` in the forward
direction. -/
@[simp]
theorem indProjectionLEquiv_apply (x : IndV φ (ρ.tprod (τ.comp φ))) :
    indProjectionLEquiv φ ρ τ x = indProjectionHom φ ρ τ x :=
  (rfl)

/-- {name}`TauCeti.indProjectionLEquiv` is {name}`TauCeti.indProjectionInv` in the backward
direction. -/
@[simp]
theorem indProjectionLEquiv_symm_apply (y : IndV φ ρ ⊗[k] B) :
    (indProjectionLEquiv φ ρ τ).symm y = indProjectionInv φ ρ τ y :=
  (rfl)

/-- The projection formula as an equivalence of representations. Equivariance is the computation
$`(h h_1^{-1})^{-1} = h_1 h^{-1}`: translating the group coordinate on the induced side by
$`h_1^{-1}` on the right is matched by acting with $`h_1` on the second tensor factor. -/
noncomputable def indProjectionEquiv :
    (Representation.ind φ (ρ.tprod (τ.comp φ))).Equiv ((Representation.ind φ ρ).tprod τ) :=
  Representation.Equiv.mk (indProjectionLEquiv φ ρ τ) fun h₁ =>
    IndV.hom_ext φ _ fun h => TensorProduct.ext' fun a b => by
      conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply]
      conv_rhs => rw [LinearMap.comp_apply, LinearMap.comp_apply]
      rw [LinearEquiv.coe_toLinearMap, indProjectionLEquiv_apply, indProjectionLEquiv_apply,
        Representation.tprod_apply, Representation.ind_mk, indProjectionHom_apply_mk,
        indProjectionHom_apply_mk]
      simp

/-- {name}`TauCeti.indProjectionEquiv` is {name}`TauCeti.indProjectionHom` in the forward direction.
-/
@[simp]
theorem indProjectionEquiv_apply (x : IndV φ (ρ.tprod (τ.comp φ))) :
    indProjectionEquiv φ ρ τ x = indProjectionHom φ ρ τ x :=
  (rfl)

end Linear

section Rep

variable {k : Type u} {G : Type v} {H : Type u} [CommRing k] [Group G] [Group H] (φ : G →* H)
  (X : Rep.{u} k G) (Y : Rep.{u} k H)

/-- *The projection formula* in {lean}`Rep k H`: inducing a representation tensored with a
restricted one is the induced representation tensored with the original,
$`\operatorname{Ind}_{\varphi}(X \otimes \operatorname{Res}_{\varphi} Y) \cong (\operatorname{Ind}_{\varphi} X) \otimes Y`.
-/
noncomputable def indProjection : Rep.ind φ (X ⊗ Rep.res φ Y) ≅ Rep.ind φ X ⊗ Y :=
  Rep.mkIso (indProjectionEquiv φ X.ρ Y.ρ)

/-- The forward direction of {name}`TauCeti.indProjection` on generators. Not a {tactic}`simp`
lemma: {tactic}`simp` unfolds the reducible {name}`Representation.IndV.mk`, so the left-hand side is
not in {tactic}`simp`-normal form. -/
theorem indProjection_hom_hom_apply (h : H) (x : X) (y : Y) :
    (indProjection φ X Y).hom.hom (IndV.mk φ (X ⊗ Rep.res φ Y).ρ h (x ⊗ₜ[k] y))
      = IndV.mk φ X.ρ h x ⊗ₜ[k] Y.ρ h⁻¹ y :=
  indProjectionHom_apply_mk φ X.ρ Y.ρ h x y

/-- The backward direction of {name}`TauCeti.indProjection` on generators. -/
theorem indProjection_inv_hom_apply (h : H) (x : X) (y : Y) :
    (indProjection φ X Y).inv.hom (IndV.mk φ X.ρ h x ⊗ₜ[k] y)
      = IndV.mk φ (X ⊗ Rep.res φ Y).ρ h (x ⊗ₜ[k] Y.ρ h y) :=
  indProjectionInv_apply_mk φ X.ρ Y.ρ h x y

/-- The projection formula is natural in the left tensor factor, the {lean}`Rep k G` argument. -/
theorem indProjection_hom_naturality_left {X X' : Rep.{u} k G} (f : X ⟶ X') (Y : Rep.{u} k H) :
    Rep.indMap φ (f ⊗ₘ 𝟙 (Rep.res φ Y)) ≫ (indProjection φ X' Y).hom
      = (indProjection φ X Y).hom ≫ (Rep.indMap φ f ⊗ₘ 𝟙 Y) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (IndV.hom_ext φ _ fun h =>
    TensorProduct.ext' fun x y => ?_))
  have hmap : (Rep.indMap φ (f ⊗ₘ 𝟙 (Rep.res φ Y))).hom
      (IndV.mk φ (X ⊗ Rep.res φ Y).ρ h (x ⊗ₜ[k] y))
        = IndV.mk φ (X' ⊗ Rep.res φ Y).ρ h (f.hom x ⊗ₜ[k] y) := by
    simp
  conv_lhs => rw [LinearMap.comp_apply]
  conv_rhs => rw [LinearMap.comp_apply]
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [hmap, indProjection_hom_hom_apply, indProjection_hom_hom_apply]
  simp [Rep.indMap]

/-- The projection formula is natural in the right tensor factor, the {lean}`Rep k H` argument. -/
theorem indProjection_hom_naturality_right (X : Rep.{u} k G) {Y Y' : Rep.{u} k H} (g : Y ⟶ Y') :
    Rep.indMap φ (𝟙 X ⊗ₘ (Rep.resFunctor φ).map g) ≫ (indProjection φ X Y').hom
      = (indProjection φ X Y).hom ≫ (𝟙 (Rep.ind φ X) ⊗ₘ g) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (IndV.hom_ext φ _ fun h =>
    TensorProduct.ext' fun x y => ?_))
  have hmap : (Rep.indMap φ (𝟙 X ⊗ₘ (Rep.resFunctor φ).map g)).hom
      (IndV.mk φ (X ⊗ Rep.res φ Y).ρ h (x ⊗ₜ[k] y))
        = IndV.mk φ (X ⊗ Rep.res φ Y').ρ h (x ⊗ₜ[k] g.hom y) := by
    simp
  conv_lhs => rw [LinearMap.comp_apply]
  conv_rhs => rw [LinearMap.comp_apply]
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [hmap, indProjection_hom_hom_apply, indProjection_hom_hom_apply]
  simp [← Rep.hom_comm_apply]

/-- The morphism
$`X \otimes \operatorname{Res}_{\varphi} Y \longrightarrow \operatorname{Res}_{\varphi}(\operatorname{Ind}_{\varphi} X \otimes Y)`
of representations of {lean}`G` that sends $`x \otimes y` to $`[1 \otimes x] \otimes y`. -/
noncomputable def indTensorUnitHom : X ⊗ Rep.res φ Y ⟶ Rep.res φ (Rep.ind φ X ⊗ Y) :=
  (Rep.indResAdjunction.{u} k φ).unit.app X ▷ Rep.res φ Y

/-- The value of {name}`TauCeti.indTensorUnitHom` on a pure tensor. -/
-- Simplify before `Rep.tensor_V` and `Rep.tensor_ρ` rewrite the type of the morphism.
@[simp↓]
theorem indTensorUnitHom_hom_apply_tmul (x : X) (y : Y) :
    (indTensorUnitHom φ X Y).hom (x ⊗ₜ[k] y) = IndV.mk φ X.ρ 1 x ⊗ₜ[k] y :=
  congrArg (· ⊗ₜ[k] y) (Rep.indResAdjunction_unit_app_hom_apply φ X x)

/-- {name}`TauCeti.indTensorUnitHom` is the adjunct of the projection formula for induction and
restriction. -/
theorem unit_comp_resMap_indProjection_hom :
    (Rep.indResAdjunction.{u} k φ).unit.app (X ⊗ Rep.res φ Y) ≫
      (Rep.resFunctor φ).map (indProjection φ X Y).hom = indTensorUnitHom φ X Y := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y ↦ ?_))
  calc (indProjection φ X Y).hom.hom
        (((Rep.indResAdjunction.{u} k φ).unit.app (X ⊗ Rep.res φ Y)).hom (x ⊗ₜ[k] y))
    _ = (indProjection φ X Y).hom.hom (IndV.mk φ (X ⊗ Rep.res φ Y).ρ 1 (x ⊗ₜ[k] y)) :=
      congrArg _ (Rep.indResAdjunction_unit_app_hom_apply φ (X ⊗ Rep.res φ Y) (x ⊗ₜ[k] y))
    _ = IndV.mk φ X.ρ 1 x ⊗ₜ[k] Y.ρ 1⁻¹ y := indProjection_hom_hom_apply φ X Y 1 x y
    _ = (indTensorUnitHom φ X Y).hom (x ⊗ₜ[k] y) := by
      rw [inv_one, map_one]
      exact (indTensorUnitHom_hom_apply_tmul φ X Y x y).symm

/-- {name}`TauCeti.indTensorUnitHom` is natural in both representations. -/
@[reassoc]
theorem tensorHom_comp_indTensorUnitHom {X X' : Rep.{u} k G} (f : X ⟶ X') {Y Y' : Rep.{u} k H}
    (g : Y ⟶ Y') :
    (f ⊗ₘ (Rep.resFunctor φ).map g) ≫ indTensorUnitHom φ X' Y' =
      indTensorUnitHom φ X Y ≫ (Rep.resFunctor φ).map ((Rep.indFunctor k φ).map f ⊗ₘ g) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y ↦ ?_))
  exact congrArg (· ⊗ₜ[k] g.hom y)
    congr(($((Rep.indResAdjunction.{u} k φ).unit.naturality f)).hom x)

/-- The projection formula as a natural isomorphism in the left tensor factor: the functors
$`X \mapsto \operatorname{Ind}_{\varphi}(X \otimes \operatorname{Res}_{\varphi} Y)` and
$`X \mapsto (\operatorname{Ind}_{\varphi} X) \otimes Y` from {lean}`Rep k G` to {lean}`Rep k H`
agree. -/
noncomputable def indProjectionNatIsoLeft (Y : Rep.{u} k H) :
    (curriedTensor (Rep.{u} k G)).flip.obj (Rep.res φ Y) ⋙ Rep.indFunctor k φ
      ≅ Rep.indFunctor k φ ⋙ (curriedTensor (Rep.{u} k H)).flip.obj Y :=
  NatIso.ofComponents (fun X => indProjection φ X Y) fun {_ _} f => by
    simpa using indProjection_hom_naturality_left φ f Y

/-- The projection formula as a natural isomorphism in the right tensor factor: the endofunctors
$`Y \mapsto \operatorname{Ind}_{\varphi}(X \otimes \operatorname{Res}_{\varphi} Y)` and
$`Y \mapsto (\operatorname{Ind}_{\varphi} X) \otimes Y` of {lean}`Rep k H` agree. This is the shape
of Mathlib's coinvariants version {name}`Rep.coinvariantsTensorIndNatIso`. -/
noncomputable def indProjectionNatIsoRight (X : Rep.{u} k G) :
    Rep.resFunctor φ ⋙ (curriedTensor (Rep.{u} k G)).obj X ⋙ Rep.indFunctor k φ
      ≅ (curriedTensor (Rep.{u} k H)).obj (Rep.ind φ X) :=
  NatIso.ofComponents (indProjection φ X) fun {_ _} g => by
    simpa using indProjection_hom_naturality_right φ X g

end Rep

section Comparison

variable {k : Type u} {G H : Type u} [CommRing k] [Group G] [Group H] (φ : G →* H)

/-- *The comparison with Mathlib's coinvariants shadow.* Applying {lean}`H`-coinvariants to
{name}`TauCeti.indProjection` and composing with {name}`Rep.coinvariantsTensorIndHom` sends the
class of a generator $`[h \otimes z]` to {forward_lean}`⟦z⟧`, with no trace of {lean}`h` left: the
twist {lean}`Y.ρ h⁻¹` introduced by the projection formula is absorbed by the coinvariants relation.

This computes that one composite on generators; it is not an equality of the two isomorphisms, which
do not have the same source and target: {name}`Rep.coinvariantsTensorIndHom` runs from the
coinvariants of $`(\operatorname{Ind}_{\varphi} X) \otimes Y` to the coinvariants of
$`X \otimes \operatorname{Res}_{\varphi} Y` downstairs, while {name}`TauCeti.indProjection` is an
isomorphism in {lean}`Rep k H` upstairs. -/
theorem coinvariantsTensorIndHom_map_indProjection_mk (X : Rep k G) (Y : Rep k H)
    (h : H) (x : X) (y : Y) :
    (Rep.coinvariantsTensorIndHom φ X Y).hom
        (((Rep.coinvariantsFunctor k H).map (indProjection φ X Y).hom).hom
          (Coinvariants.mk _ (IndV.mk φ (X ⊗ Rep.res φ Y).ρ h (x ⊗ₜ[k] y))))
      = Coinvariants.mk (X.ρ.tprod ((Rep.res φ Y).ρ)) (x ⊗ₜ[k] y) := by
  -- `key` is simplified from Mathlib's lemma rather than stated: elaborating the stated form
  -- checks the carrier of `Rep.coinvariantsTensorMk` through `curriedTensor`, most of a second.
  have key := Rep.coinvariantsTensorIndHom_mk_tmul_indVMk φ (1 : H) x y
  simp only [Functor.postcompose₂_obj_obj_obj_obj, curriedTensor_obj_obj,
    Rep.coinvariantsFunctor_obj_carrier, Rep.tensor_V, Rep.tensor_ρ, Rep.res_obj_ρ,
    LinearMap.coe_comp, Function.comp_apply, mk_apply, LinearMap.compr₂_apply, map_one,
    one_apply_eq_self] at key
  refine Eq.trans ?_ key
  refine congrArg (Rep.coinvariantsTensorIndHom φ X Y).hom ?_
  refine Eq.trans (congrArg (Coinvariants.mk _) (indProjection_hom_hom_apply φ X Y h x y)) ?_
  simp

end Comparison

end TauCeti
