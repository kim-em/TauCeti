/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Induced
import TauCeti.RepresentationTheory.Coinduced
import TauCeti.RepresentationTheory.Induction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The internal hom out of an induced representation is coinduced

For a group homomorphism $`\varphi` from $`G` to $`H`, a $`G`-representation $`A` and an
$`H`-representation $`B`, this file constructs the isomorphism of $`H`-representations

$`\operatorname{Hom}(\operatorname{Ind}_{\varphi} A, B) \cong \operatorname{Coind}_{\varphi}(\operatorname{Hom}(A, \operatorname{Res}_{\varphi} B))`,
$`F \mapsto (h \mapsto (a \mapsto h \cdot F([\![h \otimes a]\!])))`.

Its inverse sends $`f` to the map $`[\![h \otimes a]\!] \mapsto h^{-1} \cdot f(h, a)`. No finiteness
of the index is assumed. For the inclusion of a subgroup and the trivial representation $`A = k`,
the left side is the internal hom out of the permutation module $`k[H / G]`. Together with Shapiro's
lemma for coinduced representations, the isomorphism computes the cohomology of this internal hom.

## Main definitions

* {forward}`MonoidHom.indHomCoindLEquiv`: the isomorphism as a $`k`-linear equivalence.
* {forward}`MonoidHom.indHomCoindEquiv`: the isomorphism as an equivalence of representations.
* {forward}`MonoidHom.indHomCoindIso`: the isomorphism in $`\operatorname{Rep}(k, H)`.
* {forward}`MonoidHom.indHomEval`: the morphism
  $`\operatorname{Res}_{\varphi} \operatorname{Hom}(\operatorname{Ind}_{\varphi} A, B) \longrightarrow \operatorname{Hom}(A, \operatorname{Res}_{\varphi} B)`
  that sends $`F` to $`a \mapsto F([\![1 \otimes a]\!])`. Its adjunct is the isomorphism above.

## Main results

* {forward}`MonoidHom.indHomCoindLEquiv_apply_coe`,
  {forward}`MonoidHom.indHomCoindLEquiv_symm_apply_mk`: the two directions on elements.

## Implementation notes

The inverse map follows the construction of {name}`Rep.indResHomEquiv` in Mathlib
({module}`Mathlib.RepresentationTheory.Induced`), which descends an equivariant map
$`A \to \operatorname{Res}_{\varphi} B` to $`\operatorname{Ind}_{\varphi} A \to B`. Here the single
map is replaced by the function $`f` on $`H`, and its equivariance is replaced by the condition that
defines the coinduced representation.

## References

* K. S. Brown, _Cohomology of Groups_, Springer (1982), Chapter III, §5.
-/

public section

open CategoryTheory Representation TensorProduct

namespace MonoidHom

universe u v v' w

section Linear

variable {k G H A B : Type*} [CommRing k] [Group G] [Group H] (φ : G →* H)
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  (ρ : Representation k G A) (τ : Representation k H B)

/-- The {lean}`k`-linear equivalence
$`\operatorname{Hom}(\operatorname{Ind}_{\varphi} A, B) \simeq \operatorname{Coind}_{\varphi}(\operatorname{Hom}(A, \operatorname{Res}_{\varphi} B))`
that sends $`F` to the function $`h \mapsto (a \mapsto h \cdot F([\![h \otimes a]\!]))`. -/
noncomputable def indHomCoindLEquiv :
    (IndV φ ρ →ₗ[k] B) ≃ₗ[k] coindV φ (linHom ρ (τ.comp φ)) where
  toFun F := ⟨fun h ↦ τ h ∘ₗ F ∘ₗ IndV.mk φ ρ h, fun g h ↦ LinearMap.ext fun a ↦ by
    simp [linHom_apply]⟩
  map_add' F F' := Subtype.ext <| funext fun h ↦ LinearMap.ext fun a ↦
    map_add (τ h) (F (IndV.mk φ ρ h a)) (F' (IndV.mk φ ρ h a))
  map_smul' c F := Subtype.ext <| funext fun h ↦ LinearMap.ext fun a ↦
    map_smul (τ h) c (F (IndV.mk φ ρ h a))
  invFun f := Coinvariants.lift _ (TensorProduct.lift <|
      (Finsupp.lift _ k H fun h ↦ τ h⁻¹ ∘ₗ f.val h) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g ↦ by
    ext h a
    simp [f.property g h, ← mul_apply_eq_comp, ← map_mul]
  left_inv F := IndV.hom_ext φ ρ fun h ↦ LinearMap.ext fun a ↦ by simp
  right_inv f := Subtype.ext <| funext fun h ↦ LinearMap.ext fun a ↦ by simp

/-- The value of {name}`MonoidHom.indHomCoindLEquiv` at a group element. -/
@[simp]
theorem indHomCoindLEquiv_apply_coe (F : IndV φ ρ →ₗ[k] B) (h : H) (a : A) :
    (indHomCoindLEquiv φ ρ τ F).val h a = τ h (F (IndV.mk φ ρ h a)) :=
  (rfl)

/-- The inverse of {name}`MonoidHom.indHomCoindLEquiv` on generators. -/
@[simp↓]
theorem indHomCoindLEquiv_symm_apply_mk (f : coindV φ (linHom ρ (τ.comp φ))) (h : H) (a : A) :
    (indHomCoindLEquiv φ ρ τ).symm f (IndV.mk φ ρ h a) = τ h⁻¹ (f.val h a) := by
  simp [indHomCoindLEquiv]

/-- The equivalence of representations
$`\operatorname{Hom}(\operatorname{Ind}_{\varphi} A, B) \simeq \operatorname{Coind}_{\varphi}(\operatorname{Hom}(A, \operatorname{Res}_{\varphi} B))`.
-/
noncomputable def indHomCoindEquiv :
    (linHom (Representation.ind φ ρ) τ).Equiv
      (Representation.coind φ (linHom ρ (τ.comp φ))) :=
  Representation.Equiv.mk (indHomCoindLEquiv φ ρ τ) fun h₀ ↦
    LinearMap.ext fun F ↦ Subtype.ext <| funext fun h ↦ LinearMap.ext fun a ↦ by
      simp [linHom_apply, coe_coind_apply]

/-- {name}`MonoidHom.indHomCoindEquiv` is {name}`MonoidHom.indHomCoindLEquiv` on vectors. -/
@[simp]
theorem indHomCoindEquiv_apply (F : IndV φ ρ →ₗ[k] B) :
    indHomCoindEquiv φ ρ τ F = indHomCoindLEquiv φ ρ τ F :=
  (rfl)

/-- The inverse of {name}`MonoidHom.indHomCoindEquiv` is the inverse of
{name}`MonoidHom.indHomCoindLEquiv` on vectors. -/
@[simp]
theorem indHomCoindEquiv_symm_apply (f : coindV φ (linHom ρ (τ.comp φ))) :
    (indHomCoindEquiv φ ρ τ).symm f = (indHomCoindLEquiv φ ρ τ).symm f :=
  (rfl)

end Linear

section Rep

variable {k : Type u} {G : Type v} {H : Type v'} [CommRing k] [Group G] [Group H] (φ : G →* H)

/-- The isomorphism
$`\operatorname{Hom}(\operatorname{Ind}_{\varphi} X, Y) \cong \operatorname{Coind}_{\varphi}(\operatorname{Hom}(X, \operatorname{Res}_{\varphi} Y))`
in {lean}`Rep k H`. -/
noncomputable def indHomCoindIso (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H) :
    (Rep.ihom (Rep.ind φ X)).obj Y ≅ Rep.coind φ ((Rep.ihom X).obj (Rep.res φ Y)) :=
  Rep.mkIso (indHomCoindEquiv φ X.ρ Y.ρ)

/-- The forward direction of {name}`MonoidHom.indHomCoindIso` is
{name}`MonoidHom.indHomCoindLEquiv`. -/
@[simp]
theorem indHomCoindIso_hom_hom_toLinearMap (X : Rep.{max u v' w} k G)
    (Y : Rep.{max u v' w} k H) :
    (indHomCoindIso φ X Y).hom.hom.toLinearMap =
      (indHomCoindLEquiv φ X.ρ Y.ρ).toLinearMap :=
  (rfl)

/-- The forward direction of {name}`MonoidHom.indHomCoindIso` on vectors. -/
@[simp]
theorem indHomCoindIso_hom_hom_apply (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H)
    (F : IndV φ X.ρ →ₗ[k] Y) :
    (indHomCoindIso φ X Y).hom.hom F = indHomCoindLEquiv φ X.ρ Y.ρ F :=
  (rfl)

/-- The inverse of {name}`MonoidHom.indHomCoindIso` on vectors. -/
@[simp]
theorem indHomCoindIso_inv_hom_apply (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H)
    (f : coindV φ (linHom X.ρ (Y.ρ.comp φ))) :
    (indHomCoindIso φ X Y).inv.hom f = (indHomCoindLEquiv φ X.ρ Y.ρ).symm f :=
  (rfl)

/-- The morphism
$`\operatorname{Res}_{\varphi} \operatorname{Hom}(\operatorname{Ind}_{\varphi} X, Y) \longrightarrow \operatorname{Hom}(X, \operatorname{Res}_{\varphi} Y)`
of representations of {lean}`G` that sends $`F` to $`x \mapsto F([\![1 \otimes x]\!])`. -/
noncomputable def indHomEval (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H) :
    Rep.res φ ((Rep.ihom (Rep.ind φ X)).obj Y) ⟶ (Rep.ihom X).obj (Rep.res φ Y) :=
  (Rep.resCoindHomEquiv.{max u w, u, v, v'} φ _ _).symm (indHomCoindIso φ X Y).hom

/-- The value of {name}`MonoidHom.indHomEval`. -/
@[simp]
theorem indHomEval_hom_apply (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H)
    (F : IndV φ X.ρ →ₗ[k] Y) (x : X) :
    DFunLike.coe (F := X →ₗ[k] Y) ((indHomEval φ X Y).hom F) x = F (IndV.mk φ X.ρ 1 x) :=
  calc DFunLike.coe (F := X →ₗ[k] Y) ((indHomEval φ X Y).hom F) x
    _ = (indHomCoindLEquiv φ X.ρ Y.ρ F).val 1 x :=
      congrArg (fun ℓ : X →ₗ[k] Y ↦ ℓ x)
        (Rep.resCoindHomEquiv_symm_hom_apply.{u, v, v', max u w} φ _ _ (indHomCoindIso φ X Y).hom F)
    _ = F (IndV.mk φ X.ρ 1 x) := by simp

/-- The adjunct of {name}`MonoidHom.indHomEval` for restriction and coinduction is
{name}`MonoidHom.indHomCoindIso`. -/
theorem resCoindToHom_indHomEval (X : Rep.{max u v' w} k G) (Y : Rep.{max u v' w} k H) :
    Rep.resCoindToHom.{u, v, v', max u w} φ _ _ (indHomEval φ X Y) = (indHomCoindIso φ X Y).hom :=
  (Rep.resCoindHomEquiv.{max u w, u, v, v'} φ _ _).apply_symm_apply _

end Rep

end MonoidHom
