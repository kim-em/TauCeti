/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars of right modules over noncommutative rings, as a functor

For a ring homomorphism $`f` from $`R` to $`S` of possibly noncommutative rings, extension of
scalars of right modules $`P \mapsto P \otimes_R S` ({name}`TauCeti.RightBalancedExtension`) is an
additive functor $`\operatorname{ModuleCat}(R^{mop}) \to \operatorname{ModuleCat}(S^{mop})`, right
modules being encoded as left modules over the opposite ring. It is naturally isomorphic to the
left-module extension of scalars along $`f^{mop}`, a ring homomorphism from $`R^{mop}` to
$`S^{mop}`, by $`p \otimes s \mapsto s^{mop} \otimes p`. Transporting the adjunction of
{name}`TauCeti.BalancedExtension.adjunction` along this isomorphism makes it left adjoint to
Mathlib's restriction of scalars along $`f^{mop}`, with unit $`p \mapsto p \otimes 1` and counit
$`n \otimes s \mapsto n \cdot s`.

## Main definitions

* {forward}`TauCeti.RightBalancedExtension.functor` $`f`: the functor
  $`\operatorname{ModuleCat}(R^{mop}) \to \operatorname{ModuleCat}(S^{mop})`.
* {forward}`TauCeti.RightBalancedExtension.balancedExtensionFunctorIso` $`f`: its identification
  with {name}`TauCeti.BalancedExtension.functor` applied to {name}`RingHom.op` $`f`.
* {forward}`TauCeti.RightBalancedExtension.adjunction` $`f`: extension of scalars of right modules
  is left adjoint to restriction of scalars along $`f^{mop}`.

## Main results

* {forward}`TauCeti.RightBalancedExtension.adjunction_unit_app_apply`: the unit is
  $`p \mapsto p \otimes 1`.
* {forward}`TauCeti.RightBalancedExtension.adjunction_counit_app_tmul`: the counit is
  $`n \otimes s \mapsto n \cdot s`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter I, §2, pp. 7–8, and Chapter II, §2.8, p. 13.
-/

public section

namespace TauCeti.RightBalancedExtension

open CategoryTheory MulOpposite

universe u₁ u₂ v

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)

/-- Extension of scalars $`P \mapsto P \otimes_R S` of right modules along a ring homomorphism
{lean}`f : R →+* S`, as a functor {lean}`ModuleCat Rᵐᵒᵖ ⥤ ModuleCat Sᵐᵒᵖ`. -/
-- Exposed so that elements of `(functor f).obj P` can be written as tensors in `P ⊗_R S`.
@[expose]
noncomputable def functor : ModuleCat.{v} Rᵐᵒᵖ ⥤ ModuleCat.{max v u₂} Sᵐᵒᵖ where
  obj P := ModuleCat.of Sᵐᵒᵖ (RightBalancedExtension f P)
  map g := ModuleCat.ofHom (map f g.hom)
  map_id _ := ModuleCat.hom_ext map_id
  map_comp g g' := ModuleCat.hom_ext (map_comp g.hom g'.hom)

@[simp]
theorem functor_obj (P : ModuleCat.{v} Rᵐᵒᵖ) :
    (functor f).obj P = ModuleCat.of Sᵐᵒᵖ (RightBalancedExtension f P) := (rfl)

@[simp]
theorem functor_map_hom {P P' : ModuleCat.{v} Rᵐᵒᵖ} (g : P ⟶ P') :
    ((functor f).map g).hom = map f g.hom := (rfl)

instance : (functor.{u₁, u₂, v} f).Additive where
  map_add {_ _ g g'} := ModuleCat.hom_ext (map_add g.hom g'.hom)

/-- Extension of scalars of right modules along {lean}`f` is extension of scalars of left modules
along $`f^{mop}`, by $`p \otimes s \mapsto s^{mop} \otimes p` (the inverse of
{name}`TauCeti.RightBalancedExtension.opEquiv`). -/
noncomputable def balancedExtensionFunctorIso :
    functor.{u₁, u₂, v} f ≅ BalancedExtension.functor.{u₁, u₂, v} (RingHom.op f) :=
  NatIso.ofComponents (fun P ↦ (opEquiv f P).symm.toModuleIso) fun g ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ opEquiv_symm_map g.hom x)

@[simp]
theorem balancedExtensionFunctorIso_hom_app_tmul (P : ModuleCat.{v} Rᵐᵒᵖ) (p : P) (s : S) :
    (balancedExtensionFunctorIso f).hom.app P (tmul f p s) =
      BalancedExtension.tmul (RingHom.op f) (op s) p :=
  opEquiv_symm_tmul p s

@[simp]
theorem balancedExtensionFunctorIso_inv_app_tmul (P : ModuleCat.{v} Rᵐᵒᵖ) (s : Sᵐᵒᵖ) (p : P) :
    (balancedExtensionFunctorIso f).inv.app P (BalancedExtension.tmul (RingHom.op f) s p) =
      tmul f p s.unop :=
  opEquiv_tmul s p

/-- *The universal property of extension of scalars of right modules*, as an adjunction:
extension of scalars along {lean}`f` is left adjoint to restriction of scalars along $`f^{mop}`. -/
noncomputable def adjunction :
    functor.{u₁, u₂, max v u₂} f ⊣ ModuleCat.restrictScalars.{max v u₂} (RingHom.op f) :=
  (BalancedExtension.adjunction (RingHom.op f)).ofNatIsoLeft (balancedExtensionFunctorIso f).symm

@[simp]
theorem adjunction_homEquiv_apply {M : ModuleCat.{max v u₂} Rᵐᵒᵖ}
    {N : ModuleCat.{max v u₂} Sᵐᵒᵖ} (φ : (functor f).obj M ⟶ N) (m : M) :
    (adjunction f).homEquiv M N φ m = φ (tmul f m 1) := by
  rw [adjunction, Adjunction.homEquiv_ofNatIsoLeft_apply,
    BalancedExtension.adjunction_homEquiv_apply, Iso.symm_hom]
  exact (ConcreteCategory.comp_apply _ _ _).trans
    (congrArg φ ((balancedExtensionFunctorIso_inv_app_tmul f M 1 m).trans (by rw [unop_one])))

@[simp]
theorem adjunction_homEquiv_symm_apply_tmul {M : ModuleCat.{max v u₂} Rᵐᵒᵖ}
    {N : ModuleCat.{max v u₂} Sᵐᵒᵖ} (ψ : M ⟶ (ModuleCat.restrictScalars (RingHom.op f)).obj N)
    (m : M) (s : S) :
    ((adjunction f).homEquiv M N).symm ψ (tmul f m s) = op s • (show N from ψ m) := by
  rw [adjunction, Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Iso.symm_inv]
  exact (ConcreteCategory.comp_apply _ _ _).trans
    ((congrArg _ (balancedExtensionFunctorIso_hom_app_tmul f M m s)).trans
      (BalancedExtension.adjunction_homEquiv_symm_apply_tmul (RingHom.op f) ψ (op s) m))

/-- The unit of the adjunction is $`m \mapsto m \otimes 1`. Not {attr}`@[simp]`: its left-hand side
mentions the composite functor, which {tactic}`simp` unfolds. -/
theorem adjunction_unit_app_apply (M : ModuleCat.{max v u₂} Rᵐᵒᵖ) (m : M) :
    (adjunction f).unit.app M m = tmul f m 1 := by
  have h := adjunction_homEquiv_apply f (𝟙 ((functor f).obj M)) m
  rw [Adjunction.homEquiv_id] at h
  exact h.trans (ModuleCat.id_apply _ _)

/-- The counit of the adjunction is $`n \otimes s \mapsto n \cdot s`. Not {attr}`@[simp]`: its
left-hand side mentions the composite functor, which {tactic}`simp` unfolds. The carrier of
$`\operatorname{restrictScalars}(f^{mop}, N)` is {lean}`N` itself, but only $`R^{mop}` acts on it,
so {lean}`n` is read back in {lean}`N` to apply the action of $`S^{mop}`. -/
theorem adjunction_counit_app_tmul (N : ModuleCat.{max v u₂} Sᵐᵒᵖ)
    (n : (ModuleCat.restrictScalars (RingHom.op f)).obj N) (s : S) :
    (adjunction f).counit.app N (tmul f n s) = op s • (show N from n) := by
  have h := adjunction_homEquiv_symm_apply_tmul f (𝟙 ((ModuleCat.restrictScalars _).obj N)) n s
  rwa [Adjunction.homEquiv_symm_id, ModuleCat.id_apply] at h

end TauCeti.RightBalancedExtension
