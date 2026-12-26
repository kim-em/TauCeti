/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.RepresentationTheory.Smooth.Category
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of smooth representations

Let $`\varphi` from $`H` to $`G` be a continuous homomorphism of topological groups. Restricting a
representation of $`G` along $`\varphi` keeps its module and lets $`h : H` act by $`\varphi h`. The
stabilizer of a vector for the restricted action is the preimage under $`\varphi` of its stabilizer
for $`G`, so it is open when $`G` acts smoothly ({name}`Representation.IsSmooth.comp`). Hence
Mathlib's restriction functor {name}`Rep.resFunctor` along $`\varphi` restricts to a functor
{forward}`TauCeti.SmoothRep.resFunctor` from {name}`TauCeti.SmoothRep` over $`A` of $`G` to that of
$`H`, which leaves underlying modules and linear maps unchanged.

Along an isomorphism of topological groups $`\varphi` from $`H` to $`G`, restriction along
$`\varphi` and along $`\varphi^{-1}` are mutually inverse, so the categories
{name}`TauCeti.SmoothRep` over $`A` of $`G` and of $`H` are equivalent
({forward}`TauCeti.SmoothRep.resEquiv`). For $`H = G^{mop}` a smooth representation of $`H` is a
smooth right representation of $`G`, so an anti-automorphism of $`G`, such as matrix transpose on a
general linear group, converts smooth left representations into smooth right ones.

## Main definitions

* {forward}`TauCeti.SmoothRep.resFunctor`: restriction a functor from smooth representations of
  $`G` to smooth representations of $`H` along a continuous homomorphism $`\varphi` from $`H` to
  $`G`.
* {forward}`TauCeti.SmoothRep.resEquiv`: the equivalence between {name}`TauCeti.SmoothRep` over
  $`A` of $`G` and of $`H` given by restriction along an isomorphism of topological groups
  $`\varphi` from $`H` to $`G`; its inverse is restriction along $`\varphi^{-1}`.
* {forward}`TauCeti.SmoothRep.resFunctorCompIso`: restriction in two steps is restriction along the
  composite homomorphism.

## Main results

* {forward}`TauCeti.SmoothRep.resFunctor_comp_ι`: restriction commutes with the inclusion into
  {name}`Rep`.
* {forward}`TauCeti.SmoothRep.resFunctor_obj_obj`, {forward}`TauCeti.SmoothRep.resFunctor_map_hom`:
  on objects and morphisms, restriction is Mathlib's {name}`Rep.res` and {name}`Rep.resMap`.
* {forward}`TauCeti.SmoothRep.resFunctor_obj_obj_ρ_apply`: in the restriction, $`h` acts by
  $`\varphi h`.
-/

@[expose] public section

open CategoryTheory Representation

universe w u v₁ v₂

namespace TauCeti

namespace SmoothRep

variable (A : Type u) [Semiring A] {G : Type v₁} {H : Type v₂} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

/-- *Restriction of smooth representations* along a continuous homomorphism {lean}`φ : H →ₜ* G`: the
representation of {lean}`G` on $`V` becomes the representation $`h \mapsto \rho(\varphi(h))` of
{lean}`H` on the same module, and an intertwining map is kept as it is. The result is smooth because
stabilizers pull back to open subgroups along the continuous {lean}`φ`. -/
def resFunctor (φ : H →ₜ* G) : SmoothRep.{w} A G ⥤ SmoothRep.{w} A H :=
  ObjectProperty.lift _ (ι A G ⋙ Rep.resFunctor (φ : H →* G))
    fun V ↦ IsSmooth.comp (ρ := V.obj.ρ) φ.continuous

variable {A}

/-- The representation underlying a restriction is Mathlib's {name}`Rep.res`. -/
@[simp]
theorem resFunctor_obj_obj (φ : H →ₜ* G) (V : SmoothRep.{w} A G) :
    ((resFunctor A φ).obj V).obj = Rep.res (φ : H →* G) V.obj :=
  rfl

/-- In the restriction along {lean}`φ`, the element {lean}`h` acts by {lean}`φ h`. Not a simp lemma,
since {name}`resFunctor_obj_obj` and {name}`Rep.res_obj_ρ` already simplify the left side; it is the
rewrite to use for the action of a restriction. -/
theorem resFunctor_obj_obj_ρ_apply (φ : H →ₜ* G) (V : SmoothRep.{w} A G) (h : H) :
    ((resFunctor A φ).obj V).obj.ρ h = V.obj.ρ (φ h) :=
  Rep.coe_res_obj_ρ' (φ : H →* G) V.obj h

/-- The intertwining map underlying a restricted morphism is Mathlib's {name}`Rep.resMap`: the same
linear map. -/
@[simp]
theorem resFunctor_map_hom (φ : H →ₜ* G) {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    ((resFunctor A φ).map f).hom = Rep.resMap (φ : H →* G) f.hom :=
  rfl

variable (A) in
/-- Restricting smooth representations and then forgetting smoothness is restriction in {name}`Rep`.
-/
theorem resFunctor_comp_ι (φ : H →ₜ* G) :
    resFunctor.{w} A φ ⋙ ι A H = ι A G ⋙ Rep.resFunctor (φ : H →* G) :=
  rfl

variable (A) in
/-- *Restriction along an isomorphism of topological groups is an equivalence.* For
{lean}`φ : H ≃ₜ* G`, restriction along {lean}`φ` is an equivalence
{lean}`SmoothRep A G ≌ SmoothRep A H` whose inverse is restriction along {lean}`φ.symm`. The unit
and counit are identities on the underlying modules. -/
@[simps! functor inverse]
def resEquiv (φ : H ≃ₜ* G) : SmoothRep.{w} A G ≌ SmoothRep.{w} A H where
  functor := resFunctor A φ.toContinuousMonoidHom
  inverse := resFunctor A φ.symm.toContinuousMonoidHom
  -- The components are identities of the underlying modules, and restriction keeps linear maps,
  -- so naturality and the triangle identity hold by definition.
  unitIso := NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun g ↦ by
      -- Both sides act on the same module `V`, by `ρ g` and by `ρ (φ (φ.symm g))`.
      ext v
      exact congr(V.obj.ρ $((φ.apply_symm_apply g).symm) v))
    fun _ ↦ rfl
  counitIso := NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun h ↦ by
      -- Both sides act on the same module `V`, by `ρ (φ.symm (φ h))` and by `ρ h`.
      ext v
      exact congr(V.obj.ρ $(φ.symm_apply_apply h) v))
    fun _ ↦ rfl
  functor_unitIso_comp _ := rfl

/-- The unit of {name}`resEquiv` is the identity on the underlying module. -/
theorem resEquiv_unitIso_hom_app_hom_hom_apply (φ : H ≃ₜ* G) (V : SmoothRep.{w} A G)
    (v : V.obj.V) : ((resEquiv A φ).unitIso.hom.app V).hom.hom v = v :=
  rfl

/-- The inverse of the unit of {name}`resEquiv` is the identity on the underlying module. -/
theorem resEquiv_unitIso_inv_app_hom_hom_apply (φ : H ≃ₜ* G) (V : SmoothRep.{w} A G)
    (v : V.obj.V) : ((resEquiv A φ).unitIso.inv.app V).hom.hom v = v :=
  rfl

/-- The counit of {name}`resEquiv` is the identity on the underlying module. -/
theorem resEquiv_counitIso_hom_app_hom_hom_apply (φ : H ≃ₜ* G) (V : SmoothRep.{w} A H)
    (v : V.obj.V) : ((resEquiv A φ).counitIso.hom.app V).hom.hom v = v :=
  rfl

variable (A) {K : Type*} [Group K] [TopologicalSpace K]

/-- *Restriction in two steps.* Restriction along {lean}`φ : H →ₜ* G` followed by restriction along
{lean}`ψ : K →ₜ* H` is restriction along {lean}`φ.comp ψ`. The components are identities of the
underlying modules. -/
def resFunctorCompIso (φ : H →ₜ* G) (ψ : K →ₜ* H) :
    resFunctor.{w} A φ ⋙ resFunctor.{w} A ψ ≅ resFunctor.{w} A (φ.comp ψ) :=
  NatIso.ofComponents
    (fun V ↦ mkIso (LinearEquiv.refl A V.obj.V) fun k ↦ by
      -- Both sides act on the same module `V`, by `ρ (φ (ψ k))`.
      ext v
      rfl)
    fun _ ↦ rfl

/-- The isomorphism {name}`resFunctorCompIso` is the identity on the underlying module. -/
theorem resFunctorCompIso_hom_app_hom_hom_apply (φ : H →ₜ* G) (ψ : K →ₜ* H)
    (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorCompIso A φ ψ).hom.app V).hom.hom v = v :=
  rfl

/-- The inverse of {name}`resFunctorCompIso` is the identity on the underlying module. -/
theorem resFunctorCompIso_inv_app_hom_hom_apply (φ : H →ₜ* G) (ψ : K →ₜ* H)
    (V : SmoothRep.{w} A G) (v : V.obj.V) :
    ((resFunctorCompIso A φ ψ).inv.app V).hom.hom v = v :=
  rfl

end SmoothRep

end TauCeti
