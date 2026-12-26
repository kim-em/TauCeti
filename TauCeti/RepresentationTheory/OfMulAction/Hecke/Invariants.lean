/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Level
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants as Hecke modules, and their left adjoint

Let $`U` be a subgroup of a group $`G` (in practice a compact open subgroup of a locally profinite
group) whose double cosets are finite unions of left cosets ({name}`TauCeti.FiniteStabilizerOrbits`
for $`G` acting on $`G / U`), and let $`A` be a commutative ring. The $`U`-invariants $`V^U` of a
representation $`V` of $`G` are a right module over the Hecke algebra
$`H(G, U; A) = \operatorname{End}_G(A[G / U])`, through the identification
$`V^U = \operatorname{Hom}_G(A[G / U], V)` and precomposition
({name}`TauCeti.HeckeAlgebraLevel.rightAction`). This file makes this a functor
$`\operatorname{Rep}(A, G) \to \operatorname{ModuleCat}(H(G, U; A)^{\mathrm{op}})`, which after
restricting scalars to $`A` is the functor of $`U`-invariants.

It is a right adjoint. Its left adjoint sends a right $`H(G, U; A)`-module $`M` to the balanced
tensor product $`M \otimes_{H(G, U; A)} A[G / U]`, on which $`G` acts through $`A[G / U]`: the
quotient of $`M \otimes_A A[G / U]` by the relations $`(m h) \otimes x = m \otimes (h x)`. A
$`G`-map $`M \otimes_{H(G, U; A)} A[G / U] \to V` is determined by the $`U`-invariant vectors
$`f(m \otimes [U])`, where $`[U]` is the basis vector of the coset $`U`, and these depend
$`H(G, U; A)`-linearly on $`m`. This is the tensor-hom adjunction for the
$`(G, H(G, U; A))`-bimodule $`A[G / U]`: through $`V^U = \operatorname{Hom}_G(A[G / U], V)` the
invariants functor is $`\operatorname{Hom}_G(A[G / U], \cdot)`.

## Main definitions

* {forward}`TauCeti.HeckeAlgebraLevel.invariantsFunctor` applied to $`A` and $`U`: the functor
  $`V \mapsto V^U` from representations of $`G` to right $`H(G, U; A)`-modules. Through
  $`V^U = \operatorname{Hom}_G(A[G / U], V)` it is Mathlib's
  {name}`CategoryTheory.preadditiveCoyonedaObj` of $`A[G / U]`, read through
  $`H(G, U; A) \simeq \operatorname{End}_G(A[G / U])`; here the module is $`V^U` itself.
* {forward}`TauCeti.HeckeAlgebraLevel.invariantsFunctorCompRestrictScalarsIso` applied to $`A` and
  $`U`: after restricting scalars to $`A`, it is the functor of $`U`-invariants.
* {forward}`TauCeti.HeckeAlgebraLevel.tensorRep` applied to $`A`, $`U` and $`M`: the representation
  of $`G` on $`M \otimes_{H(G, U; A)} A[G / U]`, functorial in $`M`
  ({forward}`TauCeti.HeckeAlgebraLevel.tensorRepMap`).
* {forward}`TauCeti.HeckeAlgebraLevel.tensorRepHomEquiv`: its universal property, $`G`-maps
  $`M \otimes_{H(G, U; A)} A[G / U] \to V` are $`H(G, U; A)`-linear maps $`M \to V^U`.
* {forward}`TauCeti.HeckeAlgebraLevel.tensorRepUnit` applied to $`A`, $`U` and $`M`: the
  $`H(G, U; A)`-linear map $`M \to (M \otimes_{H(G, U; A)} A[G / U])^U`, $`m \mapsto m \otimes [U]`;
  the vectors $`m \otimes [U]` generate $`M \otimes_{H(G, U; A)} A[G / U]`
  ({forward}`TauCeti.HeckeAlgebraLevel.eq_top_of_forall_tmul_single_one_mem`).
* {forward}`TauCeti.HeckeAlgebraLevel.tensorFunctor` applied to $`A` and $`U`: the functor
  $`M \mapsto M \otimes_{H(G, U; A)} A[G / U]`, the $`A`-module structure of $`M` being restriction
  of scalars ({name}`ModuleCat.moduleOfAlgebra`).
* {forward}`TauCeti.HeckeAlgebraLevel.tensorAdjunction` applied to $`A` and $`U`:
  {forward}`TauCeti.HeckeAlgebraLevel.tensorFunctor` applied to $`A` and $`U` is left adjoint to
  {forward}`TauCeti.HeckeAlgebraLevel.invariantsFunctor` applied to $`A` and $`U`, with unit
  $`m \mapsto m \otimes [U]`
  ({forward}`TauCeti.HeckeAlgebraLevel.tensorAdjunction_unit_app_hom_apply`) and counit
  $`v \otimes x \mapsto \varphi_v(x)`
  ({forward}`TauCeti.HeckeAlgebraLevel.tensorAdjunction_counit_app_hom_tmul`).

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §4.2, Lemma 7, p. 19.
* C. J. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.3, pp. 38–39.
-/

public section
noncomputable section

open CategoryTheory MulOpposite Representation

universe u v w

namespace TauCeti

namespace HeckeAlgebraLevel

section Functor

variable (A : Type u) [CommRing A] {G : Type v} [Group G] (U : Subgroup G)
  [FiniteStabilizerOrbits G (G ⧸ U)]

/-- The functor $`V \mapsto V^U` from representations of {lean}`G` to right $`H(G, U; A)`-modules,
the right action being {name}`rightAction` (precomposition through
$`V^U = \operatorname{Hom}_G(A[G / U], V)`). Morphisms act by restriction. -/
@[expose] def invariantsFunctor : Rep.{w} A G ⥤ ModuleCat.{w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ where
  obj V := ModuleCat.of _ (invariants (V.ρ.comp U.subtype))
  map f := ModuleCat.ofHom (invariantsMap U f.hom)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (by simp))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext (by simp))

variable {A U}

/-- The object {lean}`(invariantsFunctor A U).obj V` is $`V^U` with the right action of
$`H(G, U; A)`. -/
theorem invariantsFunctor_obj (V : Rep.{w} A G) :
    (invariantsFunctor A U).obj V = ModuleCat.of _ (invariants (V.ρ.comp U.subtype)) :=
  (rfl)

/-- The map induced by {lean}`invariantsFunctor A U` is $`\operatorname{invariantsMap}(U)`, the
restriction of the underlying map of representations to {lean}`U`-invariants. -/
@[simp]
theorem invariantsFunctor_map_hom {V W : Rep.{w} A G} (f : V ⟶ W) :
    ((invariantsFunctor A U).map f).hom = invariantsMap U f.hom :=
  (rfl)

variable (A U)

/-- *Restricting scalars to {lean}`A` recovers the invariants.* After restricting the scalars of the
right $`H(G, U; A)`-module $`V^U` along $`A \to H(G, U; A)^{\mathrm{op}}`, the functor
{lean}`invariantsFunctor A U` is the functor of {lean}`U`-invariants: restriction to {lean}`U`
followed by {name}`Rep.invariantsFunctor`. -/
def invariantsFunctorCompRestrictScalarsIso :
    (invariantsFunctor A U : Rep.{w} A G ⥤ _) ⋙
        ModuleCat.restrictScalars (algebraMap A (HeckeAlgebraLevel G U A)ᵐᵒᵖ) ≅
      Rep.resFunctor U.subtype ⋙ Rep.invariantsFunctor A U :=
  NatIso.ofComponents (fun (V : Rep.{w} A G) ↦ LinearEquiv.toModuleIso
    ({ toFun := fun v ↦ v
       invFun := fun v ↦ v
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun c v ↦ by
         -- After restricting scalars, `c` acts on `V^U` as `algebraMap A _ c` does through
         -- `rightAction`: this is the definition of `ModuleCat.restrictScalars` and `smul_def`.
         exact (LinearMap.congr_fun ((rightAction V.ρ).commutes c) v).trans
           (Module.algebraMap_end_apply A A (invariants (V.ρ.comp U.subtype)) c v)
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } :
      (ModuleCat.restrictScalars (algebraMap A (HeckeAlgebraLevel G U A)ᵐᵒᵖ)).obj
          ((invariantsFunctor A U).obj V) ≃ₗ[A]
        (Rep.invariantsFunctor A U).obj ((Rep.resFunctor U.subtype).obj V)))
    fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ Subtype.ext
      (coe_invariantsMap_apply f.hom v))

end Functor

section Tensor

variable (A : Type u) [CommRing A] {G : Type v} [Group G] (U : Subgroup G)
  [FiniteStabilizerOrbits G (G ⧸ U)] (M : Type*) [AddCommGroup M] [Module A M]
  [Module (HeckeAlgebraLevel G U A)ᵐᵒᵖ M]

/-- The representation of {lean}`G` on the balanced tensor product
$`M \otimes_{H(G, U; A)} A[G / U]` of a right $`H(G, U; A)`-module {lean}`M` with the permutation
module $`A[G / U]`, acting on the second factor. -/
def tensorRep : Representation A G
    (BalancedTensorProduct A (HeckeAlgebraLevel G U A) M (MonoidAlgebra A (G ⧸ U))) where
  toFun g := BalancedTensorProduct.map LinearMap.id (ofMulAction A G (G ⧸ U) g)
    (fun _ _ ↦ rfl) fun h x ↦ PermutationHecke.ofMulAction_smul_comm g h x
  map_one' := BalancedTensorProduct.hom_ext fun m x ↦ by simp
  map_mul' g₁ g₂ := BalancedTensorProduct.hom_ext fun m x ↦ by simp

variable {A U M}

/-- {lean}`G` acts on $`M \otimes_{H(G, U; A)} A[G / U]` through the second factor. -/
@[simp]
theorem tensorRep_tmul (g : G) (m : M) (x : MonoidAlgebra A (G ⧸ U)) :
    tensorRep A U M g (BalancedTensorProduct.tmul A _ m x) =
      BalancedTensorProduct.tmul A _ m (ofMulAction A G (G ⧸ U) g x) := by
  simp [tensorRep]

variable (U) in
/-- The intertwining map $`A[G / U] \to M \otimes_{H(G, U; A)} A[G / U]`, $`x \mapsto m \otimes x`.
-/
def tmulIntertwiningMap (m : M) :
    (ofMulAction A G (G ⧸ U)).IntertwiningMap (tensorRep A U M) where
  toLinearMap := BalancedTensorProduct.mk A (HeckeAlgebraLevel G U A) m
  isIntertwining' _ := LinearMap.ext fun _ ↦ by simp

/-- {lean}`tmulIntertwiningMap (A := A) U m` sends {lean}`x` to $`m \otimes x`. -/
@[simp]
theorem tmulIntertwiningMap_apply (m : M) (x : MonoidAlgebra A (G ⧸ U)) :
    tmulIntertwiningMap U m x = BalancedTensorProduct.tmul A _ m x := by
  simp [tmulIntertwiningMap]

variable (A U M) in
/-- The pure tensors span $`M \otimes_{H(G, U; A)} A[G / U]`: the ranges of the maps
{name}`tmulIntertwiningMap` applied to $`U` and $`m` together span it. -/
theorem iSup_range_tmulIntertwiningMap :
    ⨆ m : M, LinearMap.range (tmulIntertwiningMap (A := A) U m).toLinearMap = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro z -
  induction z using BalancedTensorProduct.induction_on with
  | ht m x => exact Submodule.mem_iSup_of_mem m ⟨x, tmulIntertwiningMap_apply m x⟩
  | ha x y hx hy => exact Submodule.add_mem _ hx hy

variable (U) in
/-- *$`M \otimes_{H(G, U; A)} A[G / U]` is generated by the vectors $`m \otimes [U]`*, where $`[U]`
is the basis vector of the coset {lean}`U`: a subrepresentation containing all of them is
everything, since $`m \otimes (g U) = g (m \otimes [U])`. -/
theorem eq_top_of_forall_tmul_single_one_mem {T : Subrepresentation (tensorRep A U M)}
    (hT : ∀ m : M,
      BalancedTensorProduct.tmul A _ m (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1) ∈ T) :
    T = ⊤ := by
  suffices h : ∀ z, z ∈ T from eq_top_iff.2 fun z _ ↦ h z
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ht m x =>
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
      rw [BalancedTensorProduct.tmul_zero]
      exact T.toSubmodule.zero_mem
    | add x y hx hy =>
      rw [BalancedTensorProduct.tmul_add]
      exact T.toSubmodule.add_mem hx hy
    | single t c =>
      induction t using QuotientGroup.induction_on with | H g => ?_
      have : BalancedTensorProduct.tmul A _ m (MonoidAlgebra.single (g : G ⧸ U) c) =
          c • tensorRep A U M g
            (BalancedTensorProduct.tmul A _ m (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1)) := by
        simp [← BalancedTensorProduct.tmul_smul, MonoidAlgebra.smul_single]
      rw [this]
      exact T.toSubmodule.smul_mem c (T.apply_mem_toSubmodule g (hT m))
  | ha x y hx hy => exact T.toSubmodule.add_mem hx hy

section Map

variable [IsScalarTower A (HeckeAlgebraLevel G U A)ᵐᵒᵖ M] {N : Type*} [AddCommGroup N] [Module A N]
  [Module (HeckeAlgebraLevel G U A)ᵐᵒᵖ N] [IsScalarTower A (HeckeAlgebraLevel G U A)ᵐᵒᵖ N]

variable (U) in
/-- The intertwining map $`M \otimes_{H(G, U; A)} A[G / U] \to N \otimes_{H(G, U; A)} A[G / U]`,
$`m \otimes x \mapsto \varphi m \otimes x`, induced by an $`H(G, U; A)`-linear map
$`\varphi : M \to N`. -/
def tensorRepMap (φ : M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] N) :
    (tensorRep A U M).IntertwiningMap (tensorRep A U N) where
  toLinearMap := BalancedTensorProduct.map (φ.restrictScalars A) LinearMap.id
    (fun h m ↦ by rw [LinearMap.coe_restrictScalars]; exact φ.map_smul (op h) m) fun _ _ ↦ rfl
  isIntertwining' _ := BalancedTensorProduct.hom_ext fun _ _ ↦ by simp

/-- {lean}`tensorRepMap U φ` sends $`m \otimes x` to $`\varphi m \otimes x`. -/
@[simp]
theorem tensorRepMap_tmul (φ : M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] N) (m : M)
    (x : MonoidAlgebra A (G ⧸ U)) :
    tensorRepMap U φ (BalancedTensorProduct.tmul A _ m x) =
      BalancedTensorProduct.tmul A _ (φ m) x := by
  simp [tensorRepMap]

end Map

section UniversalProperty

variable [IsScalarTower A (HeckeAlgebraLevel G U A)ᵐᵒᵖ M] {V : Type*} [AddCommGroup V] [Module A V]
  (ρ : Representation A G V)

/-- The map $`M \otimes_{H(G, U; A)} A[G / U] \to V` attached to an $`H(G, U; A)`-linear map
$`\psi : M \to V^U`, sending $`m \otimes x` to $`\varphi_{\psi m}(x)`, where
$`\varphi_v : A[G / U] \to V` is the intertwining map sending the coset $`g U` to $`\rho g v`. -/
private def tensorRepLift
    (ψ : M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] invariants (ρ.comp U.subtype)) :
    (tensorRep A U M).IntertwiningMap ρ where
  toLinearMap := BalancedTensorProduct.lift
    { toFun m := ((ρ.ofMulActionQuotientMapEquiv U).symm (ψ m)).toLinearMap
      map_add' m₁ m₂ := by simp
      map_smul' c m := by simp [ψ.map_smul_of_tower] }
    fun h m x ↦ by
      simp [smul_def, ofMulActionQuotientMapEquiv_symm_rightAction_apply,
        PermutationHecke.smul_def]
  isIntertwining' g := BalancedTensorProduct.hom_ext fun m x ↦ by
    simp [IntertwiningMap.isIntertwining]

private theorem tensorRepLift_tmul
    (ψ : M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] invariants (ρ.comp U.subtype)) (m : M)
    (x : MonoidAlgebra A (G ⧸ U)) :
    tensorRepLift ρ ψ (BalancedTensorProduct.tmul A _ m x) =
      (ρ.ofMulActionQuotientMapEquiv U).symm (ψ m) x := by
  simp [tensorRepLift]

/-- *The universal property of $`M \otimes_{H(G, U; A)} A[G / U]`.* Intertwining maps
$`f : M \otimes_{H(G, U; A)} A[G / U] \to V` correspond to $`H(G, U; A)`-linear maps $`M \to V^U`,
$`f` going to $`m \mapsto f(m \otimes [U])`, where $`[U]` is the basis vector of the coset
{lean}`U`. -/
def tensorRepHomEquiv : (tensorRep A U M).IntertwiningMap ρ ≃
    (M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] invariants (ρ.comp U.subtype)) where
  toFun f :=
    { toFun m := ρ.ofMulActionQuotientMapEquiv U (f.comp (tmulIntertwiningMap U m))
      map_add' m₁ m₂ := Subtype.ext <| by
        simp [IntertwiningMap.comp_apply, BalancedTensorProduct.add_tmul]
      map_smul' h m := by
        induction h using MulOpposite.rec' with | h h => ?_
        refine (ρ.ofMulActionQuotientMapEquiv U).symm.injective ?_
        refine IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
        simp [smul_def, ofMulActionQuotientMapEquiv_symm_rightAction_apply,
          PermutationHecke.smul_def, BalancedTensorProduct.balance] }
  invFun := tensorRepLift ρ
  left_inv f := IntertwiningMap.ext <| BalancedTensorProduct.hom_ext fun m x ↦ by
    simp [tensorRepLift_tmul, IntertwiningMap.comp_apply]
  right_inv ψ := LinearMap.ext fun m ↦ Subtype.ext <| by
    simp [IntertwiningMap.comp_apply, tensorRepLift_tmul]

/-- {lean}`tensorRepHomEquiv ρ f` sends {lean}`m` to $`f(m \otimes [U])`. -/
@[simp]
theorem coe_tensorRepHomEquiv_apply (f : (tensorRep A U M).IntertwiningMap ρ) (m : M) :
    (tensorRepHomEquiv ρ f m : V) =
      f (BalancedTensorProduct.tmul A _ m (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1)) := by
  simp [tensorRepHomEquiv, IntertwiningMap.comp_apply]

/-- The intertwining map attached to $`\psi : M \to V^U` sends $`m \otimes x` to
$`\varphi_{\psi m}(x)`, where $`\varphi_v : A[G / U] \to V` is the intertwining map sending the
coset $`g U` to $`\rho g v`. -/
@[simp]
theorem tensorRepHomEquiv_symm_apply_tmul
    (ψ : M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] invariants (ρ.comp U.subtype)) (m : M)
    (x : MonoidAlgebra A (G ⧸ U)) :
    (tensorRepHomEquiv ρ).symm ψ (BalancedTensorProduct.tmul A _ m x) =
      (ρ.ofMulActionQuotientMapEquiv U).symm (ψ m) x :=
  tensorRepLift_tmul ρ ψ m x

/-- *Naturality in {lean}`V`*: composing with an intertwining map $`g : V \to W` corresponds to
composing with the map $`\operatorname{invariantsMap}(U, g) : V^U \to W^U`. -/
theorem tensorRepHomEquiv_comp {W : Type*} [AddCommGroup W] [Module A W]
    {σ : Representation A G W} (g : ρ.IntertwiningMap σ) (f : (tensorRep A U M).IntertwiningMap ρ) :
    tensorRepHomEquiv σ (g.comp f) = invariantsMap U g ∘ₗ tensorRepHomEquiv ρ f :=
  LinearMap.ext fun m ↦ Subtype.ext <| by simp [IntertwiningMap.comp_apply]

/-- *Naturality in {lean}`M`*: precomposing with an $`H(G, U; A)`-linear map $`\varphi : N \to M`
corresponds to precomposing with {lean}`tensorRepMap U φ`. -/
theorem tensorRepHomEquiv_symm_comp {N : Type*} [AddCommGroup N] [Module A N]
    [Module (HeckeAlgebraLevel G U A)ᵐᵒᵖ N] [IsScalarTower A (HeckeAlgebraLevel G U A)ᵐᵒᵖ N]
    (ψ : M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] invariants (ρ.comp U.subtype))
    (φ : N →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] M) :
    (tensorRepHomEquiv ρ).symm (ψ ∘ₗ φ) = ((tensorRepHomEquiv ρ).symm ψ).comp (tensorRepMap U φ) :=
  IntertwiningMap.ext <| BalancedTensorProduct.hom_ext fun n x ↦ by simp

variable (A U M) in
/-- The $`H(G, U; A)`-linear map $`M \to (M \otimes_{H(G, U; A)} A[G / U])^U`,
$`m \mapsto m \otimes [U]`: the unit of the adjunction between
$`M \mapsto M \otimes_{H(G, U; A)} A[G / U]` and the invariants of {lean}`U`. -/
def tensorRepUnit :
    M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ] invariants ((tensorRep A U M).comp U.subtype) :=
  tensorRepHomEquiv (tensorRep A U M) (IntertwiningMap.id _)

/-- {lean}`tensorRepUnit A U M` sends {lean}`m` to $`m \otimes [U]`. -/
@[simp]
theorem coe_tensorRepUnit_apply (m : M) :
    (tensorRepUnit A U M m :
        BalancedTensorProduct A (HeckeAlgebraLevel G U A) M (MonoidAlgebra A (G ⧸ U))) =
      BalancedTensorProduct.tmul A _ m (MonoidAlgebra.single ((1 : G) : G ⧸ U) 1) := by
  simp [tensorRepUnit]

end UniversalProperty

end Tensor

section Adjunction

variable (A : Type u) [CommRing A] {G : Type v} [Group G] (U : Subgroup G)
  [FiniteStabilizerOrbits G (G ⧸ U)]

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

/-- The functor $`M \mapsto M \otimes_{H(G, U; A)} A[G / U]` from right $`H(G, U; A)`-modules to
representations of {lean}`G`, the {lean}`A`-module structure of $`M` being the restriction of
scalars along $`A \to H(G, U; A)^{\mathrm{op}}` ({name}`ModuleCat.moduleOfAlgebra`). Morphisms act
on the first factor. -/
@[expose] def tensorFunctor :
    ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ ⥤ Rep.{max u v w} A G where
  obj M := Rep.of (tensorRep A U M)
  map f := Rep.ofHom (tensorRepMap U f.hom)
  map_id _ := Rep.hom_ext (IntertwiningMap.ext (BalancedTensorProduct.hom_ext fun _ _ ↦ by simp))
  map_comp _ _ :=
    Rep.hom_ext (IntertwiningMap.ext (BalancedTensorProduct.hom_ext fun _ _ ↦ by simp))

/-- The object {lean}`(tensorFunctor A U).obj M` is the representation {lean}`tensorRep A U M`. -/
theorem tensorFunctor_obj (M : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ) :
    (tensorFunctor A U).obj M = Rep.of (tensorRep A U M) :=
  (rfl)

/-- {lean}`tensorFunctor A U` acts on morphisms by {name}`tensorRepMap`,
$`m \otimes x \mapsto f m \otimes x`. -/
@[simp]
theorem tensorFunctor_map_hom {M N : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ}
    (f : M ⟶ N) : ((tensorFunctor A U).map f).hom = tensorRepMap U f.hom :=
  (rfl)

/-- *$`M \mapsto M \otimes_{H(G, U; A)} A[G / U]` is left adjoint to $`V \mapsto V^U`*, from right
$`H(G, U; A)`-modules to representations of {lean}`G`: the hom-set bijection is
{name}`tensorRepHomEquiv`, sending a {lean}`G`-map $`f` to $`m \mapsto f(m \otimes [U])`. -/
def tensorAdjunction :
    tensorFunctor A U ⊣ (invariantsFunctor A U : Rep.{max u v w} A G ⥤ _) :=
  Adjunction.mkOfHomEquiv
    { homEquiv M V := Rep.homEquiv.trans ((tensorRepHomEquiv V.ρ).trans
        (ModuleCat.homEquiv (M := M) (N := (invariantsFunctor A U).obj V)).symm)
      homEquiv_naturality_left_symm f g := Rep.hom_ext (tensorRepHomEquiv_symm_comp _ g.hom f.hom)
      homEquiv_naturality_right f g := ModuleCat.hom_ext (tensorRepHomEquiv_comp _ g.hom f.hom) }

/-- The hom-set bijection of {lean}`tensorAdjunction A U` is {name}`tensorRepHomEquiv`: it sends a
{lean}`G`-map {lean}`f` to $`m \mapsto f(m \otimes [U])`. -/
@[simp]
theorem tensorAdjunction_homEquiv_apply_hom
    {M : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ} {V : Rep.{max u v w} A G}
    (f : (tensorFunctor A U).obj M ⟶ V) :
    ((tensorAdjunction A U).homEquiv M V f).hom = tensorRepHomEquiv V.ρ f.hom := by
  rw [tensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  -- `Rep.homEquiv` is `Rep.Hom.hom` and the inverse of `ModuleCat.homEquiv` is `ModuleCat.ofHom`.
  rfl

/-- The inverse hom-set bijection of {lean}`tensorAdjunction A U` is the inverse of
{name}`tensorRepHomEquiv`. -/
@[simp]
theorem tensorAdjunction_homEquiv_symm_apply_hom
    {M : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ} {V : Rep.{max u v w} A G}
    (ψ : M ⟶ (invariantsFunctor A U).obj V) :
    (((tensorAdjunction A U).homEquiv M V).symm ψ).hom = (tensorRepHomEquiv V.ρ).symm ψ.hom := by
  rw [tensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  -- The inverse of `Rep.homEquiv` is `Rep.ofHom` and `ModuleCat.homEquiv` is `ModuleCat.Hom.hom`.
  rfl

/-- The unit of {lean}`tensorAdjunction A U` sends {lean}`m` to the {lean}`U`-invariant vector
$`m \otimes [U]`, where $`[U]` is the basis vector of the coset {lean}`U`. -/
@[simp]
theorem tensorAdjunction_unit_app_hom_apply (M : ModuleCat.{max u v w} (HeckeAlgebraLevel G U A)ᵐᵒᵖ)
    (m : M) :
    Subtype.val (p := (· ∈ invariants (((tensorFunctor A U).obj M).ρ.comp U.subtype)))
        (DFunLike.coe (F := M →ₗ[(HeckeAlgebraLevel G U A)ᵐᵒᵖ]
          (invariantsFunctor A U).obj ((tensorFunctor A U).obj M))
          ((tensorAdjunction A U).unit.app M).hom m) =
      BalancedTensorProduct.tmul A (HeckeAlgebraLevel G U A) m
        (MonoidAlgebra.single ((1 : G) : G ⧸ U) (1 : A)) := by
  rw [← Adjunction.homEquiv_id]
  exact (congrArg Subtype.val (LinearMap.congr_fun
    (tensorAdjunction_homEquiv_apply_hom A U (𝟙 _)) m)).trans (coe_tensorRepHomEquiv_apply _ _ _)

/-- The counit of {lean}`tensorAdjunction A U` sends $`v \otimes x` to $`\varphi_v(x)`, where
$`\varphi_v : A[G / U] \to V` is the intertwining map sending the coset $`g U` to $`\rho g v`. Not a
simp lemma: {tactic}`simp` rewrites the composite functors in the type of the left-hand side, after
which it no longer applies. -/
theorem tensorAdjunction_counit_app_hom_tmul (V : Rep.{max u v w} A G)
    (v : (invariantsFunctor A U).obj V) (x : MonoidAlgebra A (G ⧸ U)) :
    ((tensorAdjunction A U).counit.app V).hom (BalancedTensorProduct.tmul A _ v x) =
      (V.ρ.ofMulActionQuotientMapEquiv U).symm v x := by
  rw [← Adjunction.homEquiv_symm_id]
  exact (DFunLike.congr_fun (tensorAdjunction_homEquiv_symm_apply_hom A U (𝟙 _)) _).trans
    (tensorRepHomEquiv_symm_apply_tmul _ _ _ _)

end Adjunction

end HeckeAlgebraLevel

end TauCeti
