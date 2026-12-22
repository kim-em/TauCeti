/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Topology.Homology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# Forgetting the scalars of a topological module

A topological module over a topological ring $`R` is in particular a topological abelian group, that
is a topological $`\mathbb{Z}`-module for the canonical action of $`\mathbb{Z}`, and a continuous
$`R`-linear map is a continuous $`\mathbb{Z}`-linear map. This file packages that observation as the
functor {forward}`TopModuleCat.restrictScalarsInt`, from topological $`R`-modules to topological
$`\mathbb{Z}`-modules, and proves that it preserves homology: the kernel of a continuous linear map
and the cokernel with its quotient topology do not see the scalars, so the functor preserves
kernels and cokernels, hence homology.

The target ring is $`\mathbb{Z}` and not an arbitrary ring $`S` with a ring homomorphism from $`S`
to $`R`: only for $`\mathbb{Z}` does every topological $`R`-module carry a _canonical_ $`S`-module
structure, the one every statement about topological abelian groups already uses, and restricting
scalars along {name}`Int.castRingHom` of $`R` would produce the structure {name}`Module.compHom`,
which agrees with the canonical one only propositionally. The application is continuous cohomology:
Mathlib's $`\operatorname{continuousCohomology}(n, X)` for $`X : \operatorname{TopRep}(R, G)` is the
homology of a complex of topological $`R`-modules, and forgetting the scalars identifies it with the
cohomology of the underlying topological representation over $`\mathbb{Z}`, on which the explicit
low-degree descriptions are stated.

## Main definitions

* {forward}`TopModuleCat.restrictScalarsInt`: the functor forgetting the scalars, with its instances
  {name}`Additive` and {name (full := CategoryTheory.Functor.PreservesHomology)}`PreservesHomology`.
* {forward}`TopModuleCat.restrictScalarsInt.kerEquiv`,
  {forward}`TopModuleCat.restrictScalarsInt.cokerEquiv`: the kernel and the cokernel of a continuous
  linear map, computed after forgetting the scalars, are the kernel and the cokernel computed
  before.

## Main results

* {forward}`TopModuleCat.restrictScalarsInt.preservesHomology`: forgetting the scalars preserves
  homology, so that {name}`CategoryTheory.ShortComplex.mapHomologyIso` identifies the homology
  computed after forgetting the scalars with the underlying topological abelian group of the
  homology.
-/

public section

open CategoryTheory Limits

namespace TopModuleCat

universe v u

variable {R : Type u} [Ring R] [TopologicalSpace R]

/-! ### The functor -/

/-- Forgetting the scalars of a topological {lean}`R`-module: the underlying topological abelian
group, as a topological $`\mathbb{Z}`-module for the canonical action of $`\mathbb{Z}`, with a
continuous {lean}`R`-linear map read as a continuous $`\mathbb{Z}`-linear map. The body is exposed
because a consumer must see that the underlying type of the image of $`M` under this functor is
that of $`M` before it can name its elements. -/
@[expose] def restrictScalarsInt : TopModuleCat.{v} R ⥤ TopModuleCat.{v} ℤ where
  obj M := of ℤ M
  map f := ofHom (f.hom.restrictScalars ℤ)

/-- The object underlying {lean}`M` after forgetting the scalars is {lean}`M` as a topological
$`\mathbb{Z}`-module. -/
@[simp]
theorem restrictScalarsInt_obj (M : TopModuleCat.{v} R) : restrictScalarsInt.obj M = of ℤ M :=
  (rfl)

/-- Forgetting the scalars of a morphism restricts its scalars to $`\mathbb{Z}`. -/
theorem restrictScalarsInt_map_hom {M N : TopModuleCat.{v} R} (f : M ⟶ N) :
    (restrictScalarsInt.map f).hom = f.hom.restrictScalars ℤ :=
  (rfl)

/-- Forgetting the scalars does not change the underlying function of a morphism. -/
@[simp]
theorem restrictScalarsInt_map_apply {M N : TopModuleCat.{v} R} (f : M ⟶ N) (x : M) :
    restrictScalarsInt.map f x = f x :=
  (rfl)

instance : restrictScalarsInt.{v} (R := R).Additive where
  map_add := (rfl)

namespace restrictScalarsInt

variable {M N : TopModuleCat.{v} R} (f : M ⟶ N)

/-! ### Kernels -/

/-- The kernel of {lean}`f`, computed after forgetting the scalars, is the kernel of {lean}`f`
computed before, as a topological $`\mathbb{Z}`-module. -/
def kerEquiv : ker (restrictScalarsInt.map f) ≃L[ℤ] restrictScalarsInt.obj (ker f) where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- {name}`kerEquiv` is the identity on the underlying elements. -/
@[simp]
theorem coe_kerEquiv_apply (x : ker (restrictScalarsInt.map f)) :
    (kerEquiv f x).val = x.val :=
  (rfl)

/-- The kernel of {lean}`f`, computed after forgetting the scalars, is the kernel of {lean}`f`
computed before, as an isomorphism in {lean}`TopModuleCat ℤ`. -/
noncomputable def kerIso : ker (restrictScalarsInt.map f) ≅ restrictScalarsInt.obj (ker f) :=
  ofIso (kerEquiv f)

/-- {name}`kerIso` is compatible with the inclusions of the kernels. -/
@[reassoc (attr := simp)]
theorem kerIso_hom_comp_map_kerι :
    (kerIso f).hom ≫ restrictScalarsInt.map (kerι f) = kerι (restrictScalarsInt.map f) := by
  ext x
  rfl

instance preservesKernel : PreservesLimit (parallelPair f 0) restrictScalarsInt.{v} :=
  preservesLimit_of_preserves_limit_cone (isLimitKer f) <|
    (isLimitMapConeForkEquiv' restrictScalarsInt (kerι_comp f)).symm <|
      IsLimit.ofIsoLimit (isLimitKer (restrictScalarsInt.map f))
        (Fork.ext (kerIso f) (kerIso_hom_comp_map_kerι f))

/-! ### Cokernels -/

/-- The cokernel of {lean}`f`, computed after forgetting the scalars, is the cokernel of {lean}`f`
computed before, as a topological $`\mathbb{Z}`-module. Both carry the quotient topology of
{lean}`N`. -/
noncomputable def cokerEquiv :
    coker (restrictScalarsInt.map f) ≃L[ℤ] restrictScalarsInt.obj (coker f) :=
  { Submodule.Quotient.restrictScalarsEquiv ℤ (LinearMap.range (f.hom : M →ₗ[R] N)) with
    continuous_toFun := (Submodule.isQuotientMap_mkQ _).continuous_iff.2 continuous_quot_mk
    continuous_invFun := (Submodule.isQuotientMap_mkQ _).continuous_iff.2 continuous_quot_mk }

/-- {name}`cokerEquiv` sends the class of {lean}`x` to the class of {lean}`x`. -/
@[simp]
theorem cokerEquiv_mk (x : N) :
    cokerEquiv f (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  (rfl)

/-- The cokernel of {lean}`f`, computed after forgetting the scalars, is the cokernel of {lean}`f`
computed before, as an isomorphism in {lean}`TopModuleCat ℤ`. -/
noncomputable def cokerIso : coker (restrictScalarsInt.map f) ≅ restrictScalarsInt.obj (coker f) :=
  ofIso (cokerEquiv f)

/-- {name}`cokerIso` is compatible with the projections onto the cokernels. -/
@[reassoc (attr := simp)]
theorem cokerπ_comp_cokerIso_hom :
    cokerπ (restrictScalarsInt.map f) ≫ (cokerIso f).hom = restrictScalarsInt.map (cokerπ f) := by
  ext x
  rfl

instance preservesCokernel : PreservesColimit (parallelPair f 0) restrictScalarsInt.{v} :=
  preservesColimit_of_preserves_colimit_cocone (isColimitCoker f) <|
    (isColimitMapCoconeCoforkEquiv' restrictScalarsInt (comp_cokerπ f)).symm <|
      IsColimit.ofIsoColimit (isColimitCoker (restrictScalarsInt.map f))
        (Cofork.ext (cokerIso f) (cokerπ_comp_cokerIso_hom f))

instance preservesHomology : restrictScalarsInt.{v} (R := R).PreservesHomology where

end restrictScalarsInt

end TopModuleCat
