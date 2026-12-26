/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import TauCeti.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.Algebra.Module.LinearMap.CompHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of a tensor product, and injectivity of base-change maps

If the $`R`-linear map $`f : M \to N` and the $`R`-linear map $`g : M' \to N'` exhibit the
$`S`-modules $`N` and $`N'` as base changes of $`M` and $`M'` along $`R \to S`, then
$`m \otimes m' \mapsto f m \otimes g m'` exhibits $`N \otimes_{S} N'` as the base change of
$`M \otimes_{R} M'`. On the concrete models this is Mathlib's
{name}`TensorProduct.AlgebraTensorModule.distribBaseChange`,
$`S \otimes_{R} (M \otimes_{R} M') \simeq (S \otimes_{R} M) \otimes_{S} (S \otimes_{R} M')`; the
statement here is its form for the abstract {name}`IsBaseChange` interface, alongside Mathlib's
{name}`IsBaseChange.prodMap` for products. Mathlib's {name}`isBaseChange_tensorProduct_map` is the
analogous statement when only one factor is base changed and the tensor product stays over the base
ring.

If the $`R`-linear map $`f : M \to N` exhibits $`N` as the base change of $`M` along $`R \to S`,
then the $`S`-linear map from $`S \otimes_{R} M` to $`N` it induces, Mathlib's
{name}`LinearMap.liftBaseChange`, is bijective: it is the equivalence {name}`IsBaseChange.equiv`
({forward}`IsBaseChange.equiv_toLinearMap`). Conversely, this bijectivity characterizes base
changes. Given one base change the $`R`-linear map $`f : M \to N` of $`M`, an $`S`-linear map
$`\varphi : N \to N'` compatible with the $`R`-linear map $`g : M \to N'` is bijective if and only
if $`g` is also a base change of $`M`. Whenever {name}`LinearMap.liftBaseChange` applied to $`f` and
$`S` is injective, $`f` itself is injective if and only if the scalar-unit map
$`m \mapsto 1 \otimes m` is injective. For a bijective $`R`-linear map $`f : M \to N` into an
$`S`-module, $`f` is a base-change map if and only if the $`R`- and $`S`-actions satisfy
{name}`TensorProduct.CompatibleSMul` for $`R`, $`S`, $`S`, $`N`, which holds in particular whenever
{name}`algebraMap` from $`R` to $`S` is surjective.

Base change of linear maps is compatible with the induced maps from $`S \otimes_{R} M` to $`N`: a
commutative square of $`R`-linear maps gives a commutative square of the induced $`S`-linear maps.
The map induced on a finite product is injective if and only if each factor induces an injective
map.

For any localization $`K = S^{-1}R`, the map from $`K \otimes_{R} M` to $`V` induced by the
$`R`-linear map $`f : M \to V` is injective if and only if elements with the same image under $`f`
are identified by some $`s \in S`; in particular, extension preserves injectivity of $`f` without
requiring its image to span $`V`.

The image of a base change map spans its target over the extended scalars, and for any $`R'`-module
$`P` the tensors $`p \otimes f m` generate $`P \otimes_{R'} M'` additively. For any linear map $`f`,
a restriction $`P \to Q` of $`f` to submodules is a base change exactly when
$`R' \otimes_{R} P \to R' \otimes_{R} M` is injective, the comparison $`R' \otimes_{R} M \to M'` is
injective on the extension of $`P` and $`f(P)` spans $`Q`.

Power annihilation of a universal multiplication kernel descends to membership in extended ideals
after changing the intermediate base, using {name}`Algebra.TensorProduct.baseChangeTensorEquiv` from
{module}`TauCeti.LinearAlgebra.TensorProduct.ScalarExtension`.

## Main results

* {forward}`Module.Basis.isBaseChange_of_map_basis`: a map carrying a basis to a basis over extended
  scalars is a base-change map.
* {forward}`Module.Basis.isPushout_of_algebraMap_eq`: compatible bases identify an algebra as the
  scalar extension of an under-semiring model.
* {forward}`IsBaseChange.tensorProduct`: a tensor product of base changes is a base change of the
  tensor product.
* {forward}`IsBaseChange.equiv_toLinearMap`: the underlying $`S`-linear map of
  {name}`IsBaseChange.equiv` for hf is {name}`LinearMap.liftBaseChange` applied to $`f` and $`S`.
* {forward}`IsBaseChange.liftBaseChange_bijective`,
  {forward}`IsBaseChange.liftBaseChange_injective`: the map from $`S \otimes_{R} M` to $`N` induced
  by a base change is bijective, in particular injective.
* {forward}`IsBaseChange.iff_liftBaseChange_bijective`: conversely, bijectivity of the induced map
  characterizes base changes.
* {forward}`IsBaseChange.bijective_iff_of_comp_eq`: a compatible $`S`-linear map out of a base
  change is bijective if and only if its composite with the base-change map is also a base change.
* {forward}`LinearMap.injective_iff_tensorProduct_mk_injective`: when
  {name}`LinearMap.liftBaseChange` applied to $`f` and $`S` is injective, $`f` is injective if and
  only if the scalar-unit map $`M \to S \otimes_{R} M` is injective.
* {forward}`IsBaseChange.iff_compatibleSMul_of_bijective`: a bijective $`R`-linear map to an
  $`S`-module is a base-change map if and only if {name}`TensorProduct.CompatibleSMul` for $`R`,
  $`S`, $`S`, $`N` holds.
* {forward}`IsBaseChange.of_surjective_algebraMap`: along a surjective {name}`algebraMap` from $`R`
  to $`S`, every bijective $`R`-linear map to an $`S`-module is a base-change map.
* {forward}`LinearMap.liftBaseChange_comp_baseChange`: naturality of the induced map
  $`S \otimes_{R} M \to N`.
* {forward}`LinearMap.liftBaseChange_pi_injective_iff`: injectivity of the induced map on finite
  products.
* {forward}`LinearMap.liftBaseChange_injective_iff_of_isLocalization`,
  {forward}`LinearMap.liftBaseChange_injective`: characterization of injectivity of
  {name}`LinearMap.liftBaseChange` applied to $`f` and $`K` for a localization $`K = S^{-1}R`, and
  in particular preservation of injectivity without a full-span hypothesis.
* {forward}`IsBaseChange.span_range_eq_top`: the image of a base change map spans its target over
  $`R'`.
* {forward}`IsBaseChange.span_image_eq_map_baseChange`: the span of the image of a submodule under a
  base change map is its extension of scalars.
* {forward}`IsBaseChange.restrict_iff_injective_and_injOn_and_eq_span`: the two injectivity
  conditions and the span condition characterizing a restriction that is a base change.
* {forward}`IsBaseChange.cancelBaseChange`: for a base change $`f : M \to M'` along $`R \to R'`, a
  semiring $`B` over $`R` and $`R'`, and a $`B`-module $`P`, the $`B`-linear isomorphism
  from $`P \otimes_{R'} M'` to $`P \otimes_{R} M` sending $`p \otimes f m` to $`p \otimes m`.
* {forward}`IsBaseChange.cancelBaseChange_tensorProduct_isBaseChange`: cancelling the canonical map
  $`m \mapsto 1 \otimes m` gives Mathlib's
  {name}`TensorProduct.AlgebraTensorModule.cancelBaseChange`.
* {forward}`IsBaseChange.cancelBaseChange_ofEquiv`: cancelling a linear equivalence over unchanged
  scalars tensors its inverse with the identity on $`P`.
* {forward}`IsBaseChange.cancelBaseChange_self`: over $`R'` itself, cancelling $`f` is the unit
  isomorphism $`R' \otimes_{R'} M' \simeq M'` followed by the inverse of {name}`IsBaseChange.equiv`
  for hf.
* {forward}`IsBaseChange.map_cancelBaseChange_baseChange_span`: cancelling $`f` carries the
  extension to an $`R'`-algebra $`C` of the span of $`f(P)` onto the extension of $`P` to $`C`.
* {forward}`IsBaseChange.cancelBaseChange_trans_cancelBaseChange`: cancelling two successive base
  changes is cancelling the composite base change.
* {forward}`IsBaseChange.restrictScalars_of_isPushout`: along a pushout $`S' = S \otimes_{R} R'`, a
  base change from $`S` to $`S'` is also a base change from $`R` to $`R'`.
* {forward}`IsBaseChange.tensorEquivOfIsPushout`,
  {forward}`IsBaseChange.tensorEquivOfIsPushout_tmul`: along a pushout $`S' = S \otimes_{R} R'`, for
  base changes $`f : X \to X'` from $`S` and $`g : Y \to Y'` from $`R'` to $`S'`, the isomorphism
  $`X' \otimes_{S'} Y' \simeq X \otimes_{R} Y` sending $`f x \otimes g y` to $`x \otimes y`.
* {forward}`IsBaseChange.tensorProduct_induction`: induction on $`P \otimes_{R'} M'` over the
  tensors $`p \otimes f m` for any $`R'`-module $`P`.
* {forward}`IsBaseChange.cancelBaseChange_lTensor`:
  {forward (full := IsBaseChange.cancelBaseChange)}`cancelBaseChange` is natural in maps between
  base changes.
* {forward}`IsBaseChange.restrictScalars_cancelBaseChange`: for an additive group $`P`,
  {forward (full := IsBaseChange.cancelBaseChange)}`cancelBaseChange` restricted to $`R'`-linearity
  is Mathlib's {name}`IsBaseChange.tensorEquiv`.
* {forward}`IsBaseChange.liftₛₗ`, {forward}`IsBaseChange.liftₛₗ_apply`,
  {forward}`IsBaseChange.eq_liftₛₗ_iff`: extending a $`\gamma`-semilinear map along a base change
  {name}`IsBaseChange` over $`R'` for $`h` to a $`\gamma'`-semilinear map characterized by its
  values on the image of $`h`.
-/

public section

open scoped TensorProduct

section Basis

/-- A linear map carrying a basis to a basis over the extended scalars is a base-change map. -/
theorem Module.Basis.isBaseChange_of_map_basis
    {A S M N ι : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] [Module S N]
    [IsScalarTower A S N] (c : Basis ι A M) (b : Basis ι S N) (f : M →ₗ[A] N)
    (h : ∀ i, f (c i) = b i) : IsBaseChange S f := by
  have he : (Finsupp.linearCombination A b).comp c.repr.toLinearMap = f := by
    apply c.ext
    intro i
    simp [h]
  have hbase := (IsBaseChange.of_basis A b).comp_equiv c.repr (Finsupp.linearCombination A b)
  rwa [he] at hbase

/-- Compatible bases identify an algebra as the scalar extension of an under-semiring model. -/
theorem Module.Basis.isPushout_of_algebraMap_eq
    {A S C B ι : Type*} [CommSemiring A] [CommSemiring S] [CommSemiring C]
    [CommSemiring B] [Algebra A S] [Algebra A C] [Algebra S B] [Algebra C B]
    [Algebra A B] [IsScalarTower A S B] [IsScalarTower A C B]
    (c : Basis ι A C) (b : Basis ι S B)
    (h : ∀ i, algebraMap C B (c i) = b i) : Algebra.IsPushout A S C B :=
  ⟨c.isBaseChange_of_map_basis b (IsScalarTower.toAlgHom A C B).toLinearMap h⟩

end Basis

section Basic

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- *Base change commutes with tensor products.* If {lean}`f` and {lean}`g` exhibit {lean}`N` and
{lean}`N'` as base changes of {lean}`M` and {lean}`M'` along $`R \to S`, then
$`m \otimes m' \mapsto f m \otimes g m'` exhibits $`N \otimes_{S} N'` as the base change of
$`M \otimes_{R} M'`. -/
theorem IsBaseChange.tensorProduct {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
    {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} (hf : IsBaseChange S f) (hg : IsBaseChange S g) :
    IsBaseChange S (TensorProduct.mapOfCompatibleSMul S R R N N' ∘ₗ TensorProduct.map f g) := by
  refine IsBaseChange.of_equiv
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R S M M').trans
      (TensorProduct.congr hf.equiv hg.equiv)) fun x ↦ ?_
  induction x with
  | tmul m m' => simp [IsBaseChange.equiv_tmul]
  | add x y hx hy => simp_all [TensorProduct.tmul_add]

/-- The equivalence {lean}`hf.equiv : S ⊗[R] M ≃ₗ[S] N` of a base change {lean}`f` is the induced
{lean}`S`-linear map {lean}`f.liftBaseChange S`, as in Mathlib's
{name}`IsTensorProduct.equiv_toLinearMap`. -/
@[simp]
theorem IsBaseChange.equiv_toLinearMap {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    hf.equiv.toLinearMap = f.liftBaseChange S := by
  ext
  simp [IsBaseChange.equiv_tmul]

/-- If {lean}`f` exhibits {lean}`N` as the base change of {lean}`M` along $`R \to S`, then the
induced {lean}`S`-linear map {lean}`f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is bijective, since it is
the equivalence {lean}`hf.equiv`. -/
theorem IsBaseChange.liftBaseChange_bijective {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Function.Bijective (f.liftBaseChange S) := by
  rw [← hf.equiv_toLinearMap]
  exact hf.equiv.bijective

/-- A linear map {lean}`f` exhibits {lean}`N` as the base change of {lean}`M` along $`R \to S`
exactly when the induced {lean}`S`-linear map {lean}`f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is
bijective. -/
theorem IsBaseChange.iff_liftBaseChange_bijective {f : M →ₗ[R] N} :
    IsBaseChange S f ↔ Function.Bijective (f.liftBaseChange S) :=
  ⟨IsBaseChange.liftBaseChange_bijective, fun h ↦
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h) fun x ↦ by simp⟩

/-- *Comparison of two base changes.* If {lean}`f : M →ₗ[R] N` exhibits {lean}`N` as the base change
of {lean}`M` along $`R \to S`, then an {lean}`S`-linear map {lean}`φ : N →ₗ[S] N'` with
$`\varphi \circ f = g` is bijective if and only if {lean}`g` also exhibits {lean}`N'` as the base
change of {lean}`M` along $`R \to S`. -/
theorem IsBaseChange.bijective_iff_of_comp_eq {N' : Type*} [AddCommMonoid N'] [Module R N']
    [Module S N'] [IsScalarTower R S N'] {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    {g : M →ₗ[R] N'} (φ : N →ₗ[S] N') (h : ∀ m, φ (f m) = g m) :
    Function.Bijective φ ↔ IsBaseChange S g := by
  have hcomp : φ.restrictScalars R ∘ₗ f = g := LinearMap.ext h
  rw [IsBaseChange.iff_liftBaseChange_bijective, ← hcomp, ← LinearMap.comp_liftBaseChange,
    LinearMap.coe_comp, Function.Bijective.of_comp_iff _ hf.liftBaseChange_bijective]

/-- If {lean}`f` exhibits {lean}`N` as the base change of {lean}`M` along $`R \to S`, then the
induced {lean}`S`-linear map {lean}`f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is injective, since it is
the equivalence {lean}`hf.equiv`. -/
theorem IsBaseChange.liftBaseChange_injective {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Function.Injective (f.liftBaseChange S) :=
  hf.liftBaseChange_bijective.1

/-- When the induced map {lean}`f.liftBaseChange S : S ⊗[R] M →ₗ[S] N` is injective (for instance,
when {lean}`IsBaseChange S f`), {lean}`f` is injective if and only if the scalar-unit map
$`m \mapsto 1 \otimes m` is injective. -/
theorem LinearMap.injective_iff_tensorProduct_mk_injective {f : M →ₗ[R] N}
    (hf : Function.Injective (f.liftBaseChange S)) :
    Function.Injective f ↔ Function.Injective (TensorProduct.mk R S M 1) := by
  have h : ⇑(f.liftBaseChange S) ∘ ⇑(TensorProduct.mk R S M 1) = ⇑f :=
    funext (f.liftBaseChange_one_tmul S)
  rw [← h, hf.of_comp_iff]

/-- A bijective {lean}`R`-linear map {lean}`f : M →ₗ[R] N` into an {lean}`S`-module exhibits
{lean}`N` as the base change of {lean}`M` to {lean}`S` if and only if the {lean}`R`- and
{lean}`S`-actions satisfy {lean}`TensorProduct.CompatibleSMul R S S N` (for instance, when
{lean}`algebraMap R S` is surjective or {lean}`S` is a localization of {lean}`R`). -/
theorem IsBaseChange.iff_compatibleSMul_of_bijective {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    IsBaseChange S f ↔ TensorProduct.CompatibleSMul R S S N := by
  -- Transport along `f` reduces the base-change question to the identity on `N`.
  rw [IsBaseChange.iff_of_equiv_comm (f' := LinearMap.id) (LinearEquiv.ofBijective f hf)
    (LinearEquiv.refl S N) (by ext; simp)]
  refine ⟨fun h ↦ ⟨fun s s' n ↦ h.equiv.injective ?_⟩, fun _ ↦
    IsBaseChange.of_equiv (TensorProduct.lidOfCompatibleSMul R S N)
      fun n ↦ by simp [TensorProduct.lidOfCompatibleSMul_tmul]⟩
  simp only [h.equiv_tmul, LinearMap.id_apply, smul_eq_mul, mul_smul, smul_comm s s']

/-- *Base change along a surjection.* If {lean}`algebraMap R S` is surjective, every bijective
{lean}`R`-linear map $`f : M \to N` to an {lean}`S`-module exhibits {lean}`N` as the base change of
{lean}`M` to {lean}`S`. -/
theorem IsBaseChange.of_surjective_algebraMap (hS : Function.Surjective (algebraMap R S))
    {f : M →ₗ[R] N} (hf : Function.Bijective f) : IsBaseChange S f :=
  (IsBaseChange.iff_compatibleSMul_of_bijective hf).mpr
    (TensorProduct.CompatibleSMul.of_algebraMap_surjective S N hS)

end Basic

section LiftBaseChange

variable {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- The base change of {lean}`f` followed by the map induced by {lean}`h₂` is the map induced by
{lean}`h₁` followed by {lean}`f'`, whenever $`h_2 \circ f = f' \circ h_1`. -/
theorem LinearMap.liftBaseChange_comp_baseChange {M₁ M₂ N₁ N₂ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R M₁] [Module R M₂] [Module R N₁] [Module R N₂]
    [Module S N₁] [Module S N₂] [IsScalarTower R S N₁] [IsScalarTower R S N₂]
    {h₁ : M₁ →ₗ[R] N₁} {h₂ : M₂ →ₗ[R] N₂} {f : M₁ →ₗ[R] M₂} {f' : N₁ →ₗ[S] N₂}
    (comm : h₂.comp f = (f'.restrictScalars R).comp h₁) :
    (h₂.liftBaseChange S).comp (f.baseChange S) = f'.comp (h₁.liftBaseChange S) := by
  rw [← liftBaseChange_comp, comm, ← comp_liftBaseChange]

/-- The map {lean}`S ⊗[R] (∀ i, M i) → ∀ i, N i` induced by a finite product of maps
$`f i : M i \to N i` is injective if and only if each $`S \otimes_{R} M i \to N i` is. -/
theorem LinearMap.liftBaseChange_pi_injective_iff {ι : Type*} [Finite ι] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (M i)]
    [∀ i, Module R (N i)] [∀ i, Module S (N i)] [∀ i, IsScalarTower R S (N i)]
    (f : ∀ i, M i →ₗ[R] N i) :
    Function.Injective ((LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i).liftBaseChange S) ↔
      ∀ i, Function.Injective ((f i).liftBaseChange S) := by
  classical
  cases nonempty_fintype ι
  have h : (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i).liftBaseChange S =
      (LinearMap.pi fun i ↦ (f i).liftBaseChange S ∘ₗ LinearMap.proj i) ∘ₗ
        (TensorProduct.piRight R S S M).toLinearMap := by
    ext x i
    simp
  rw [h, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.Injective.of_comp_iff' _ (TensorProduct.piRight R S S M).bijective]
  exact Pi.map_injective

end LiftBaseChange

section Localization

variable {R K M V : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- For a localization $`K = S^{-1}R`, the map {lean}`K ⊗[R] M →ₗ[K] V` induced by
{lean}`f : M →ₗ[R] V` is injective if and only if every pair of elements with the same image under
{lean}`f` is identified by some $`s \in S`. -/
theorem LinearMap.liftBaseChange_injective_iff_of_isLocalization (f : M →ₗ[R] V) (S : Submonoid R)
    [IsLocalization S K] :
    Function.Injective (f.liftBaseChange K) ↔
      ∀ x y, f x = f y → ∃ s : S, s • x = s • y := by
  refine ⟨fun hf x y h ↦ ?_, fun hf ↦ ?_⟩
  · exact (IsLocalizedModule.eq_iff_exists S (TensorProduct.mk R K M 1)).mp
      (hf (by simpa using h))
  · refine IsLocalizedModule.injective_of_map_eq S (TensorProduct.mk R K M 1)
      (g := (f.liftBaseChange K).restrictScalars R) fun h ↦ ?_
    exact (IsLocalizedModule.eq_iff_exists S (TensorProduct.mk R K M 1)).mpr
      (hf _ _ (by simpa using h))

/-- For a localization $`K = S^{-1}R`, extension of an injective {lean}`R`-linear map into a
{lean}`K`-module remains injective. Neither freeness, finite generation nor a full-span hypothesis
is needed. -/
theorem LinearMap.liftBaseChange_injective (f : M →ₗ[R] V) (S : Submonoid R)
    [IsLocalization S K] (hf : Function.Injective f) : Function.Injective (f.liftBaseChange K) :=
  (f.liftBaseChange_injective_iff_of_isLocalization S).mpr fun _ _ h ↦ ⟨1, by simp [hf h]⟩

end Localization

namespace IsBaseChange

section Span

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M'] {f : M →ₗ[R] M'}

/-- The image of a base change map {lean}`f : M →ₗ[R] M'` spans {lean}`M'` over the extended scalars
{lean}`R'`. -/
theorem span_range_eq_top (hf : IsBaseChange R' f) :
    Submodule.span R' (Set.range f) = ⊤ := by
  rw [← LinearMap.coe_range, ← LinearMap.range_liftBaseChange, LinearMap.range_eq_top]
  exact hf.liftBaseChange_bijective.2

/-- For a base change $`f : M \to M'` along $`R \to R'`, the {lean}`R'`-span of the image of an
{lean}`R`-submodule {lean}`P` of {lean}`M` is the image of its extension of scalars $`R' \otimes P`
under the identification $`R' \otimes_{R} M \simeq M'`. -/
theorem span_image_eq_map_baseChange (hf : IsBaseChange R' f) (P : Submodule R M) :
    Submodule.span R' (f '' P) = (P.baseChange R').map hf.equiv.toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  congr 1
  exact Set.image_congr fun m _ ↦ by simp

/-- A restriction $`g : P \to Q` of {lean}`f` is a base change exactly when tensoring preserves the
inclusion of {lean}`P` into {lean}`M`, the induced comparison $`R' \otimes_{R} M \to M'` is
injective on the extended submodule {lean}`P`, and $`f(P)` spans {lean}`Q`. Along
$`\mathbb{Z} \to \mathbb{Z} / 2\mathbb{Z}`, the restriction $`2\mathbb{Z} \to 0` spans but tensoring
kills the inclusion. -/
theorem restrict_iff_injective_and_injOn_and_eq_span {P : Submodule R M} {Q : Submodule R' M'}
    {g : P →ₗ[R] Q} (hg : ∀ x, (g x : M') = f x) :
    IsBaseChange R' g ↔ Function.Injective (P.subtype.lTensor R') ∧
      Set.InjOn (f.liftBaseChange R') (P.baseChange R') ∧ Q = Submodule.span R' (f '' P) := by
  rw [IsBaseChange.iff_liftBaseChange_bijective, Function.Bijective, ← and_assoc]
  refine and_congr ?_ ?_
  · have comm : f ∘ₗ P.subtype = Q.subtype.restrictScalars R ∘ₗ g := by ext x; simp [hg]
    have hr : Set.range (P.subtype.baseChange R') = P.baseChange R' := by
      rw [← LinearMap.coe_range, LinearMap.range_baseChange, Submodule.range_subtype]
    rw [← Q.injective_subtype.of_comp_iff, ← LinearMap.coe_comp,
      ← LinearMap.liftBaseChange_comp_baseChange R' comm, LinearMap.coe_comp,
      ← hr, LinearMap.baseChange_eq_lTensor]
    exact ⟨fun h ↦ ⟨h.of_comp, h.injOn_range⟩, fun ⟨hi, hj⟩ ↦
      (Set.InjOn.injective_iff _ hj subset_rfl).2 hi⟩
  · have him : Subtype.val '' Set.range g = f '' P := by
      rw [← Set.range_comp, Set.image_eq_range]
      exact congrArg Set.range (funext hg)
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, LinearMap.coe_range,
      ← Submodule.span_val_image_eq_iff, him, eq_comm]

end Span

section CancelBaseChange

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (B P : Type*) [Semiring B] [Algebra R B] [Algebra R' B]
  [AddCommMonoid P] [Module R P] [Module R' P] [Module B P]
  [IsScalarTower R R' P] [IsScalarTower R B P] [IsScalarTower R' B P]

/-- For a base change $`f : M \to M'` along $`R \to R'`, a semiring {lean}`B` over {lean}`R` and
{lean}`R'`, and a {lean}`B`-module {lean}`P`, the {lean}`B`-linear isomorphism
{lean}`P ⊗[R'] M' ≃ₗ[B] P ⊗[R] M` sending $`p \otimes f m` to $`p \otimes m`
({forward}`IsBaseChange.cancelBaseChange_tmul`). For $`M' = R' \otimes_{R} M` with
$`f(m) = 1 \otimes m` it is Mathlib's {name}`TensorProduct.AlgebraTensorModule.cancelBaseChange`
({forward}`IsBaseChange.cancelBaseChange_tensorProduct_isBaseChange`). For an additive group
{lean}`P`, its restriction to {lean}`R'`-linearity is Mathlib's {name}`IsBaseChange.tensorEquiv`
({forward}`IsBaseChange.restrictScalars_cancelBaseChange`). -/
noncomputable def cancelBaseChange : P ⊗[R'] M' ≃ₗ[B] P ⊗[R] M :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B P) hf.equiv.symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R R' B P M)

variable {P}

@[simp]
theorem cancelBaseChange_tmul (p : P) (m : M) : hf.cancelBaseChange B P (p ⊗ₜ f m) = p ⊗ₜ m := by
  simp [cancelBaseChange]

@[simp]
theorem cancelBaseChange_symm_tmul (p : P) (m : M) :
    (hf.cancelBaseChange B P).symm (p ⊗ₜ m) = p ⊗ₜ f m :=
  (LinearEquiv.symm_apply_eq _).2 (hf.cancelBaseChange_tmul B p m).symm

-- The inverse has domain `P ⊗[R] M`, where we can test equality on arbitrary pure tensors.
private theorem cancelBaseChange_eq_of_symm_tmul (e : P ⊗[R'] M' ≃ₗ[B] P ⊗[R] M)
    (h : ∀ (p : P) (m : M), e.symm (p ⊗ₜ m) = p ⊗ₜ f m) :
    hf.cancelBaseChange B P = e := by
  apply LinearEquiv.symm_bijective.injective
  apply LinearEquiv.toLinearMap_inj.mp
  ext p m
  simp [h]

variable (P) in
/-- Cancelling the canonical map $`m \mapsto 1 \otimes m` recovers Mathlib's cancellation
equivalence. -/
@[simp]
theorem cancelBaseChange_tensorProduct_isBaseChange :
    (TensorProduct.isBaseChange R M R').cancelBaseChange B P =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R R' B P M := by
  apply cancelBaseChange_eq_of_symm_tmul
  simp

/-- Over {lean}`R'` itself, cancelling {lean}`f` is the unit isomorphism
$`R' \otimes_{R'} M' \simeq M'` followed by the inverse of {lean}`hf.equiv : R' ⊗[R] M ≃ M'`. -/
theorem cancelBaseChange_self :
    hf.cancelBaseChange R' R' = (TensorProduct.lid R' M').trans hf.equiv.symm := by
  apply cancelBaseChange_eq_of_symm_tmul
  simp [TensorProduct.smul_tmul']

end CancelBaseChange

section CancelBaseChangeSpan

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)

-- Simplify the whole map before `Submodule.baseChange_span` rewrites its argument.
/-- Let $`f : M \to M'` be a base change along $`R \to R'` and {lean}`C` an {lean}`R'`-algebra.
Cancelling {lean}`f` carries the extension to {lean}`C` of the span of $`f(P)` onto the extension of
{lean}`P` to {lean}`C`. -/
@[simp↓]
theorem map_cancelBaseChange_baseChange_span (P : Submodule R M) (C : Type*) [Semiring C]
    [Algebra R C] [Algebra R' C] [IsScalarTower R R' C] :
    ((Submodule.span R' (f '' P)).baseChange C).map (hf.cancelBaseChange C C).toLinearMap =
      P.baseChange C := by
  rw [Submodule.baseChange_span, Submodule.map_span, Submodule.baseChange_eq_span,
    Submodule.map_coe, ← Set.image_comp, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ ↦ by simp

end CancelBaseChangeSpan

/-- Over unchanged scalars, cancellation tensors the inverse equivalence with the identity. -/
@[simp]
theorem cancelBaseChange_ofEquiv {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) (B P : Type*) [Semiring B] [Algebra R B]
    [AddCommMonoid P] [Module R P] [Module B P] [IsScalarTower R B P] :
    (IsBaseChange.ofEquiv e).cancelBaseChange B P =
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B P) e.symm := by
  apply cancelBaseChange_eq_of_symm_tmul
  simp

section CancelBaseChangeTrans

variable {R R' R'' M M' M'' : Type*} [CommSemiring R] [CommSemiring R'] [CommSemiring R'']
  [Algebra R R'] [Algebra R' R''] [Algebra R R''] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  [AddCommMonoid M''] [Module R'' M''] [Module R' M''] [Module R M''] [IsScalarTower R' R'' M'']
  [IsScalarTower R R'' M''] [IsScalarTower R R' M''] {f : M →ₗ[R] M'} {g : M' →ₗ[R'] M''}
  (hf : IsBaseChange R' f) (hg : IsBaseChange R'' g)
  (hgf : IsBaseChange R'' (g.restrictScalars R ∘ₗ f))
  (B P : Type*) [Semiring B] [Algebra R B] [Algebra R' B] [Algebra R'' B]
  [AddCommMonoid P] [Module R P] [Module R' P] [Module R'' P] [Module B P]
  [IsScalarTower R R' P] [IsScalarTower R' R'' P] [IsScalarTower R R'' P]
  [IsScalarTower R B P] [IsScalarTower R' B P] [IsScalarTower R'' B P]

/-- *{name}`cancelBaseChange` is transitive.* For base changes $`f : M \to M'` along $`R \to R'` and
$`g : M' \to M''` along $`R' \to R''`, cancelling {lean}`g` and then {lean}`f` is cancelling
$`g \circ f`: both send $`p \otimes g(f(m))` to $`p \otimes m`. -/
theorem cancelBaseChange_trans_cancelBaseChange :
    (hg.cancelBaseChange B P).trans (hf.cancelBaseChange B P) = hgf.cancelBaseChange B P := by
  symm
  apply cancelBaseChange_eq_of_symm_tmul
  simp [LinearEquiv.trans_symm]

end CancelBaseChangeTrans

section Pushout

variable {R S R' S' : Type*} [CommSemiring R] [CommRing S] [CommSemiring R'] [CommRing S']
  [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
  [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']

section PushoutRestrictScalars

variable {M N : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [Module R' N] [Module S' N]
  [IsScalarTower S S' N] [IsScalarTower R' S' N] [IsScalarTower R S N] [IsScalarTower R R' N]
  {f : M →ₗ[S] N}

/-- *Base change along a pushout.* If $`S' = S \otimes_{R} R'` and $`f : M \to N` exhibits {lean}`N`
as the base change of the {lean}`S`-module {lean}`M` to {lean}`S'`, then {lean}`f` also exhibits
{lean}`N` as the base change of {lean}`M`, viewed as an {lean}`R`-module, to {lean}`R'`: both are
$`M \otimes_{R} R'`. -/
theorem restrictScalars_of_isPushout (hf : IsBaseChange S' f) :
    IsBaseChange R' (f.restrictScalars R) := by
  have : Algebra.IsPushout R R' S S' := .symm inferInstance
  refine .of_equiv ((Algebra.IsPushout.cancelBaseChange R R' S S' M).symm ≪≫ₗ
    hf.equiv.restrictScalars R') fun x => ?_
  simp [IsBaseChange.equiv_tmul]

end PushoutRestrictScalars

section PushoutTensorEquiv

variable {X X' Y Y' : Type*} [AddCommGroup X] [Module R X] [Module S X] [IsScalarTower R S X]
  [AddCommMonoid X'] [Module R X'] [Module S X'] [Module R' X'] [Module S' X']
  [IsScalarTower S S' X'] [IsScalarTower R' S' X'] [IsScalarTower R S X'] [IsScalarTower R R' X']
  [IsScalarTower R S' X']
  [AddCommMonoid Y] [Module R Y] [Module R' Y] [IsScalarTower R R' Y]
  [AddCommMonoid Y'] [Module R' Y'] [Module S' Y'] [IsScalarTower R' S' Y']
  {f : X →ₗ[S] X'} {g : Y →ₗ[R'] Y'}

variable (R) in
/-- *Tensor products of base changes along a pushout.* Let $`S' = S \otimes_{R} R'`. If
$`f : X \to X'` exhibits {lean}`X'` as the base change of an {lean}`S`-module {lean}`X` to
{lean}`S'`, and $`g : Y \to Y'` exhibits {lean}`Y'` as the base change of an {lean}`R'`-module
{lean}`Y` to {lean}`S'`, then $`X' \otimes_{S'} Y' \simeq X \otimes_{R} Y`, sending
$`f x \otimes g y` to $`x \otimes y` ({forward}`tensorEquivOfIsPushout_tmul`). -/
noncomputable def tensorEquivOfIsPushout (hf : IsBaseChange S' f) (hg : IsBaseChange S' g) :
    X' ⊗[S'] Y' ≃ₗ[R] X ⊗[R] Y :=
  ((hg.cancelBaseChange S' X').restrictScalars R) ≪≫ₗ
    ((TensorProduct.comm R' X' Y).restrictScalars R) ≪≫ₗ
    (((restrictScalars_of_isPushout (R' := R') hf).cancelBaseChange R' Y).restrictScalars R) ≪≫ₗ
    TensorProduct.comm R Y X

@[simp]
theorem tensorEquivOfIsPushout_tmul (hf : IsBaseChange S' f) (hg : IsBaseChange S' g)
    (x : X) (y : Y) :
    tensorEquivOfIsPushout R hf hg (f x ⊗ₜ g y) = x ⊗ₜ y := by
  have h := (restrictScalars_of_isPushout (R := R) (R' := R') hf).cancelBaseChange_tmul R' y x
  rw [LinearMap.restrictScalars_apply] at h
  simp [tensorEquivOfIsPushout, h]

@[simp]
theorem tensorEquivOfIsPushout_symm_tmul (hf : IsBaseChange S' f) (hg : IsBaseChange S' g)
    (x : X) (y : Y) :
    (tensorEquivOfIsPushout R hf hg).symm (x ⊗ₜ y) = f x ⊗ₜ g y :=
  (LinearEquiv.symm_apply_eq _).2 (tensorEquivOfIsPushout_tmul hf hg x y).symm

end PushoutTensorEquiv

end Pushout

section Induction

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (P : Type*) [AddCommMonoid P] [Module R' P]

include hf in
/-- *Induction on $`P \otimes_{R'} M'` for a base change {lean}`M'` of {lean}`M`.* A property of the
elements of $`P \otimes_{R'} M'` which is closed under addition holds as soon as it holds on the
tensors $`p \otimes f m`, since {lean}`M'` is generated over {lean}`R'` by the image of {lean}`f`.
-/
@[elab_as_elim]
theorem tensorProduct_induction {motive : P ⊗[R'] M' → Prop}
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (tmul : ∀ (p : P) (m : M), motive (p ⊗ₜ f m)) (x : P ⊗[R'] M') : motive x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul p m' =>
    induction m' using hf.inductionOn generalizing p with
    | tmul m => exact tmul p m
    | smul s n h => rw [← TensorProduct.smul_tmul]; exact h _
    | add n₁ n₂ h₁ h₂ => rw [TensorProduct.tmul_add]; exact add _ _ (h₁ p) (h₂ p)

end Induction

section CancelBaseChangeLTensor

variable {R R' M M' N N' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M']
  [IsScalarTower R R' M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R' N']
  [Module R N'] [IsScalarTower R R' N'] {f : M →ₗ[R] M'} {g : N →ₗ[R] N'}
  (hf : IsBaseChange R' f) (hg : IsBaseChange R' g)
  (B : Type*) {P : Type*} [Semiring B] [Algebra R B] [Algebra R' B]
  [AddCommMonoid P] [Module R P] [Module R' P] [Module B P]
  [IsScalarTower R R' P] [IsScalarTower R B P] [IsScalarTower R' B P]

/-- *Naturality of {name}`IsBaseChange.cancelBaseChange`.* Let $`\varphi : M \to N` and
$`\varphi' : M' \to N'` be compatible with base changes $`f : M \to M'` and $`g : N \to N'`, that is
$`\varphi' \circ f = g \circ \varphi`. Then cancelling {lean}`g` after applying {lean}`φ'` on the
right factor of $`P \otimes_{R'} M'` agrees with applying {lean}`φ` on the right factor after
cancelling {lean}`f`. -/
theorem cancelBaseChange_lTensor {φ : M →ₗ[R] N} {φ' : M' →ₗ[R'] N'}
    (comm : φ'.restrictScalars R ∘ₗ f = g ∘ₗ φ) (x : P ⊗[R'] M') :
    hg.cancelBaseChange B P (φ'.lTensor P x) = φ.lTensor P (hf.cancelBaseChange B P x) := by
  induction x using hf.tensorProduct_induction P with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p m =>
    have hm : φ' (f m) = g (φ m) := by
      simpa only [LinearMap.comp_apply, LinearMap.coe_restrictScalars] using
        LinearMap.congr_fun comm m
    rw [LinearMap.lTensor_tmul, hm, cancelBaseChange_tmul, cancelBaseChange_tmul,
      LinearMap.lTensor_tmul]

end CancelBaseChangeLTensor

section TensorEquiv

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (B P : Type*) [Semiring B] [Algebra R B] [Algebra R' B]
  [AddCommGroup P] [Module R P] [Module R' P] [Module B P]
  [IsScalarTower R R' P] [IsScalarTower R B P] [IsScalarTower R' B P]

/-- For an additive group {lean}`P`, {name}`IsBaseChange.cancelBaseChange` restricted to
{lean}`R'`-linearity is Mathlib's {name}`IsBaseChange.tensorEquiv`. -/
theorem restrictScalars_cancelBaseChange :
    (hf.cancelBaseChange B P).restrictScalars R' = hf.tensorEquiv P := by
  refine LinearEquiv.ext fun x ↦ ?_
  induction x using hf.tensorProduct_induction P with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul p m => simp [tensorEquiv, hf.equiv_symm_apply]

end TensorEquiv

section LiftSemilinear

variable {R R' S M M' N : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [Semiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M'] [AddCommMonoid N] [Module S N]
  {h : M →ₗ[R] M'} (hbc : IsBaseChange R' h) {γ : R →+* S} (γ' : R' →+* S)
  [RingHomCompTriple (algebraMap R R') γ' γ]

/-- Extending a {lean}`γ`-semilinear map {lean}`f : M →ₛₗ[γ] N` along a base change
{lean}`hbc : IsBaseChange R' h` to a {lean}`γ'`-semilinear map {lean}`M' →ₛₗ[γ'] N`, where
{lean}`γ = γ'.comp (algebraMap R R')`. -/
noncomputable def liftₛₗ (f : M →ₛₗ[γ] N) : M' →ₛₗ[γ'] N :=
  letI : Module R' N := Module.compHom N γ'
  letI : Module R N := Module.compHom N (algebraMap R R')
  haveI : IsScalarTower R R' N := IsScalarTower.of_compHom R R' N
  have hcompat : ∀ (r : R) (n : N), r • n = γ r • n := fun r n ↦ by
    rw [MulAction.compHom_smul_def (algebraMap R R').toMonoidHom,
      MulAction.compHom_smul_def γ'.toMonoidHom]
    exact congrArg (· • n)
      (RingHomCompTriple.comp_apply (σ₁₂ := algebraMap R R') (σ₂₃ := γ') (σ₁₃ := γ))
  (hbc.lift (f.toLinearMapOfCompHom hcompat)).toSemilinearMapOfCompHom fun r n ↦
    MulAction.compHom_smul_def γ'.toMonoidHom r n

/-- The semilinear base-change lift {lean}`hbc.liftₛₗ γ' f` agrees with {lean}`f` on the image of
{lean}`h`. -/
@[simp]
theorem liftₛₗ_apply (f : M →ₛₗ[γ] N) (x : M) : hbc.liftₛₗ γ' f (h x) = f x := by
  simp only [liftₛₗ, LinearMap.coe_toSemilinearMapOfCompHom, hbc.lift_eq,
    LinearMap.coe_toLinearMapOfCompHom]

/-- A {lean}`γ'`-semilinear map {lean}`g : M' →ₛₗ[γ'] N` equals {lean}`hbc.liftₛₗ γ' f` if and only
if it agrees with {lean}`f` on the image of {lean}`h`. -/
theorem eq_liftₛₗ_iff (f : M →ₛₗ[γ] N) (g : M' →ₛₗ[γ'] N) :
    g = hbc.liftₛₗ γ' f ↔ ∀ x : M, g (h x) = f x :=
  ⟨fun hg x ↦ by simp [hg], fun hg ↦
    LinearMap.ext_on_range hbc.span_range_eq_top fun x ↦ by simp [hg]⟩

end LiftSemilinear

end IsBaseChange

open TensorProduct

namespace Algebra.TensorProduct

attribute [local instance] rightAlgebra

variable {R₀ R₁ S₀ : Type*} [CommRing R₀] [CommRing R₁] [CommRing S₀] [Algebra R₀ R₁]
  [Algebra R₀ S₀]
variable {A : Type*} [CommRing A] [Algebra R₀ A]

variable (M : Type*) [AddCommGroup M] [Module R₀ M]
    [Module R₁ M] [Module A M] [IsScalarTower R₀ R₁ M] [IsScalarTower R₀ A M]

/-- The comparison {name}`baseChangeTensorEquiv` with the module over {lean}`S₀` taken to be
{lean}`S₀` itself, composed with the unit isomorphisms $`(T \otimes_{S_0} S_0) \cong T`. -/
private def baseChangeTensorSelfEquiv :
    (R₁ ⊗[R₀] S₀) ⊗[R₁] M ≃ₗ[R₀] (A ⊗[R₀] S₀) ⊗[A] M :=
  (AlgebraTensorModule.congr (AlgebraTensorModule.rid S₀ (R₁ ⊗[R₀] S₀) _).symm
      (LinearEquiv.refl R₁ M)).restrictScalars R₀ ≪≫ₗ
    ((baseChangeTensorEquiv (A := R₁) (B := A) (M := S₀) (N := M)).symm.restrictScalars R₀) ≪≫ₗ
    (AlgebraTensorModule.congr (AlgebraTensorModule.rid S₀ (A ⊗[R₀] S₀) _)
      (LinearEquiv.refl A M)).restrictScalars R₀

private theorem baseChangeTensorSelfEquiv_smul [Algebra R₁ A] [IsScalarTower R₀ R₁ A]
    [IsScalarTower R₁ A M] (s : R₁ ⊗[R₀] S₀) (y : (R₁ ⊗[R₀] S₀) ⊗[R₁] M) :
    baseChangeTensorSelfEquiv M (s • y) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀) s •
        baseChangeTensorSelfEquiv (A := A) M y := by
  simp only [baseChangeTensorSelfEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, map_smul, baseChangeTensorEquiv_symm_smul]

end Algebra.TensorProduct

namespace Algebra.TensorProduct

attribute [local instance] rightAlgebra

/-- If powers of {lean}`g` kill the kernel of multiplication by {lean}`f` after tensoring with every
module over {lean}`R₁`, the same implication holds for their images modulo each extended ideal
after changing the intermediate base from {lean}`R₁` to {lean}`A`. -/
theorem exists_pow_map_mul_mem_map_of_universal_kernel
    {R₀ R₁ S₀ : Type*} {A : Type u} [CommRing R₀] [CommRing R₁]
    [CommRing A] [CommRing S₀] [Algebra R₀ R₁] [Algebra R₀ A]
    [Algebra R₁ A] [IsScalarTower R₀ R₁ A] [Algebra R₀ S₀]
    (f g : R₁ ⊗[R₀] S₀)
    (h : ∀ (N : Type u) [AddCommGroup N] [Module R₁ N]
      (x : (R₁ ⊗[R₀] S₀) ⊗[R₁] N), f • x = 0 → ∃ n : ℕ, g ^ n • x = 0)
    (I : Ideal A) (x : A ⊗[R₀] S₀) :
    let ι := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀)
    ι f * x ∈ I.map (algebraMap A _) → ∃ n : ℕ, (ι g) ^ n * x ∈ I.map (algebraMap A _) := by
  dsimp only
  let e := baseChangeTensorSelfEquiv (R₀ := R₀) (A := A) (S₀ := S₀) (R₁ := R₁) (A ⧸ I)
  set y := e.symm (x ⊗ₜ[A] (1 : A ⧸ I))
  intro hx
  have hy : f • y = 0 := by
    apply e.injective
    rw [baseChangeTensorSelfEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.map_zero,
      smul_tmul', smul_eq_mul, Ideal.tmul_one_eq_zero_iff_mem_map]
    exact hx
  obtain ⟨n, hn⟩ := h (A ⧸ I) y hy
  refine ⟨n, (I.tmul_one_eq_zero_iff_mem_map _).mp ?_⟩
  have hpow := congr(e $hn)
  rw [baseChangeTensorSelfEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.map_zero, map_pow,
    smul_tmul', smul_eq_mul] at hpow
  exact hpow

/-- A containment of scalar kernels is preserved when changing the intermediate base ring. -/
lemma smul_eq_zero_imp_of_baseChange {R₀ R₁ A S₀ : Type*}
    [CommRing R₀] [CommRing R₁] [CommRing A] [CommRing S₀]
    [Algebra R₀ R₁] [Algebra R₀ A] [Algebra R₁ A] [Algebra R₀ S₀] [IsScalarTower R₀ R₁ A]
    (M : Type*) [AddCommGroup M] [Module R₀ M] [Module R₁ M] [Module A M]
    [IsScalarTower R₀ R₁ M] [IsScalarTower R₀ A M] [IsScalarTower R₁ A M]
    (f t : R₁ ⊗[R₀] S₀)
    (h : ∀ x : (A ⊗[R₀] S₀) ⊗[A] M,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A)
        (AlgHom.id R₀ S₀) f • x = 0 →
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A)
        (AlgHom.id R₀ S₀) t • x = 0) :
    ∀ x : (R₁ ⊗[R₀] S₀) ⊗[R₁] M,
      f • x = 0 → t • x = 0 := by
  intro x hv
  apply (Algebra.TensorProduct.baseChangeTensorSelfEquiv (A := A) M).injective
  rw [Algebra.TensorProduct.baseChangeTensorSelfEquiv_smul, LinearEquiv.map_zero]
  apply h
  rw [← Algebra.TensorProduct.baseChangeTensorSelfEquiv_smul, hv, LinearEquiv.map_zero]

end Algebra.TensorProduct

/-- A scalar-kernel description over an algebra restricts to each intermediate subalgebra
through the corresponding map of tensor products. -/
lemma Subalgebra.ker_algebraMap_eq_comap_comap_tensorProductMap_val
    {R₀ A S₀ K : Type*} [CommRing R₀] [CommRing A]
    [CommRing S₀] [CommRing K] [Algebra R₀ A] [Algebra R₀ S₀]
    [Algebra A K] (R₁ : Subalgebra R₀ A)
    (prime : Ideal (A ⊗[R₀] S₀))
    (hK : RingHom.ker (algebraMap A K) =
      prime.comap (algebraMap A (A ⊗[R₀] S₀))) :
    RingHom.ker (algebraMap R₁ K) =
      (prime.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom).comap
        (algebraMap R₁ (R₁ ⊗[R₀] S₀)) := by
  let ι := (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom
  -- Express the scalar maps as inclusions so tensor-map naturality can rewrite them.
  change RingHom.ker ((algebraMap A K).comp R₁.val.toRingHom) =
    (prime.comap ι).comap Algebra.TensorProduct.includeLeftRingHom
  have h := congrArg (Ideal.comap R₁.val.toRingHom) hK
  -- Use the same explicit inclusion to normalize the contracted kernel equality.
  change (RingHom.ker (algebraMap A K)).comap R₁.val.toRingHom =
    (prime.comap Algebra.TensorProduct.includeLeftRingHom).comap R₁.val.toRingHom at h
  simpa only [RingHom.comap_ker, Ideal.comap_comap, ι, AlgHom.toRingHom_eq_coe,
    Algebra.TensorProduct.map_comp_includeLeftRingHom] using h
