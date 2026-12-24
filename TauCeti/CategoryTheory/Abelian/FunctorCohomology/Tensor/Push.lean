/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory

set_option doc.verso true

/-!
# Pushing functor cohomology along linear maps on tensor coefficients

For a functor $`\Phi : C \to \mathrm{ModuleCat}(S)` over a commutative ring $`S` and an
$`S`-module $`M`, the functor {forward}`CategoryTheory.Functor.tensorCoeff` $`\Phi\ M : C \to
\mathrm{AddCommGrpCat}` sends $`c` to $`M \otimes_S \Phi(c)`. An $`S`-linear map
$`f : M \to M'` induces {forward}`CategoryTheory.Functor.tensorCoeffMap` $`\Phi\ f` objectwise
by $`f \otimes \mathrm{id}`, and hence a push-forward group homomorphism
{forward}`CategoryTheory.Functor.tensorPush` $`K\ \Phi\ n\ f : \operatorname{Ext}^n(K, M \otimes
\Phi) \to \operatorname{Ext}^n(K, M' \otimes \Phi)`.

## Main definitions and results

* {forward}`CategoryTheory.Functor.tensorCoeff`,
  {forward}`CategoryTheory.Functor.tensorCoeff_map_tmul`: the coefficient functor
  $`c \mapsto M \otimes_S \Phi(c)` and its action on pure tensors.
* {forward}`CategoryTheory.Functor.tensorCoeffMap`,
  {forward}`CategoryTheory.Functor.coe_tensorCoeffMap_app`,
  {forward}`CategoryTheory.Functor.tensorCoeffMap_app_tmul`,
  {forward}`CategoryTheory.Functor.tensorCoeffMap_id`,
  {forward}`CategoryTheory.Functor.tensorCoeffMap_comp`,
  {forward}`CategoryTheory.Functor.tensorCoeffMap_zero`,
  {forward}`CategoryTheory.Functor.tensorCoeffMap_add`: the induced natural transformation
  $`M \otimes \Phi \to M' \otimes \Phi`, its components, functoriality, and additivity.
* {forward}`CategoryTheory.Functor.isIso_tensorCoeffMap_of_bijective`,
  {forward}`CategoryTheory.Functor.shortExact_tensorCoeffMap`: objectwise bijectivity yields an
  isomorphism; exactness of $`M \to M' \to M'' \to 0` with objectwise injectivity of
  $`f \otimes \Phi(c)` yields a short exact sequence of coefficient functors.
* {forward}`CategoryTheory.Functor.tensorPush`,
  {forward}`CategoryTheory.Functor.tensorPush_apply`,
  {forward}`CategoryTheory.Functor.tensorPush_id`,
  {forward}`CategoryTheory.Functor.tensorPush_comp`,
  {forward}`CategoryTheory.Functor.tensorPush_bijective_of_bijective`,
  {forward}`CategoryTheory.Functor.tensorPush_injective_of_exact`: the biadditive push-forward
  on {name}`CategoryTheory.Abelian.Ext`, bijectivity from objectwise bijectivity of
  $`f \otimes \Phi(c)`, and injectivity from exactness of $`M \to M' \to M'' \to 0`, objectwise
  injectivity of $`f \otimes \Phi(c)`, and vanishing of $`\operatorname{Ext}^m(K, M'' \otimes
  \Phi)` for $`m + 1 = n`.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean (commit cf8d57980d5, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file src/Lib/PadicComparison/Descent/AlmostDescent.lean (the
  source's coefficient map and push-forward, with its lemmas on applying and composing the
  push-forward, on equality after push-forward, and on non-vanishing of the push-forward to a
  quotient).
* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Sections 2.6 and 3.4.
-/

public section

open CategoryTheory Abelian TensorProduct

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {S : Type w} [CommRing S]

/-- For a functor {lean}`Φ : C ⥤ ModuleCat S` and an {lean}`S`-module {lean}`M`, the coefficient
functor $`c \mapsto M \otimes_{S} \Phi(c)` into abelian groups. -/
@[expose] noncomputable def tensorCoeff (Φ : C ⥤ ModuleCat.{w} S) (M : Type w) [AddCommGroup M]
    [Module S M] : C ⥤ AddCommGrpCat.{w} :=
  Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S M) ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}

@[simp]
lemma tensorCoeff_map_tmul (Φ : C ⥤ ModuleCat.{w} S) {M : Type w} [AddCommGroup M] [Module S M]
    {c d : C} (u : c ⟶ d) (m : M) (x : Φ.obj c) :
    (tensorCoeff Φ M).map u (m ⊗ₜ[S] x) = m ⊗ₜ[S] (Φ.map u) x := by
  exact LinearMap.lTensor_tmul M (Φ.map u).hom m x

variable {M M' M'' : Type w} [AddCommGroup M] [Module S M]
  [AddCommGroup M'] [Module S M'] [AddCommGroup M''] [Module S M'']

/-- The natural transformation $`M \otimes \Phi \longrightarrow M' \otimes \Phi` induced by an
{lean}`S`-linear map {lean}`f : M →ₗ[S] M'`. -/
noncomputable def tensorCoeffMap (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M') :
    tensorCoeff Φ M ⟶ tensorCoeff Φ M' :=
  Functor.whiskerLeft Φ
    (Functor.whiskerRight ((MonoidalCategory.tensoringLeft (ModuleCat.{w} S)).map
      (ModuleCat.ofHom f)) (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))

/-- The component of {lean}`tensorCoeffMap Φ f` at {lean}`c` acts as {lean}`f.rTensor (Φ.obj c)`. -/
lemma coe_tensorCoeffMap_app (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M') (c : C) :
    ⇑((tensorCoeffMap Φ f).app c) = ⇑(f.rTensor (Φ.obj c)) := by
  rfl

@[simp]
lemma tensorCoeffMap_app_tmul (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M') (c : C)
    (m : M) (x : Φ.obj c) :
    (tensorCoeffMap Φ f).app c (m ⊗ₜ[S] x) = f m ⊗ₜ[S] x := by
  rw [coe_tensorCoeffMap_app]
  exact LinearMap.rTensor_tmul (Φ.obj c) f x m

@[simp]
lemma tensorCoeffMap_id (Φ : C ⥤ ModuleCat.{w} S) :
    tensorCoeffMap Φ (LinearMap.id : M →ₗ[S] M) = 𝟙 (tensorCoeff Φ M) := by
  simp [tensorCoeffMap, tensorCoeff]

@[simp]
lemma tensorCoeffMap_comp (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M') (g : M' →ₗ[S] M'') :
    tensorCoeffMap Φ (g ∘ₗ f) = tensorCoeffMap Φ f ≫ tensorCoeffMap Φ g := by
  simp [tensorCoeffMap, tensorCoeff]

@[simp]
lemma tensorCoeffMap_zero (Φ : C ⥤ ModuleCat.{w} S) :
    tensorCoeffMap Φ (0 : M →ₗ[S] M') = 0 := by
  ext c; simp [tensorCoeffMap]; rfl

@[simp]
lemma tensorCoeffMap_add (Φ : C ⥤ ModuleCat.{w} S) (f g : M →ₗ[S] M') :
    tensorCoeffMap Φ (f + g) = tensorCoeffMap Φ f + tensorCoeffMap Φ g := by
  ext c; simp [tensorCoeffMap]; rfl

/-- If $`f \otimes id` is bijective on $`M \otimes_{S} \Phi(c)` for every object $`c`, then
{lean}`tensorCoeffMap Φ f` is an isomorphism of functors. -/
lemma isIso_tensorCoeffMap_of_bijective (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M')
    (hf : ∀ c : C, Function.Bijective (f.rTensor (Φ.obj c))) :
    IsIso (tensorCoeffMap Φ f) := by
  have (c : C) : IsIso ((tensorCoeffMap Φ f).app c) := by
    rw [ConcreteCategory.isIso_iff_bijective, coe_tensorCoeffMap_app]
    exact hf c
  exact NatIso.isIso_of_isIso_app (tensorCoeffMap Φ f)

/-- If $`M \to M' \to M'' \to 0` is exact via {lean}`f` and {lean}`g`, and $`f \otimes id` is
injective on $`M \otimes_{S} \Phi(c)` for every object $`c`, then
$`0 \to M \otimes \Phi \to M' \otimes \Phi \to M'' \otimes \Phi \to 0` is short exact. -/
lemma shortExact_tensorCoeffMap (Φ : C ⥤ ModuleCat.{w} S) {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}
    (h_exact : Function.Exact f g) (h_surj : Function.Surjective g)
    (h_inj : ∀ c : C, Function.Injective (f.rTensor (Φ.obj c))) :
    (ShortComplex.mk (tensorCoeffMap Φ f) (tensorCoeffMap Φ g) (by
      rw [← tensorCoeffMap_comp, h_exact.linearMap_comp_eq_zero,
        tensorCoeffMap_zero])).ShortExact := by
  refine ShortComplex.shortExact_of_forall_function_exact
    (fun c ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_)
  · dsimp only
    rw [coe_tensorCoeffMap_app]
    exact h_inj c
  · dsimp only
    rw [coe_tensorCoeffMap_app, coe_tensorCoeffMap_app]
    exact rTensor_exact (Φ.obj c) h_exact h_surj
  · dsimp only
    rw [coe_tensorCoeffMap_app]
    exact LinearMap.rTensor_surjective (Φ.obj c) h_surj

section Ext

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- The biadditive push-forward map sending an {lean}`S`-linear map $`f` : {lean}`M →ₗ[S] M'` to the
induced homomorphism from $`\operatorname{Ext}^n(K, M \otimes \Phi)` to
$`\operatorname{Ext}^n(K, M' \otimes \Phi)` of additive groups. -/
noncomputable def tensorPush (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    (M →ₗ[S] M') →+ Ext.{t} K (tensorCoeff Φ M) n →+ Ext.{t} K (tensorCoeff Φ M') n where
  toFun f := (Ext.mk₀ (tensorCoeffMap Φ f)).postcomp K (add_zero n)
  map_zero' := by ext x; simp [tensorCoeffMap_zero]
  map_add' f g := by ext x; simp [tensorCoeffMap_add, Ext.mk₀_add]

lemma tensorPush_apply (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ)
    (f : M →ₗ[S] M') (x : Ext.{t} K (tensorCoeff Φ M) n) :
    tensorPush K Φ n f x = x.comp (Ext.mk₀ (tensorCoeffMap Φ f)) (add_zero n) := by
  rfl

@[simp]
lemma tensorPush_id (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ)
    (x : Ext.{t} K (tensorCoeff Φ M) n) :
    tensorPush K Φ n (LinearMap.id : M →ₗ[S] M) x = x := by
  simp [tensorPush_apply]

@[simp]
lemma tensorPush_comp (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ)
    (f : M →ₗ[S] M') (g : M' →ₗ[S] M'') (x : Ext.{t} K (tensorCoeff Φ M) n) :
    tensorPush K Φ n (g ∘ₗ f) x = tensorPush K Φ n g (tensorPush K Φ n f x) := by
  simp [tensorPush_apply, Ext.comp_assoc _ _ _ (add_zero n) (zero_add 0) (add_zero n)]

/-- If $`f \otimes id` is bijective on $`M \otimes_{S} \Phi(c)` for every object $`c`, then
{lean}`tensorPush K Φ n f` is bijective in every degree {lean}`n`. -/
lemma tensorPush_bijective_of_bijective (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S)
    (n : ℕ) (f : M →ₗ[S] M') (hf : ∀ c : C, Function.Bijective (f.rTensor (Φ.obj c))) :
    Function.Bijective (tensorPush K Φ n f) := by
  have := isIso_tensorCoeffMap_of_bijective Φ f hf
  have h : ⇑(tensorPush K Φ n f) =
      ⇑(TauCeti.extAddEquivOfIso (Iso.refl K) (asIso (tensorCoeffMap Φ f)) n) := by
    ext x
    simp [tensorPush_apply]
  rw [h]
  exact (TauCeti.extAddEquivOfIso (Iso.refl K) (asIso (tensorCoeffMap Φ f)) n).bijective

/-- If $`M \to M' \to M'' \to 0` is exact via {lean}`f` and {lean}`g`, $`f \otimes id` is injective
on $`M \otimes_{S} \Phi(c)` for every object $`c`, and $`\operatorname{Ext}^m(K, M'' \otimes \Phi)`
is subsingleton whenever $`m + 1 = n`, then {lean}`tensorPush K Φ n f` is injective (unconditionally
for $`n = 0`). -/
lemma tensorPush_injective_of_exact (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S)
    {n : ℕ} {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''} (h_exact : Function.Exact f g)
    (h_surj : Function.Surjective g) (h_inj : ∀ c : C, Function.Injective (f.rTensor (Φ.obj c)))
    (h_vanish : ∀ m, m + 1 = n → Subsingleton (Ext.{t} K (tensorCoeff Φ M'') m)) :
    Function.Injective (tensorPush K Φ n f) := by
  have hS := shortExact_tensorCoeffMap Φ h_exact h_surj h_inj
  cases n with
  | zero =>
    have := hS.mono_f
    exact Ext.postcomp_mk₀_injective_of_mono K (tensorCoeffMap Φ f)
  | succ m =>
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₁ K hS x hx rfl
    have := h_vanish m rfl
    rw [Subsingleton.elim z 0, Ext.zero_comp]

end Ext

end CategoryTheory.Functor
