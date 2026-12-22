/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The self-extension of a module attached to a derivation

Let $`A` be an $`R`-algebra, $`\delta` a derivation of $`A` (an element of
{forward_lean}`TauCeti.derivationLieAlgebra R A`) and $`M` an $`A`-module. The pairs $`(u, v)`
of elements of $`M` form an $`A`-module $`E_{\delta}(M)` under
$`a \cdot (u, v) = (a \cdot u + \delta a \cdot v, a \cdot v)`; the Leibniz rule
$`\delta(a \cdot b) = \delta(a) \cdot b + a \cdot \delta(b)` is exactly what makes this action
associative. The maps $`u \mapsto (u, 0)` and $`(u, v) \mapsto v` are $`A`-linear, so
$`E_{\delta}(M)` is an extension of $`M` by itself: $`0 \to M \to E_{\delta}(M) \to M \to 0`.
Writing $`(u, v) = v + \varepsilon u` with $`\varepsilon^2 = 0`, the module $`E_{\delta}(M)` is
$`M[\varepsilon]` with $`a` acting through $`a + \varepsilon \delta a`, so it is the first-order
deformation of $`M` in the direction of $`\delta`. Changing $`\delta` by the inner derivation
$`\operatorname{ad} b = [b, -]` does not change the extension: $`(u, v) \mapsto (u + b \cdot v, v)`
is an isomorphism $`E_{\delta}(M) \cong E_{\delta + ad b}(M)` compatible with both maps. These are
the extensions through which outer derivations of $`A` give classes in
$`\operatorname{Ext}^1_A(M, M)`; this file constructs the extensions themselves, not their
$`\operatorname{Ext}` classes.

When $`A` carries a topology, $`\delta` is continuous and $`M` is a discrete module,
$`E_{\delta}(M)` is again discrete, and the short exact sequence lives in the abelian category of
discrete $`A`-modules.

## Main definitions

* {forward}`TauCeti.DerivationExtension` (of δ and $`M`): the module $`E_{\delta}(M)`, with
  coordinates {forward}`TauCeti.DerivationExtension.fst` $`= u`,
  {forward}`TauCeti.DerivationExtension.snd` $`= v`.
* {forward}`TauCeti.DerivationExtension.inlHom`, {forward}`TauCeti.DerivationExtension.sndHom`: the
  inclusion $`u \mapsto (u, 0)` and the projection $`(u, v) \mapsto v`.
* {forward}`TauCeti.DerivationExtension.map`: functoriality in $`M`.
* {forward}`TauCeti.DerivationExtension.congr`: the coordinate identification when the values of two
  derivations act identically on $`M`.
* {forward}`TauCeti.DerivationExtension.innerEquiv`: for
  $`\delta' = \delta + \operatorname{innerDerivation}(R, b)`, the isomorphism
  $`(u, v) \mapsto (u + b \cdot v, v)` from $`E_{\delta}(M)` to $`E_{\delta}'(M)`.
* {forward}`TauCeti.DerivationExtension.shortComplex`: the short complex
  $`M \to E_{\delta}(M) \to M` in {name}`ModuleCat` $`A`, and
  {forward}`TauCeti.DerivationExtension.functor`: the same, as a functor of $`M`.
* {forward}`TauCeti.DerivationExtension.functorInnerIso`: the natural isomorphism of short complexes
  induced by {forward (full := TauCeti.DerivationExtension.innerEquiv)}`innerEquiv`, the identity on
  both ends.
* {forward}`TauCeti.DerivationExtension.discreteShortComplex`: the short complex in the full
  subcategory of discrete modules, for a continuous derivation.
* {forward}`TauCeti.DerivationExtension.discreteShortComplexIsoMk`: the comparison fixing both
  endpoints associated to a middle equivalence compatible with the inclusion and projection.
* {forward}`TauCeti.DerivationExtension.discreteCongrIso`: the isomorphism of these short complexes
  induced by {name}`congr`, fixing both endpoints. It is the coordinate analogue of
  {name (scope := "TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Inner")}`TauCeti.DerivationExtension.discreteInnerIso`
  in the companion file on inner derivations.

## Main results

* {forward}`TauCeti.DerivationExtension.shortExact_shortComplex`:
  $`0 \to M \to E_{\delta}(M) \to M \to 0` is short exact.
* {forward}`TauCeti.DerivationExtension.innerEquiv_zero`,
  {forward}`TauCeti.DerivationExtension.innerEquiv_trans`: the comparison for $`b = 0` is the
  identity, and the comparisons for $`b` and $`b'` compose to the comparison for $`b + b'`.
* {forward}`TauCeti.discreteModules_derivationExtension`: $`E_{\delta}(M)` is discrete when
  $`\delta` is continuous and $`M` is discrete.
* {forward}`TauCeti.DerivationExtension.shortExact_discreteShortComplex`: the sequence is short
  exact in the category of discrete modules.

## Implementation notes

{forward (full := TauCeti.DerivationExtension)}`DerivationExtension` (of δ and $`M`) is a structure
rather than a synonym for $`M \times M`: the product already carries the componentwise $`A`-module
structure, which is a different one. The additive group is transported from $`M \times M` along
{forward (full := TauCeti.DerivationExtension.equivProd)}`DerivationExtension.equivProd`.

The bodies of {forward (full := TauCeti.DerivationExtension.shortComplex)}`shortComplex`,
{forward (full := TauCeti.DerivationExtension.functor)}`functor` and
{forward (full := TauCeti.DerivationExtension.discreteShortComplex)}`discreteShortComplex` are
exposed: their objects and maps are the data a consumer computes with, and their {attr}`simps`
lemmas are proved by unfolding.

## References

* Edward Frenkel, [Langlands Correspondence for Loop
  Groups](https://math.berkeley.edu/~frenkel/loop.pdf), for the role of first-order deformations of
  modules over the completed enveloping algebra at the critical level.
-/

public section

namespace TauCeti

open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

/-- The *self-extension* $`E_{\delta}(M)` of a module {lean}`M` attached to a derivation {lean}`δ`:
pairs $`(u, v)` of elements of {lean}`M`, on which $`a` acts by
$`a \cdot (u, v) = (a \cdot u + \delta a \cdot v, a \cdot v)`. The first coordinate carries the
submodule {lean}`M` and the second the quotient {lean}`M`. -/
@[ext]
structure DerivationExtension (δ : derivationLieAlgebra R A) (M : Type v) where
  /-- The coordinate $`u` of $`(u, v)`, in which the submodule {lean}`M` sits. -/
  fst : M
  /-- The coordinate $`v` of $`(u, v)`, the image in the quotient {lean}`M`. -/
  snd : M

namespace DerivationExtension

section Module

variable (δ : derivationLieAlgebra R A) (M : Type v)

/-- The underlying set of $`E_{\delta}(M)` is $`M \times M`. -/
def equivProd : DerivationExtension δ M ≃ M × M where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (x : DerivationExtension δ M) : equivProd δ M x = (x.fst, x.snd) :=
  (rfl)

@[simp]
theorem equivProd_symm_apply (x : M × M) : (equivProd δ M).symm x = ⟨x.1, x.2⟩ :=
  (rfl)

variable [AddCommGroup M]

instance : AddCommGroup (DerivationExtension δ M) :=
  (equivProd δ M).addCommGroup

variable {δ M}

@[simp]
theorem fst_zero : (0 : DerivationExtension δ M).fst = 0 :=
  (rfl)

@[simp]
theorem snd_zero : (0 : DerivationExtension δ M).snd = 0 :=
  (rfl)

@[simp]
theorem fst_add (x y : DerivationExtension δ M) : (x + y).fst = x.fst + y.fst :=
  (rfl)

@[simp]
theorem snd_add (x y : DerivationExtension δ M) : (x + y).snd = x.snd + y.snd :=
  (rfl)

@[simp]
theorem fst_neg (x : DerivationExtension δ M) : (-x).fst = -x.fst :=
  (rfl)

@[simp]
theorem snd_neg (x : DerivationExtension δ M) : (-x).snd = -x.snd :=
  (rfl)

@[simp]
theorem fst_sub (x y : DerivationExtension δ M) : (x - y).fst = x.fst - y.fst :=
  (rfl)

@[simp]
theorem snd_sub (x y : DerivationExtension δ M) : (x - y).snd = x.snd - y.snd :=
  (rfl)

variable [Module A M]

instance : SMul A (DerivationExtension δ M) where
  smul a x := ⟨a • x.fst + (δ : Module.End R A) a • x.snd, a • x.snd⟩

@[simp]
theorem fst_smul (a : A) (x : DerivationExtension δ M) :
    (a • x).fst = a • x.fst + (δ : Module.End R A) a • x.snd :=
  (rfl)

@[simp]
theorem snd_smul (a : A) (x : DerivationExtension δ M) : (a • x).snd = a • x.snd :=
  (rfl)

instance : Module A (DerivationExtension δ M) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by
    ext
    · simp only [fst_smul, snd_smul, derivationLieAlgebra.leibniz, add_smul, mul_smul, smul_add]
      abel
    · simp [mul_smul]
  smul_zero a := by ext <;> simp
  smul_add a x y := by
    ext
    · simp only [fst_smul, fst_add, snd_add, smul_add]
      abel
    · simp [smul_add]
  add_smul a b x := by
    ext
    · simp only [fst_smul, fst_add, map_add, add_smul]
      abel
    · simp [add_smul]
  zero_smul x := by ext <;> simp

end Module

section Maps

variable (δ : derivationLieAlgebra R A) (M : Type v) [AddCommGroup M] [Module A M]

/-- The inclusion $`u \mapsto (u, 0)` of the submodule {lean}`M` into $`E_{\delta}(M)`. -/
def inlHom : M →ₗ[A] DerivationExtension δ M where
  toFun u := ⟨u, 0⟩
  map_add' u u' := by ext <;> simp
  map_smul' a u := by ext <;> simp

@[simp]
theorem fst_inlHom (u : M) : (inlHom δ M u).fst = u :=
  (rfl)

@[simp]
theorem snd_inlHom (u : M) : (inlHom δ M u).snd = 0 :=
  (rfl)

/-- The projection $`(u, v) \mapsto v` of $`E_{\delta}(M)` onto the quotient {lean}`M`. -/
def sndHom : DerivationExtension δ M →ₗ[A] M where
  toFun := snd
  map_add' := snd_add
  map_smul' := snd_smul

@[simp]
theorem sndHom_apply (x : DerivationExtension δ M) : sndHom δ M x = x.snd :=
  (rfl)

theorem inlHom_injective : Function.Injective (inlHom δ M) :=
  fun _ _ h => congrArg fst h

theorem sndHom_surjective : Function.Surjective (sndHom δ M) :=
  fun v => ⟨⟨0, v⟩, (rfl)⟩

@[simp]
theorem sndHom_comp_inlHom : sndHom δ M ∘ₗ inlHom δ M = 0 :=
  LinearMap.ext fun _ => (rfl)

/-- $`E_{\delta}(M)` is an extension of {lean}`M` by {lean}`M`: the kernel of the projection is the
image of the inclusion. -/
theorem exact_inlHom_sndHom : Function.Exact (inlHom δ M) (sndHom δ M) := by
  intro x
  refine ⟨fun hx => ⟨x.fst, ?_⟩, ?_⟩
  · ext
    · simp
    · simpa using hx.symm
  · rintro ⟨u, rfl⟩
    simp

variable {δ M} {N : Type w} [AddCommGroup N] [Module A N]

/-- The functoriality of $`E_{\delta}(-)`: a linear map {lean}`f` acts coordinatewise. -/
def map (f : M →ₗ[A] N) : DerivationExtension δ M →ₗ[A] DerivationExtension δ N where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp

@[simp]
theorem fst_map (f : M →ₗ[A] N) (x : DerivationExtension δ M) : (map f x).fst = f x.fst :=
  (rfl)

@[simp]
theorem snd_map (f : M →ₗ[A] N) (x : DerivationExtension δ M) : (map f x).snd = f x.snd :=
  (rfl)

@[simp]
theorem map_id : map (δ := δ) (LinearMap.id : M →ₗ[A] M) = LinearMap.id :=
  (rfl)

theorem map_comp {P : Type*} [AddCommGroup P] [Module A P] (f : M →ₗ[A] N) (g : N →ₗ[A] P) :
    map (δ := δ) (g ∘ₗ f) = map g ∘ₗ map f :=
  (rfl)

theorem map_comp_inlHom (f : M →ₗ[A] N) : map f ∘ₗ inlHom δ M = inlHom δ N ∘ₗ f := by
  ext u <;> simp

theorem sndHom_comp_map (f : M →ₗ[A] N) : sndHom δ N ∘ₗ map f = f ∘ₗ sndHom δ M :=
  (rfl)

end Maps

section Congr

variable {δ η θ : derivationLieAlgebra R A}
  {M : Type*} [AddCommGroup M] [Module A M]
  (h : ∀ (a : A) (m : M), (δ : Module.End R A) a • m = (η : Module.End R A) a • m)

/-- When the two derivations act identically on {lean}`M`, the coordinate identification of their
self-extensions is {lean}`A`-linear. The derivations themselves need not agree. -/
def congr : DerivationExtension δ M ≃ₗ[A] DerivationExtension η M where
  toEquiv := (equivProd δ M).trans (equivProd η M).symm
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp [h]

@[simp]
theorem fst_congr (x : DerivationExtension δ M) : (congr h x).fst = x.fst :=
  (rfl)

@[simp]
theorem snd_congr (x : DerivationExtension δ M) : (congr h x).snd = x.snd :=
  (rfl)

@[simp]
theorem congr_symm : (congr h).symm = congr (fun a m => (h a m).symm) := by
  simp [congr]

@[simp]
theorem congr_refl (δ : derivationLieAlgebra R A) :
    congr (δ := δ) (η := δ) (fun _ (_ : M) => rfl) = LinearEquiv.refl A _ := by
  ext <;> simp

/-- Passing between three representatives is independent of the intermediate one. -/
@[simp]
theorem congr_trans
    (h' : ∀ (a : A) (m : M), (η : Module.End R A) a • m = (θ : Module.End R A) a • m) :
    (congr h).trans (congr h') = congr (fun a m => (h a m).trans (h' a m)) := by
  ext <;> simp

/-- Coordinate identification fixes the included submodule. -/
@[simp]
theorem congr_comp_inlHom : (congr h).toLinearMap ∘ₗ inlHom δ M = inlHom η M := by
  ext <;> simp

/-- Coordinate identification induces the identity on the quotient. -/
@[simp]
theorem sndHom_comp_congr : sndHom η M ∘ₗ (congr h).toLinearMap = sndHom δ M := by
  ext
  simp

/-- Coordinate identifications commute with module maps when the two derivations act
identically on both the source and the target. -/
theorem map_comp_congr {N : Type*} [AddCommGroup N] [Module A N]
    (h' : ∀ (a : A) (n : N), (δ : Module.End R A) a • n = (η : Module.End R A) a • n)
    (f : M →ₗ[A] N) : map f ∘ₗ (congr h).toLinearMap = (congr h').toLinearMap ∘ₗ map f := by
  ext <;> simp

end Congr

section Inner

variable {δ δ' δ'' : derivationLieAlgebra R A} {b b' : A} (M : Type v) [AddCommGroup M]
  [Module A M]

/-- Changing a derivation by an inner derivation does not change its self-extension: when
$`\delta' = \delta + ad b`, the map $`(u, v) \mapsto (u + b \cdot v, v)` is an isomorphism
$`E_{\delta}(M) \simeq E_{\delta}'(M)`. -/
def innerEquiv (h : δ' = δ + innerDerivation R b) :
    DerivationExtension δ M ≃ₗ[A] DerivationExtension δ' M where
  toFun x := ⟨x.fst + b • x.snd, x.snd⟩
  invFun x := ⟨x.fst - b • x.snd, x.snd⟩
  map_add' x y := by
    ext
    · simp only [fst_add, snd_add, smul_add]
      abel
    · simp
  map_smul' a x := by
    have hδ' : (δ' : Module.End R A) a = (δ : Module.End R A) a + (b * a - a * b) := by
      simp [h, Ring.lie_def]
    ext
    · simp only [fst_smul, snd_smul, RingHom.id_apply, hδ', add_smul, sub_smul, mul_smul,
        smul_add]
      abel
    · simp
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

@[simp]
theorem fst_innerEquiv (h : δ' = δ + innerDerivation R b) (x : DerivationExtension δ M) :
    (innerEquiv M h x).fst = x.fst + b • x.snd :=
  (rfl)

@[simp]
theorem snd_innerEquiv (h : δ' = δ + innerDerivation R b) (x : DerivationExtension δ M) :
    (innerEquiv M h x).snd = x.snd :=
  (rfl)

@[simp]
theorem fst_innerEquiv_symm (h : δ' = δ + innerDerivation R b) (x : DerivationExtension δ' M) :
    ((innerEquiv M h).symm x).fst = x.fst - b • x.snd :=
  (rfl)

@[simp]
theorem snd_innerEquiv_symm (h : δ' = δ + innerDerivation R b) (x : DerivationExtension δ' M) :
    ((innerEquiv M h).symm x).snd = x.snd :=
  (rfl)

/-- The comparison {name}`innerEquiv` restricts to the identity on the submodule {lean}`M`. -/
@[simp]
theorem innerEquiv_comp_inlHom (h : δ' = δ + innerDerivation R b) :
    (innerEquiv M h : DerivationExtension δ M →ₗ[A] DerivationExtension δ' M) ∘ₗ inlHom δ M =
      inlHom δ' M := by
  ext u <;> simp

/-- The comparison {name}`innerEquiv` induces the identity on the quotient {lean}`M`. -/
@[simp]
theorem sndHom_comp_innerEquiv (h : δ' = δ + innerDerivation R b) :
    sndHom δ' M ∘ₗ (innerEquiv M h : DerivationExtension δ M →ₗ[A] DerivationExtension δ' M) =
      sndHom δ M :=
  (rfl)

/-- The comparison {name}`innerEquiv` is natural in {lean}`M`. -/
theorem map_comp_innerEquiv {N : Type w} [AddCommGroup N] [Module A N]
    (h : δ' = δ + innerDerivation R b) (f : M →ₗ[A] N) :
    map f ∘ₗ (innerEquiv M h : DerivationExtension δ M →ₗ[A] DerivationExtension δ' M) =
      (innerEquiv N h : DerivationExtension δ N →ₗ[A] DerivationExtension δ' N) ∘ₗ map f := by
  ext x <;> simp

/-- The comparison for the zero inner derivation is the identity. -/
@[simp]
theorem innerEquiv_zero (h : δ = δ + innerDerivation R (0 : A)) :
    innerEquiv M h = LinearEquiv.refl A (DerivationExtension δ M) := by
  ext x <;> simp

/-- The comparisons for {lean}`b` and {lean}`b'` compose to the comparison for $`b + b'`. -/
theorem innerEquiv_trans (h : δ' = δ + innerDerivation R b) (h' : δ'' = δ' + innerDerivation R b') :
    (innerEquiv M h).trans (innerEquiv M h') =
      innerEquiv M (b := b + b') (by rw [h', h, map_add, add_assoc]) := by
  ext x <;> simp [add_smul, add_assoc]

/-- The inverse of the comparison for {lean}`b` is the comparison for $`-b`. -/
theorem innerEquiv_symm (h : δ' = δ + innerDerivation R b) :
    (innerEquiv M h).symm = innerEquiv M (b := -b) (by rw [h, map_neg, add_neg_cancel_right]) := by
  ext x <;> simp [sub_eq_add_neg]

end Inner

section ShortComplex

variable (δ : derivationLieAlgebra R A) (M : ModuleCat.{v} A)

/-- The self-extension $`0 \to M \to E_{\delta}(M) \to M \to 0`, as a short complex in
{lean}`ModuleCat A`. -/
@[expose, simps]
def shortComplex : ShortComplex (ModuleCat.{v} A) where
  X₁ := M
  X₂ := ModuleCat.of A (DerivationExtension δ M)
  X₃ := M
  f := ModuleCat.ofHom (inlHom δ M)
  g := ModuleCat.ofHom (sndHom δ M)
  zero := ModuleCat.hom_ext (sndHom_comp_inlHom δ M)

/-- The self-extension of {lean}`M` attached to a derivation is a short exact sequence. -/
theorem shortExact_shortComplex : (shortComplex δ M).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (exact_inlHom_sndHom δ M) (inlHom_injective δ M)
    (sndHom_surjective δ M)

/-- The self-extension $`0 \to M \to E_{\delta}(M) \to M \to 0`, as a functor of $`M`. -/
@[expose, simps]
def functor : ModuleCat.{v} A ⥤ ShortComplex (ModuleCat.{v} A) where
  obj M := shortComplex δ M
  map f :=
    { τ₁ := f
      τ₂ := ModuleCat.ofHom (map f.hom)
      τ₃ := f
      comm₁₂ := ModuleCat.hom_ext (map_comp_inlHom (δ := δ) f.hom).symm
      comm₂₃ := ModuleCat.hom_ext (sndHom_comp_map (δ := δ) f.hom) }

variable {δ} {δ' : derivationLieAlgebra R A} {b : A}

/-- When $`\delta' = \delta + ad b`, the self-extensions attached to {lean}`δ` and {lean}`δ'` are
isomorphic as extensions, naturally in $`M`: the isomorphism is {name}`innerEquiv` in the middle and
the identity on both ends. -/
def functorInnerIso (h : δ' = δ + innerDerivation R b) : functor δ ≅ functor δ' :=
  NatIso.ofComponents
    (fun M => ShortComplex.isoMk (Iso.refl _) (innerEquiv M h).toModuleIso (Iso.refl _)
      (ModuleCat.hom_ext (innerEquiv_comp_inlHom M h).symm)
      (ModuleCat.hom_ext (sndHom_comp_innerEquiv M h)))
    (fun f => by
      ext : 1
      · exact (Category.comp_id f).trans (Category.id_comp f).symm
      · exact ModuleCat.hom_ext (map_comp_innerEquiv _ h f.hom).symm
      · exact (Category.comp_id f).trans (Category.id_comp f).symm)

@[simp]
theorem functorInnerIso_hom_app_τ₂ (h : δ' = δ + innerDerivation R b) :
    ((functorInnerIso h).hom.app M).τ₂ = ModuleCat.ofHom (innerEquiv M h).toLinearMap :=
  (rfl)

@[simp]
theorem functorInnerIso_hom_app_τ₁ (h : δ' = δ + innerDerivation R b) :
    ((functorInnerIso h).hom.app M).τ₁ = 𝟙 M :=
  (rfl)

@[simp]
theorem functorInnerIso_hom_app_τ₃ (h : δ' = δ + innerDerivation R b) :
    ((functorInnerIso h).hom.app M).τ₃ = 𝟙 M :=
  (rfl)

@[simp]
theorem functorInnerIso_inv_app_τ₂ (h : δ' = δ + innerDerivation R b) :
    ((functorInnerIso h).inv.app M).τ₂ = ModuleCat.ofHom (innerEquiv M h).symm.toLinearMap :=
  (rfl)

@[simp]
theorem functorInnerIso_inv_app_τ₁ (h : δ' = δ + innerDerivation R b) :
    ((functorInnerIso h).inv.app M).τ₁ = 𝟙 M :=
  (rfl)

@[simp]
theorem functorInnerIso_inv_app_τ₃ (h : δ' = δ + innerDerivation R b) :
    ((functorInnerIso h).inv.app M).τ₃ = 𝟙 M :=
  (rfl)

end ShortComplex

end DerivationExtension

section Discrete

variable [TopologicalSpace A] {δ : derivationLieAlgebra R A}

/-- The self-extension of a discrete module along a continuous derivation is discrete. -/
theorem discreteModules_derivationExtension (hδ : Continuous (δ : Module.End R A))
    {M : ModuleCat.{v} A} (hM : discreteModules A M) :
    discreteModules A (ModuleCat.of A (DerivationExtension δ M)) := by
  rw [discreteModules_iff_isOpen]
  intro x y
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have hfst : Continuous fun a : A => a • x.fst + (δ : Module.End R A) a • x.snd :=
    (discreteModules_iff.1 hM x.fst).add ((discreteModules_iff.1 hM x.snd).comp hδ)
  have : {a : A | a • x = y} =
      (fun a : A => a • x.fst + (δ : Module.End R A) a • x.snd) ⁻¹' {y.fst} ∩
        {a | a • x.snd = y.snd} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      DerivationExtension.ext_iff, DerivationExtension.fst_smul, DerivationExtension.snd_smul]
  rw [this]
  exact (hfst.isOpen_preimage _ (isOpen_discrete _)).inter
    (discreteModules_iff_isOpen.1 hM x.snd y.snd)

namespace DerivationExtension

variable {δ' : derivationLieAlgebra R A}
  (hδ : Continuous (δ : Module.End R A)) (hδ' : Continuous (δ' : Module.End R A))
  (M : (discreteModules.{v} A).FullSubcategory)

/-- For a continuous derivation {lean}`δ` and a discrete module {lean}`M`, the self-extension
$`0 \to M \to E_{\delta}(M) \to M \to 0`, as a short complex in the category of discrete modules. -/
@[expose, simps]
def discreteShortComplex : ShortComplex (discreteModules.{v} A).FullSubcategory where
  X₁ := M
  X₂ := ⟨ModuleCat.of A (DerivationExtension δ M.obj),
    discreteModules_derivationExtension hδ M.property⟩
  X₃ := M
  f := ObjectProperty.homMk (shortComplex δ M.obj).f
  g := ObjectProperty.homMk (shortComplex δ M.obj).g
  zero := InducedCategory.hom_ext (shortComplex δ M.obj).zero

/-- The inclusion of discrete modules sends {name}`discreteShortComplex` to {name}`shortComplex`. -/
@[simp]
theorem discreteShortComplex_map_ι :
    (discreteShortComplex hδ M).map (discreteModules.{v} A).ι = shortComplex δ M.obj :=
  (rfl)

/-- The self-extension of a discrete module along a continuous derivation is short exact in the
category of discrete modules. -/
theorem shortExact_discreteShortComplex : (discreteShortComplex hδ M).ShortExact :=
  ShortExact.reflects_shortExact_of_faithful (discreteModules.{v} A).ι
    (by simpa using shortExact_shortComplex δ M.obj)

section IsoMk

variable (e : DerivationExtension δ M.obj ≃ₗ[A] DerivationExtension δ' M.obj)
  (hi : e.toLinearMap ∘ₗ inlHom δ M.obj = inlHom δ' M.obj)
  (hp : sndHom δ' M.obj ∘ₗ e.toLinearMap = sndHom δ M.obj)

/-- A linear equivalence of the middle terms commuting with inclusion and projection gives
an isomorphism of the discrete short complexes fixing both endpoints. -/
def discreteShortComplexIsoMk : discreteShortComplex hδ M ≅ discreteShortComplex hδ' M :=
  ShortComplex.isoMk (Iso.refl _)
    (ObjectProperty.isoMk (discreteModules A) e.toModuleIso) (Iso.refl _)
    -- Normalize the dependent endpoints before reducing the squares to linear maps.
    (by
      dsimp only [discreteShortComplex]
      rw [Iso.refl_hom, Category.id_comp]
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      simp [hi])
    (by
      dsimp only [discreteShortComplex]
      rw [Iso.refl_hom, Category.comp_id]
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      simp [hp])

@[simp]
theorem discreteShortComplexIsoMk_hom_τ₁ :
    (discreteShortComplexIsoMk hδ hδ' M e hi hp).hom.τ₁ = 𝟙 M := (rfl)

@[simp]
theorem discreteShortComplexIsoMk_hom_τ₂ :
    (discreteShortComplexIsoMk hδ hδ' M e hi hp).hom.τ₂ =
      ObjectProperty.homMk (ModuleCat.ofHom e.toLinearMap) := (rfl)

@[simp]
theorem discreteShortComplexIsoMk_hom_τ₃ :
    (discreteShortComplexIsoMk hδ hδ' M e hi hp).hom.τ₃ = 𝟙 M := (rfl)

@[simp]
theorem discreteShortComplexIsoMk_inv_τ₁ :
    (discreteShortComplexIsoMk hδ hδ' M e hi hp).inv.τ₁ = 𝟙 M := (rfl)

@[simp]
theorem discreteShortComplexIsoMk_inv_τ₂ :
    (discreteShortComplexIsoMk hδ hδ' M e hi hp).inv.τ₂ =
      ObjectProperty.homMk (ModuleCat.ofHom e.symm.toLinearMap) := (rfl)

@[simp]
theorem discreteShortComplexIsoMk_inv_τ₃ :
    (discreteShortComplexIsoMk hδ hδ' M e hi hp).inv.τ₃ = 𝟙 M := (rfl)

variable {hδ hδ' M e hi hp}

/-- The identity on the middle term induces the identity on the short complex. -/
theorem discreteShortComplexIsoMk_eq_refl
    {f : DerivationExtension δ M.obj ≃ₗ[A] DerivationExtension δ M.obj}
    {hi hp} (hf : f = LinearEquiv.refl A _) :
    discreteShortComplexIsoMk hδ hδ M f hi hp = Iso.refl _ := by
  ext : 2
  · simp [discreteShortComplex]
  · rw [discreteShortComplexIsoMk_hom_τ₂, hf, Iso.refl_hom, ShortComplex.id_τ₂]
    dsimp only [discreteShortComplex]
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    simp only [LinearEquiv.refl_toLinearMap, ObjectProperty.FullSubcategory.id_hom,
      ModuleCat.hom_id]
    exact ConcreteCategory.hom_ofHom (C := ModuleCat A) _
  · simp [discreteShortComplex]

/-- Composition of comparisons fixing the endpoints is determined by the middle terms. -/
theorem discreteShortComplexIsoMk_trans {δ'' : derivationLieAlgebra R A}
    {hδ'' : Continuous (δ'' : Module.End R A)}
    {f : DerivationExtension δ' M.obj ≃ₗ[A] DerivationExtension δ'' M.obj}
    {g : DerivationExtension δ M.obj ≃ₗ[A] DerivationExtension δ'' M.obj}
    {hfi hfp hgi hgp} (he : e.trans f = g) :
    discreteShortComplexIsoMk hδ hδ' M e hi hp ≪≫ discreteShortComplexIsoMk hδ' hδ'' M f hfi hfp =
      discreteShortComplexIsoMk hδ hδ'' M g hgi hgp := by
  ext : 2
  · simp only [Iso.trans_hom, ShortComplex.comp_τ₁, discreteShortComplexIsoMk_hom_τ₁]
    exact Category.id_comp _
  · simp only [Iso.trans_hom, ShortComplex.comp_τ₂, discreteShortComplexIsoMk_hom_τ₂]
    dsimp only [discreteShortComplex]
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    -- The underlying maps compose in the order of `LinearEquiv.trans`.
    simp only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp]
    exact congrArg LinearEquiv.toLinearMap he
  · simp only [Iso.trans_hom, ShortComplex.comp_τ₃, discreteShortComplexIsoMk_hom_τ₃]
    exact Category.id_comp _

/-- Inverting the middle equivalence inverts the comparison of short complexes. -/
theorem discreteShortComplexIsoMk_symm
    {f : DerivationExtension δ' M.obj ≃ₗ[A] DerivationExtension δ M.obj}
    {hfi hfp} (he : e.symm = f) :
    (discreteShortComplexIsoMk hδ hδ' M e hi hp).symm =
      discreteShortComplexIsoMk hδ' hδ M f hfi hfp := by
  ext : 2
  · rw [Iso.symm_hom, discreteShortComplexIsoMk_inv_τ₁, discreteShortComplexIsoMk_hom_τ₁]
  · rw [Iso.symm_hom, discreteShortComplexIsoMk_inv_τ₂, discreteShortComplexIsoMk_hom_τ₂, he]
  · rw [Iso.symm_hom, discreteShortComplexIsoMk_inv_τ₃, discreteShortComplexIsoMk_hom_τ₃]

end IsoMk

variable (h : ∀ (a : A) (m : M.obj), (δ : Module.End R A) a • m = (δ' : Module.End R A) a • m)

/-- For continuous derivations acting identically on {lean}`M`, the coordinate identification
is an isomorphism of discrete short complexes fixing both endpoints. -/
def discreteCongrIso : discreteShortComplex hδ M ≅ discreteShortComplex hδ' M :=
  discreteShortComplexIsoMk hδ hδ' M (congr h) (congr_comp_inlHom h) (sndHom_comp_congr h)

-- These are the components supplied to `discreteShortComplexIsoMk`, in both directions.
@[simp]
theorem discreteCongrIso_hom_τ₁ : (discreteCongrIso hδ hδ' M h).hom.τ₁ = 𝟙 M :=
  (rfl)

@[simp]
theorem discreteCongrIso_hom_τ₂ : (discreteCongrIso hδ hδ' M h).hom.τ₂ =
    ObjectProperty.homMk (ModuleCat.ofHom (congr h).toLinearMap) :=
  (rfl)

@[simp]
theorem discreteCongrIso_hom_τ₃ : (discreteCongrIso hδ hδ' M h).hom.τ₃ = 𝟙 M :=
  (rfl)

@[simp]
theorem discreteCongrIso_inv_τ₁ : (discreteCongrIso hδ hδ' M h).inv.τ₁ = 𝟙 M :=
  (rfl)

@[simp]
theorem discreteCongrIso_inv_τ₂ : (discreteCongrIso hδ hδ' M h).inv.τ₂ =
    ObjectProperty.homMk (ModuleCat.ofHom (congr h).symm.toLinearMap) :=
  (rfl)

@[simp]
theorem discreteCongrIso_inv_τ₃ : (discreteCongrIso hδ hδ' M h).inv.τ₃ = 𝟙 M :=
  (rfl)

/-- Comparing a representative with itself gives the identity of its short complex. -/
@[simp]
theorem discreteCongrIso_refl :
    discreteCongrIso hδ hδ M (fun _ _ => rfl) = Iso.refl _ := by
  apply discreteShortComplexIsoMk_eq_refl
  exact congr_refl δ

/-- The composite comparison is independent of the intermediate representative. -/
@[simp]
theorem discreteCongrIso_trans {δ'' : derivationLieAlgebra R A}
    (hδ'' : Continuous (δ'' : Module.End R A))
    (h' : ∀ (a : A) (m : M.obj), (δ' : Module.End R A) a • m = (δ'' : Module.End R A) a • m) :
    discreteCongrIso hδ hδ' M h ≪≫ discreteCongrIso hδ' hδ'' M h' =
      discreteCongrIso hδ hδ'' M (fun a m => (h a m).trans (h' a m)) := by
  apply discreteShortComplexIsoMk_trans
  exact congr_trans h h'

/-- Reversing the coordinate comparison gives its inverse. -/
@[simp]
theorem discreteCongrIso_symm :
    (discreteCongrIso hδ hδ' M h).symm = discreteCongrIso hδ' hδ M (fun a m => (h a m).symm) := by
  apply discreteShortComplexIsoMk_symm
  exact congr_symm h

end DerivationExtension

end Discrete

end TauCeti
