/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.LinearAlgebra.LinearMap.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition and functorial maps for multilinear maps

Given a chain of $`R`-bilinear maps $`b(j)` from $`S(j)` and $`M(j)` to $`M(j + 1)` over a
commutative semiring $`R`, composing the first $`j` steps yields the $`R`-multilinear map
{forward}`TauCeti.MultilinearMap.compUpTo` $`b\ j` from the family $`(S(i))_{i < j}` to the
$`R`-linear maps from $`M(0)` to $`M(j)`, sending $`f` to
$`b(j - 1)(f(j - 1)) \circ \cdots \circ b(0)(f(0))`.

The module also bundles simultaneous precomposition in every argument and postcomposition in the
codomain as {forward}`TauCeti.MultilinearMap.mapLinearMap`.

## Main definitions and results

* {forward}`TauCeti.MultilinearMap.mapLinearMap`: precompose every argument and postcompose the
  value, bundled as a linear map between spaces of multilinear maps.
* {forward}`TauCeti.MultilinearMap.mapLinearMap_apply`,
  {forward}`TauCeti.MultilinearMap.mapLinearMap_id`,
  {forward}`TauCeti.MultilinearMap.mapLinearMap_comp`: evaluation, identity, and composition laws.
* {forward}`TauCeti.MultilinearMap.mapLinearMap_id_eq_compMultilinearMapₗ`,
  {forward}`TauCeti.MultilinearMap.mapLinearMap_add`,
  {forward}`TauCeti.MultilinearMap.mapLinearMap_smul`: postcomposition by an output map and
  linearity in that output map.
* {forward}`TauCeti.MultilinearMap.compUpTo`: the $`j`-step multilinear composite built recursively
  via {name}`MultilinearMap.constOfIsEmpty` and {name}`MultilinearMap.uncurryRight`.
* {forward}`TauCeti.MultilinearMap.compUpTo_zero`, {forward}`TauCeti.MultilinearMap.compUpTo_succ`:
  evaluation at length $`0` and length $`j + 1`.
* {forward}`TauCeti.MultilinearMap.compUpTo_nat`: agreement with {name}`LinearMap.compUpTo` on the
  restriction of an $`\mathbb{N}`-indexed sequence.
* {forward}`TauCeti.MultilinearMap.compUpTo_comp`: precomposition with a family of linear maps
  $`t(i)`.
* {forward}`TauCeti.MultilinearMap.compUpTo_intertwine`: stagewise equivariance along intertwining
  maps $`a(j)`, $`R`-linear maps from $`M(j)` to $`M'(j)`, and $`t(i)`, $`R`-linear maps from
  $`S(i)` to $`S'(i)`.

## Provenance

Factored out of the tensor-chain lift adapted from grh-lean
([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026 Anthropic PBC),
the file grh/src/Lib/General/LinearAlgebra/TensorChains.lean, and built directly from Mathlib's
{name}`MultilinearMap.constOfIsEmpty` and {name}`MultilinearMap.uncurryRight`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

namespace TauCeti.MultilinearMap

variable {R : Type*} [CommSemiring R]
  {S : ℕ → Type*} [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
  {S' : ℕ → Type*} [∀ j, AddCommMonoid (S' j)] [∀ j, Module R (S' j)]
  {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
  {M' : ℕ → Type*} [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]

section MapLinearMap

variable {ι : Type*}
  {A B C : ι → Type*}
  [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
  [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)]
  [∀ i, AddCommMonoid (C i)] [∀ i, Module R (C i)]
  {X Y Z : Type*}
  [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]
  [AddCommMonoid Z] [Module R Z]

/-- Precompose every argument of a multilinear map with $`\varphi i` and postcompose its value with
{lean}`f`, bundled as a linear map between spaces of multilinear maps. -/
def mapLinearMap (φ : ∀ i, A i →ₗ[R] B i) (f : Y →ₗ[R] X) :
    ((∀ i, B i) →ₘₗ[R] Y) →ₗ[R] ((∀ i, A i) →ₘₗ[R] X) :=
  MultilinearMap.compLinearMapₗ φ ∘ₗ f.compMultilinearMapₗ R

/-- {name}`mapLinearMap` applies the input maps to the arguments and the output map to the value. -/
@[simp]
theorem mapLinearMap_apply (φ : ∀ i, A i →ₗ[R] B i) (f : Y →ₗ[R] X)
    (ψ : (∀ i, B i) →ₘₗ[R] Y) (a : ∀ i, A i) :
    mapLinearMap φ f ψ a = f (ψ (fun i ↦ φ i (a i))) :=
  (rfl)

/-- Identity maps induce the identity on multilinear maps. -/
@[simp]
theorem mapLinearMap_id :
    mapLinearMap (fun i : ι ↦ (LinearMap.id : A i →ₗ[R] A i))
      (LinearMap.id : X →ₗ[R] X) = LinearMap.id :=
  (rfl)

/-- Pre- and postcomposition of multilinear maps is functorial. -/
theorem mapLinearMap_comp (χ : ∀ i, B i →ₗ[R] C i) (φ : ∀ i, A i →ₗ[R] B i)
    (f : Y →ₗ[R] X) (g : Z →ₗ[R] Y) :
    mapLinearMap (fun i ↦ (χ i).comp (φ i)) (f ∘ₗ g) =
      mapLinearMap φ f ∘ₗ mapLinearMap χ g :=
  (rfl)

/-- With identity input maps, {name}`mapLinearMap` is postcomposition with {lean}`f`. -/
theorem mapLinearMap_id_eq_compMultilinearMapₗ (f : Y →ₗ[R] X) :
    mapLinearMap (fun i : ι ↦ (LinearMap.id : A i →ₗ[R] A i)) f =
      f.compMultilinearMapₗ R :=
  LinearMap.ext fun _ ↦ MultilinearMap.ext fun _ ↦ (rfl)

/-- {name}`mapLinearMap` is additive in its output map. -/
theorem mapLinearMap_add (φ : ∀ i, A i →ₗ[R] B i) (f g : Y →ₗ[R] X) :
    mapLinearMap φ (f + g) = mapLinearMap φ f + mapLinearMap φ g :=
  LinearMap.ext fun _ ↦ MultilinearMap.ext fun _ ↦ (rfl)

/-- {name}`mapLinearMap` is {lean}`R`-linear in its output map. -/
theorem mapLinearMap_smul (φ : ∀ i, A i →ₗ[R] B i) (c : R) (f : Y →ₗ[R] X) :
    mapLinearMap φ (c • f) = c • mapLinearMap φ f :=
  LinearMap.ext fun _ ↦ MultilinearMap.ext fun _ ↦ (rfl)

end MapLinearMap

/-- For bilinear steps {lean}`b j : S j →ₗ[R] M j →ₗ[R] M (j + 1)`, the multilinear map sending
$`f \in \prod_{i : \operatorname{Fin}(j)} S(i)` to the composite
$`b(j - 1)(f(j - 1)) \circ \cdots \circ b(0)(f(0))`. -/
def compUpTo (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) :
    ∀ j : ℕ, (Π i : Fin j, S i) →ₘₗ[R] (M 0 →ₗ[R] M j)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) (fun i : Fin 0 ↦ S i) LinearMap.id
  | j + 1 =>
    ((((LinearMap.llcomp R (M 0) (M j) (M (j + 1))).comp (b j)).flip).compMultilinearMap
      (compUpTo b j)).uncurryRight

/-- At length $`0`, {name}`compUpTo` evaluates to {name}`LinearMap.id`. -/
@[simp]
theorem compUpTo_zero (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (f : ∀ i : Fin 0, S i) :
    compUpTo b 0 f = LinearMap.id := by
  rw [compUpTo, MultilinearMap.constOfIsEmpty_apply, Function.const_apply]

/-- At length $`j + 1`, {name}`compUpTo` composes {lean}`b j (f (Fin.last j))` with the
{lean}`j`-step composite on {forward_lean}`f ∘ Fin.castSucc`. -/
@[simp]
theorem compUpTo_succ (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (j : ℕ)
    (f : ∀ i : Fin (j + 1), S i) :
    compUpTo b (j + 1) f =
      b j (f (Fin.last j)) ∘ₗ compUpTo b j (fun k : Fin j ↦ f k.castSucc) := by
  simp only [compUpTo, MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.llcomp_apply', Fin.init_def]

/-- On the restriction of a sequence {lean}`f : ∀ i : ℕ, S i` to {lean}`Fin j`, {name}`compUpTo`
agrees with {name}`LinearMap.compUpTo`. -/
@[simp]
theorem compUpTo_nat (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1)) (f : ∀ i : ℕ, S i) (j : ℕ) :
    compUpTo b j (fun i : Fin j ↦ f i) = LinearMap.compUpTo (fun i ↦ b i (f i)) j := by
  induction j with
  | zero => rw [compUpTo_zero, LinearMap.compUpTo_zero]
  | succ j ih =>
    simp only [compUpTo_succ, LinearMap.compUpTo_succ, Fin.val_last, Fin.val_castSucc, ← ih]

/-- Precomposing {name}`compUpTo` with a family of linear maps
$`t(i)`, an element of {lean}`∀ i, S i →ₗ[R] S' i`. -/
theorem compUpTo_comp (b : ∀ j : ℕ, S' j →ₗ[R] M j →ₗ[R] M (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (j : ℕ) (f : ∀ i : Fin j, S i) :
    compUpTo b j (fun i : Fin j ↦ t i (f i)) = compUpTo (fun i ↦ b i ∘ₗ t i) j f := by
  induction j with
  | zero => simp [compUpTo_zero]
  | succ j ih =>
    simp only [compUpTo_succ, Fin.val_last, Fin.val_castSucc, LinearMap.comp_apply, ih]

/-- Stagewise equivariance: if $`a(i + 1) \circ b(i)(f(i)) = b'(i)(t(i)(f(i))) \circ a(i)` for every
$`i` in {lean}`Fin j`, then
{lean}`a j ∘ₗ compUpTo b j f = compUpTo b' j (fun i ↦ t i (f i)) ∘ₗ a 0`. -/
theorem compUpTo_intertwine (b : ∀ j : ℕ, S j →ₗ[R] M j →ₗ[R] M (j + 1))
    (b' : ∀ j : ℕ, S' j →ₗ[R] M' j →ₗ[R] M' (j + 1))
    (t : ∀ j : ℕ, S j →ₗ[R] S' j) (a : ∀ j : ℕ, M j →ₗ[R] M' j)
    (j : ℕ) (f : ∀ i : Fin j, S i)
    (h : ∀ i : Fin j, a (i + 1) ∘ₗ b i (f i) = b' i (t i (f i)) ∘ₗ a i) :
    a j ∘ₗ compUpTo b j f = compUpTo b' j (fun i : Fin j ↦ t i (f i)) ∘ₗ a 0 := by
  induction j with
  | zero => simp [compUpTo_zero]
  | succ j ih =>
    simp only [compUpTo_succ, Fin.val_last, Fin.val_castSucc]
    have hlast := h (Fin.last j)
    simp only [Fin.val_last] at hlast
    rw [← LinearMap.comp_assoc, hlast, LinearMap.comp_assoc,
      ih (fun k : Fin j ↦ f k.castSucc)
        (fun k ↦ by simpa only [Fin.val_castSucc] using h k.castSucc),
      ← LinearMap.comp_assoc]

end TauCeti.MultilinearMap
