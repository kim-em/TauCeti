/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.Unitary
import TauCeti.Algebra.Star.StarAlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\star`-algebra homomorphisms and equivalences on Pi types

Single-factor inclusions into dependent products of non-unital $`\star`-algebras and
$`\star`-algebra equivalences for products indexed by a {name}`Unique` type:

* {forward}`NonUnitalStarAlgHom.single`: the single-coordinate inclusion from $`A(i)` to
  $`\prod_j A(j)` (a non-unital $`\star`-algebra homomorphism over $`R`) sending $`x` to
  the vector with $`x` in coordinate $`i` and $`0` elsewhere ({name}`Pi.single`).
* {forward}`StarAlgEquiv.funUnique`: the $`\star`-algebra equivalence between $`\iota \to A` and
  $`A` over $`R` for {forward_lean}`[Unique ι]`, built from {name}`AlgEquiv.funUnique`.
* {forward}`NonUnitalStarAlgHom.singleFunUnique`: the single-coordinate inclusion
  $`(\iota' \to A(i)) \to_{\star\mathrm{na}}[R] \prod_j A(j)` from a {name}`Unique`-indexed
  copy of factor $`A(i)`.
* {forward}`NonUnitalStarAlgHom.funUniqueEquiv` and {forward}`StarAlgHom.funUniqueEquiv`: the
  equivalences
  $`((\iota \to A) \to_{\star\mathrm{na}}[R] (\kappa \to B))
  \simeq (A \to_{\star\mathrm{na}}[R] B)` and
  $`((\iota \to A) \to_{\star\mathrm{a}}[R] (\kappa \to B))
  \simeq (A \to_{\star\mathrm{a}}[R] B)` for $`\iota` and $`\kappa` with {name}`Unique`
  instances, together with application, composition, injectivity, and unitary conjugacy transport
  lemmas.

For vectors over a commutative star semiring, composing with {name}`starRingEnd` is taking the
{name}`star` ({forward}`TauCeti.starRingEnd_comp_eq_star`:
$`\operatorname{starRingEnd}(S) \circ v = \operatorname{star}(v)`), so lemmas stated for a ring
homomorphism $`\sigma` and vectors $`\sigma \circ v` apply to conjugated vectors.
-/

public section

namespace TauCeti

/-- Composing a vector with {name}`starRingEnd` is taking its {name}`star`.

Use this bridge explicitly: as a global simp rule it would rewrite
$`\operatorname{conj} \circ f \circ \operatorname{conj}` before the analytic and meromorphic
conjugation lemmas can apply. -/
theorem starRingEnd_comp_eq_star {m S : Type*} [CommSemiring S] [StarRing S] (v : m → S) :
    starRingEnd S ∘ v = star v := by
  ext i
  simp [starRingEnd_apply]

end TauCeti

namespace NonUnitalStarAlgHom

section Single

variable (R : Type*) {ι : Type*} [DecidableEq ι] (A : ι → Type*) [Monoid R]
  [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, DistribMulAction R (A i)]
  [∀ i, StarAddMonoid (A i)]

/-- The non-unital $`\star`-algebra homomorphism including a single factor {lean}`A i` into the
dependent product {lean}`∀ j, A j` as functions supported at {lean}`i`. -/
def single (i : ι) : A i →⋆ₙₐ[R] ∀ j, A j :=
  { AddMonoidHom.single A i, MulHom.single i with
    map_smul' := Pi.single_smul i
    map_star' := Pi.single_star i }

/-- Coercion of {name}`NonUnitalStarAlgHom.single` to a function is {name}`Pi.single`. -/
@[simp]
theorem coe_single (i : ι) : ⇑(single R A i) = Pi.single i :=
  (rfl)

/-- Applying {name}`NonUnitalStarAlgHom.single` gives {name}`Pi.single`. -/
theorem single_apply {R : Type*} {ι : Type*} [DecidableEq ι] {A : ι → Type*} [Monoid R]
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, DistribMulAction R (A i)]
    [∀ i, StarAddMonoid (A i)] (i : ι) (x : A i) :
    single R A i x = Pi.single i x :=
  (rfl)

/-- Evaluating {lean}`NonUnitalStarAlgHom.single R A i` at the same coordinate {lean}`i` gives the
identity. -/
@[simp]
theorem evalNonUnitalStarAlgHom_comp_single_same (i : ι) :
    (Pi.evalNonUnitalStarAlgHom R A i).comp (single R A i) = .id R (A i) :=
  ext <| Pi.single_eq_same i

/-- Evaluating {lean}`NonUnitalStarAlgHom.single R A i` at a distinct coordinate $`j \ne i` gives
zero. -/
@[simp]
theorem evalNonUnitalStarAlgHom_comp_single_of_ne {i j : ι} (h : j ≠ i) :
    (Pi.evalNonUnitalStarAlgHom R A j).comp (single R A i) = 0 :=
  ext <| Pi.single_eq_of_ne h

end Single

end NonUnitalStarAlgHom

namespace StarAlgEquiv

section Unique

/-- Functions from a {name}`Unique` type {lean}`ι` to {lean}`A` are $`\star`-algebra equivalent to
{lean}`A`. -/
def funUnique (R ι A : Type*) [Unique ι] [CommSemiring R] [Semiring A] [Algebra R A] [Star A] :
    (ι → A) ≃⋆ₐ[R] A :=
  StarAlgEquiv.ofAlgEquiv (AlgEquiv.funUnique R ι A) fun _ ↦ by simp

/-- Applying {name}`StarAlgEquiv.funUnique` evaluates at {name}`default`. -/
@[simp low]
theorem funUnique_apply {R ι A : Type*} [Unique ι] [CommSemiring R] [Semiring A] [Algebra R A]
    [Star A] (f : ι → A) :
    funUnique R ι A f = f default := by
  rw [funUnique, StarAlgEquiv.ofAlgEquiv_apply, AlgEquiv.funUnique_apply, Equiv.funUnique_apply]

/-- Applying {lean}`(StarAlgEquiv.funUnique R ι A).symm a` at any index returns {lean}`a`. -/
@[simp low]
theorem funUnique_symm_apply {R ι A : Type*} [Unique ι] [CommSemiring R] [Semiring A]
    [Algebra R A] [Star A] (a : A) (i : ι) :
    (funUnique R ι A).symm a i = a := by
  have h : (funUnique R ι A).symm a = fun _ ↦ a := by
    rw [symm_apply_eq, funUnique_apply]
  exact congrFun h i

end Unique

end StarAlgEquiv

namespace NonUnitalStarAlgHom

section FunUnique

/-- The single-coordinate inclusion {lean}`(ι' → A i) →⋆ₙₐ[R] ∀ j, A j` from a
{name}`Unique`-indexed copy of factor {lean}`A i` into the dependent product {lean}`∀ j, A j`. -/
def singleFunUnique (R : Type*) {ι : Type*} (ι' : Type*) [DecidableEq ι] [Unique ι']
    (A : ι → Type*) [CommSemiring R] [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, StarAddMonoid (A i)] (i : ι) :
    (ι' → A i) →⋆ₙₐ[R] ∀ j, A j :=
  (single R A i).comp (StarAlgEquiv.funUnique R ι' (A i)).toNonUnitalStarAlgHom

/-- Applying {name}`NonUnitalStarAlgHom.singleFunUnique` embeds {lean}`f default` at coordinate
{lean}`i`. -/
@[simp]
theorem singleFunUnique_apply {R ι ι' : Type*} [DecidableEq ι] [Unique ι'] {A : ι → Type*}
    [CommSemiring R] [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] [∀ i, StarAddMonoid (A i)]
    (i : ι) (f : ι' → A i) :
    singleFunUnique R ι' A i f = Pi.single i (f default) := by
  simp [singleFunUnique]

/-- Equivalence between non-unital $`\star`-algebra homomorphisms {lean}`(ι → A) →⋆ₙₐ[R] (κ → B)` on
{name}`Unique`-indexed products and single-factor homomorphisms {lean}`A →⋆ₙₐ[R] B`. -/
def funUniqueEquiv (R ι κ A B : Type*) [Unique ι] [Unique κ] [CommSemiring R]
    [Semiring A] [Algebra R A] [Star A] [Semiring B] [Algebra R B] [Star B] :
    ((ι → A) →⋆ₙₐ[R] (κ → B)) ≃ (A →⋆ₙₐ[R] B) :=
  StarAlgEquiv.arrowCongr' (StarAlgEquiv.funUnique R ι A) (StarAlgEquiv.funUnique R κ B)

variable {R ι κ μ A B C : Type*} [Unique ι] [Unique κ] [Unique μ] [CommSemiring R]
  [Semiring A] [Algebra R A] [Star A] [Semiring B] [Algebra R B] [Star B]
  [Semiring C] [Algebra R C] [Star C]

/-- Applying {name}`NonUnitalStarAlgHom.funUniqueEquiv` evaluates on constant functions at
{name}`default`. -/
@[simp]
theorem funUniqueEquiv_apply (φ : (ι → A) →⋆ₙₐ[R] (κ → B)) (a : A) :
    funUniqueEquiv R ι κ A B φ a = φ (fun _ ↦ a) default := by
  have h : (StarAlgEquiv.funUnique R ι A).symm a = fun _ ↦ a :=
    funext (StarAlgEquiv.funUnique_symm_apply a)
  simp [funUniqueEquiv, h]

/-- Applying {lean}`(NonUnitalStarAlgHom.funUniqueEquiv R ι κ A B).symm` evaluates {lean}`φ` at
{name}`default`. -/
@[simp]
theorem funUniqueEquiv_symm_apply (φ : A →⋆ₙₐ[R] B) (x : ι → A) (j : κ) :
    (funUniqueEquiv R ι κ A B).symm φ x j = φ (x default) := by
  simp [funUniqueEquiv]

/-- {name}`NonUnitalStarAlgHom.funUniqueEquiv` preserves composition. -/
theorem funUniqueEquiv_comp (ψ : (κ → B) →⋆ₙₐ[R] (μ → C)) (φ : (ι → A) →⋆ₙₐ[R] (κ → B)) :
    funUniqueEquiv R ι μ A C (ψ.comp φ) =
      (funUniqueEquiv R κ μ B C ψ).comp (funUniqueEquiv R ι κ A B φ) := by
  simp only [funUniqueEquiv]
  exact StarAlgEquiv.arrowCongr'_comp _ (StarAlgEquiv.funUnique R κ B) _ φ ψ

/-- {lean}`(NonUnitalStarAlgHom.funUniqueEquiv R ι κ A B).symm` preserves composition. -/
theorem funUniqueEquiv_symm_comp (ψ : B →⋆ₙₐ[R] C) (φ : A →⋆ₙₐ[R] B) :
    (funUniqueEquiv R ι μ A C).symm (ψ.comp φ) =
      ((funUniqueEquiv R κ μ B C).symm ψ).comp ((funUniqueEquiv R ι κ A B).symm φ) := by
  simp only [funUniqueEquiv, StarAlgEquiv.symm_arrowCongr']
  exact StarAlgEquiv.arrowCongr'_comp _ (StarAlgEquiv.funUnique R κ B).symm _ φ ψ

/-- {name}`NonUnitalStarAlgHom.funUniqueEquiv` preserves injectivity. -/
@[simp]
theorem funUniqueEquiv_injective_iff (φ : (ι → A) →⋆ₙₐ[R] (κ → B)) :
    Function.Injective (funUniqueEquiv R ι κ A B φ) ↔ Function.Injective φ := by
  rw [funUniqueEquiv]
  exact StarAlgEquiv.arrowCongr'_injective_iff _ _ φ

/-- {lean}`(NonUnitalStarAlgHom.funUniqueEquiv R ι κ A B).symm` preserves injectivity. -/
@[simp]
theorem funUniqueEquiv_symm_injective_iff (φ : A →⋆ₙₐ[R] B) :
    Function.Injective ((funUniqueEquiv R ι κ A B).symm φ) ↔ Function.Injective φ := by
  rw [funUniqueEquiv, StarAlgEquiv.symm_arrowCongr']
  exact StarAlgEquiv.arrowCongr'_injective_iff _ _ φ

/-- {name}`NonUnitalStarAlgHom.funUniqueEquiv` preserves unitary conjugacy in the target. -/
theorem exists_unitary_conj_funUniqueEquiv_iff {B : Type*} [Semiring B] [Algebra R B]
    [StarMul B] (φ ψ : (ι → A) →⋆ₙₐ[R] (κ → B)) :
    (∃ u : unitary B, ∀ x, (u : B) * funUniqueEquiv R ι κ A B φ x * star (u : B) =
        funUniqueEquiv R ι κ A B ψ x) ↔
      ∃ u : unitary (κ → B), ∀ x, (u : κ → B) * φ x * star (u : κ → B) = ψ x := by
  rw [funUniqueEquiv]
  exact StarAlgEquiv.exists_unitary_conj_arrowCongr'_iff _ _ φ ψ

/-- {lean}`(NonUnitalStarAlgHom.funUniqueEquiv R ι κ A B).symm` preserves unitary conjugacy in the
target. -/
theorem exists_unitary_conj_funUniqueEquiv_symm_iff {B : Type*} [Semiring B] [Algebra R B]
    [StarMul B] (φ ψ : A →⋆ₙₐ[R] B) :
    (∃ u : unitary (κ → B), ∀ x, (u : κ → B) * (funUniqueEquiv R ι κ A B).symm φ x *
        star (u : κ → B) = (funUniqueEquiv R ι κ A B).symm ψ x) ↔
      ∃ u : unitary B, ∀ x, (u : B) * φ x * star (u : B) = ψ x := by
  rw [funUniqueEquiv, StarAlgEquiv.symm_arrowCongr']
  exact StarAlgEquiv.exists_unitary_conj_arrowCongr'_iff _ _ φ ψ

end FunUnique

end NonUnitalStarAlgHom

namespace StarAlgHom

section FunUnique

/-- Equivalence between unital $`\star`-algebra homomorphisms {lean}`(ι → A) →⋆ₐ[R] (κ → B)` on
{name}`Unique`-indexed products and single-factor homomorphisms {lean}`A →⋆ₐ[R] B`. -/
def funUniqueEquiv (R ι κ A B : Type*) [Unique ι] [Unique κ] [CommSemiring R]
    [Semiring A] [Algebra R A] [Star A] [Semiring B] [Algebra R B] [Star B] :
    ((ι → A) →⋆ₐ[R] (κ → B)) ≃ (A →⋆ₐ[R] B) :=
  StarAlgEquiv.arrowCongr (StarAlgEquiv.funUnique R ι A) (StarAlgEquiv.funUnique R κ B)

variable {R ι κ μ A B C : Type*} [Unique ι] [Unique κ] [Unique μ] [CommSemiring R]
  [Semiring A] [Algebra R A] [Star A] [Semiring B] [Algebra R B] [Star B]
  [Semiring C] [Algebra R C] [Star C]

/-- Forgetting unitality intertwines {name}`StarAlgHom.funUniqueEquiv` with
{name}`NonUnitalStarAlgHom.funUniqueEquiv`. -/
@[simp]
theorem toNonUnitalStarAlgHom_funUniqueEquiv (φ : (ι → A) →⋆ₐ[R] (κ → B)) :
    (funUniqueEquiv R ι κ A B φ).toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.funUniqueEquiv R ι κ A B φ.toNonUnitalStarAlgHom := by
  rw [funUniqueEquiv, NonUnitalStarAlgHom.funUniqueEquiv,
    StarAlgEquiv.toNonUnitalStarAlgHom_arrowCongr]

/-- Forgetting unitality intertwines {lean}`(StarAlgHom.funUniqueEquiv R ι κ A B).symm` with
{lean}`(NonUnitalStarAlgHom.funUniqueEquiv R ι κ A B).symm`. -/
@[simp]
theorem toNonUnitalStarAlgHom_funUniqueEquiv_symm (φ : A →⋆ₐ[R] B) :
    ((funUniqueEquiv R ι κ A B).symm φ).toNonUnitalStarAlgHom =
      (NonUnitalStarAlgHom.funUniqueEquiv R ι κ A B).symm φ.toNonUnitalStarAlgHom := by
  rw [funUniqueEquiv, NonUnitalStarAlgHom.funUniqueEquiv, StarAlgEquiv.symm_arrowCongr,
    StarAlgEquiv.symm_arrowCongr', StarAlgEquiv.toNonUnitalStarAlgHom_arrowCongr]

/-- Applying {name}`StarAlgHom.funUniqueEquiv` evaluates on constant functions at {name}`default`.
-/
@[simp]
theorem funUniqueEquiv_apply (φ : (ι → A) →⋆ₐ[R] (κ → B)) (a : A) :
    funUniqueEquiv R ι κ A B φ a = φ (fun _ ↦ a) default := by
  rw [← coe_toNonUnitalStarAlgHom, toNonUnitalStarAlgHom_funUniqueEquiv,
    NonUnitalStarAlgHom.funUniqueEquiv_apply, coe_toNonUnitalStarAlgHom]

/-- Applying {lean}`(StarAlgHom.funUniqueEquiv R ι κ A B).symm` evaluates {lean}`φ` at
{name}`default`. -/
@[simp]
theorem funUniqueEquiv_symm_apply (φ : A →⋆ₐ[R] B) (x : ι → A) (j : κ) :
    (funUniqueEquiv R ι κ A B).symm φ x j = φ (x default) := by
  rw [← coe_toNonUnitalStarAlgHom, toNonUnitalStarAlgHom_funUniqueEquiv_symm,
    NonUnitalStarAlgHom.funUniqueEquiv_symm_apply, coe_toNonUnitalStarAlgHom]

/-- {name}`StarAlgHom.funUniqueEquiv` preserves composition. -/
theorem funUniqueEquiv_comp (ψ : (κ → B) →⋆ₐ[R] (μ → C)) (φ : (ι → A) →⋆ₐ[R] (κ → B)) :
    funUniqueEquiv R ι μ A C (ψ.comp φ) =
      (funUniqueEquiv R κ μ B C ψ).comp (funUniqueEquiv R ι κ A B φ) := by
  simp only [funUniqueEquiv]
  exact StarAlgEquiv.arrowCongr_comp _ (StarAlgEquiv.funUnique R κ B) _ φ ψ

/-- {lean}`(StarAlgHom.funUniqueEquiv R ι κ A B).symm` preserves composition. -/
theorem funUniqueEquiv_symm_comp (ψ : B →⋆ₐ[R] C) (φ : A →⋆ₐ[R] B) :
    (funUniqueEquiv R ι μ A C).symm (ψ.comp φ) =
      ((funUniqueEquiv R κ μ B C).symm ψ).comp ((funUniqueEquiv R ι κ A B).symm φ) := by
  simp only [funUniqueEquiv, StarAlgEquiv.symm_arrowCongr]
  exact StarAlgEquiv.arrowCongr_comp _ (StarAlgEquiv.funUnique R κ B).symm _ φ ψ

/-- {name}`StarAlgHom.funUniqueEquiv` preserves injectivity. -/
@[simp]
theorem funUniqueEquiv_injective_iff (φ : (ι → A) →⋆ₐ[R] (κ → B)) :
    Function.Injective (funUniqueEquiv R ι κ A B φ) ↔ Function.Injective φ := by
  rw [funUniqueEquiv]
  exact StarAlgEquiv.arrowCongr_injective_iff _ _ φ

/-- {lean}`(StarAlgHom.funUniqueEquiv R ι κ A B).symm` preserves injectivity. -/
@[simp]
theorem funUniqueEquiv_symm_injective_iff (φ : A →⋆ₐ[R] B) :
    Function.Injective ((funUniqueEquiv R ι κ A B).symm φ) ↔ Function.Injective φ := by
  rw [funUniqueEquiv, StarAlgEquiv.symm_arrowCongr]
  exact StarAlgEquiv.arrowCongr_injective_iff _ _ φ

/-- {name}`StarAlgHom.funUniqueEquiv` preserves unitary conjugacy in the target. -/
theorem exists_unitary_conj_funUniqueEquiv_iff {B : Type*} [Semiring B] [Algebra R B]
    [StarMul B] (φ ψ : (ι → A) →⋆ₐ[R] (κ → B)) :
    (∃ u : unitary B, ∀ x, (u : B) * funUniqueEquiv R ι κ A B φ x * star (u : B) =
        funUniqueEquiv R ι κ A B ψ x) ↔
      ∃ u : unitary (κ → B), ∀ x, (u : κ → B) * φ x * star (u : κ → B) = ψ x := by
  rw [funUniqueEquiv]
  exact StarAlgEquiv.exists_unitary_conj_arrowCongr_iff _ _ φ ψ

/-- {lean}`(StarAlgHom.funUniqueEquiv R ι κ A B).symm` preserves unitary conjugacy in the target. -/
theorem exists_unitary_conj_funUniqueEquiv_symm_iff {B : Type*} [Semiring B] [Algebra R B]
    [StarMul B] (φ ψ : A →⋆ₐ[R] B) :
    (∃ u : unitary (κ → B), ∀ x, (u : κ → B) * (funUniqueEquiv R ι κ A B).symm φ x *
        star (u : κ → B) = (funUniqueEquiv R ι κ A B).symm ψ x) ↔
      ∃ u : unitary B, ∀ x, (u : B) * φ x * star (u : B) = ψ x := by
  rw [funUniqueEquiv, StarAlgEquiv.symm_arrowCongr]
  exact StarAlgEquiv.exists_unitary_conj_arrowCongr_iff _ _ φ ψ

end FunUnique

end StarAlgHom
