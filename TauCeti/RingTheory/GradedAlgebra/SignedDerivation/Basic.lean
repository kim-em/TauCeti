/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMonoid
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic consequences of a signed graded Leibniz rule

This file collects elementary consequences of an $`s`-signed graded Leibniz rule on a graded
algebra or ring, independent of any differential or degree-one condition:

$`d(a \cdot b) = d(a) \cdot f(b) + s(i) \cdot (f(a) \cdot d(b))` for $`a \in \mathcal{A} i`.

In the endomorphism case $`f = \operatorname{id}`, this is the usual $`s`-signed Leibniz rule
$`d(a \cdot b) = d(a) \cdot b + s(i) \cdot (a \cdot d(b))`.

## Main results

* {forward}`TauCeti.map_mul_of_leibniz_along_of_map_eq_zero` and
  {forward}`TauCeti.map_mul_of_leibniz_of_map_eq_zero`: the signed Leibniz rule against a cycle in
  the right factor holds for an arbitrary left factor.
* {forward}`TauCeti.map_one_eq_zero_of_leibniz_along` and
  {forward}`TauCeti.map_one_eq_zero_of_leibniz`: a map satisfying an $`s`-signed Leibniz rule
  annihilates $`1`.
* {forward}`TauCeti.map_algebraMap_of_leibniz_along` and
  {forward}`TauCeti.map_algebraMap_of_leibniz`: a linear map satisfying an $`s`-signed Leibniz rule
  annihilates the image {name}`algebraMap` $`R` $`A` $`r` of $`r \in R` in $`A`.
* {forward}`TauCeti.map_map_mul_of_leibniz_of_mem` and {forward}`TauCeti.map_map_mul_of_leibniz`:
  when $`d` shifts degree by $`q` and $`s(i + q) = -s(i)`, $`d \circ d` is an unsigned derivation.
* {forward}`TauCeti.comp_sub_smul_comp_mul_of_leibniz`: the graded commutator
  $`d_1 \circ d_2 - c \cdot d_2 \circ d_1` of signed Leibniz maps is a signed Leibniz map with the
  product sign.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Section 3.1, for the left-factor
  graded Leibniz convention.
-/

public section

namespace TauCeti

section Leibniz

/-!
### Signed Leibniz against a cycle
-/

/-- An {lean}`s`-signed Leibniz rule along {lean}`f` against a right factor in the kernel of
{lean}`d` holds for an arbitrary left factor, without a homogeneity assumption. -/
theorem map_mul_of_leibniz_along_of_map_eq_zero {A B ι σ F : Type*}
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocRing B] [DecidableEq ι]
    [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [DirectSum.Decomposition 𝒜]
    [FunLike F A B] [AddMonoidHomClass F A B] {s : ι → ℤˣ} {d : F} (f : A → B)
    (hl : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → ∀ b : A, d (a * b) = d a * f b + s i • (f a * d b))
    (a : A) {b : A} (hb : d b = 0) : d (a * b) = d a * f b := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a => simp [hl a.property b, hb]
  | add a a' ha ha' => simp [add_mul, ha, ha']

/-- The graded Leibniz rule against a cycle in the right factor, for any index type and sign
family. The vanishing signed term permits an arbitrary left factor, without a homogeneity
hypothesis. -/
theorem map_mul_of_leibniz_of_map_eq_zero {A ι σ F : Type*}
    [NonUnitalNonAssocRing A] [DecidableEq ι]
    [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [DirectSum.Decomposition 𝒜]
    [FunLike F A A] [AddMonoidHomClass F A A] {s : ι → ℤˣ} {d : F}
    (hl : ∀ {p : ι} {a : A}, a ∈ 𝒜 p → ∀ b : A, d (a * b) = d a * b + s p • (a * d b))
    (a : A) {b : A} (hb : d b = 0) : d (a * b) = d a * b :=
  map_mul_of_leibniz_along_of_map_eq_zero (𝒜 := 𝒜) id hl a hb

end Leibniz

section UnitalLeibniz

/-- A function satisfying an {lean}`s`-signed Leibniz rule along a unit-preserving map {lean}`f`
annihilates the unit. -/
theorem map_one_eq_zero_of_leibniz_along {A B ι σ F : Type*} [MulOneClass A] [NonAssocRing B]
    [SetLike σ A] [Zero ι] {𝒜 : ι → σ} [SetLike.GradedOne 𝒜] [FunLike F A B] [OneHomClass F A B]
    {s : ι → ℤˣ} (f : F) {d : A → B}
    (hl : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → ∀ b : A, d (a * b) = d a * f b + s i • (f a * d b)) :
    d 1 = 0 := by
  have key := hl (SetLike.one_mem_graded 𝒜) 1
  simp only [map_one, mul_one, one_mul, left_eq_add] at key
  exact (smul_eq_zero_iff_eq (s 0)).mp key

/-- A function satisfying a graded Leibniz rule with arbitrary unit signs
$`s : \iota \to \mathbb{Z}^x` annihilates the unit: the rule for $`1 \cdot 1` reads
{lean}`d 1 = d 1 + s 0 • d 1`, hence {lean}`s 0 • d 1 = 0` and {lean}`d 1 = 0`. Neither additivity
nor a direct-sum decomposition is needed. -/
theorem map_one_eq_zero_of_leibniz {A ι σ : Type*} [NonAssocRing A] [Zero ι] [SetLike σ A]
    (𝒜 : ι → σ) [SetLike.GradedOne 𝒜] {s : ι → ℤˣ} {d : A → A}
    (hl : ∀ {p : ι} {a : A}, a ∈ 𝒜 p → ∀ b : A, d (a * b) = d a * b + s p • (a * d b)) :
    d 1 = 0 :=
  map_one_eq_zero_of_leibniz_along (𝒜 := 𝒜) (OneHom.id A) hl

end UnitalLeibniz

section AlgebraLeibniz

/-- A linear map satisfying an {lean}`s`-signed Leibniz rule along a unit-preserving map {lean}`f`
annihilates the image of the ground semiring. Only the unit's degree-zero membership is needed from
the grading. -/
theorem map_algebraMap_of_leibniz_along {R A B ι σ F G : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [NonAssocRing B] [Module R B]
    [Zero ι] [SetLike σ A] {𝒜 : ι → σ} [SetLike.GradedOne 𝒜] {s : ι → ℤˣ}
    [FunLike F A B] [OneHomClass F A B] (f : F) [FunLike G A B] [LinearMapClass G R A B] {d : G}
    (hl : ∀ {p : ι} {a : A}, a ∈ 𝒜 p → ∀ b : A, d (a * b) = d a * f b + s p • (f a * d b))
    (r : R) : d (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one_eq_zero_of_leibniz_along (𝒜 := 𝒜) f hl,
    smul_zero]

/-- A linear map satisfying a graded Leibniz rule with arbitrary unit signs
$`s : \iota \to \mathbb{Z}^x` annihilates the image of the ground semiring. Only the unit's
degree-zero membership is needed from the grading. -/
theorem map_algebraMap_of_leibniz {R A ι σ F : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Zero ι] [SetLike σ A] (𝒜 : ι → σ) [SetLike.GradedOne 𝒜] {s : ι → ℤˣ}
    [FunLike F A A] [LinearMapClass F R A A] {d : F}
    (hl : ∀ {p : ι} {a : A}, a ∈ 𝒜 p → ∀ b : A, d (a * b) = d a * b + s p • (a * d b))
    (r : R) : d (algebraMap R A r) = 0 :=
  map_algebraMap_of_leibniz_along (𝒜 := 𝒜) (OneHom.id A) hl r

end AlgebraLeibniz

section SquareLeibniz

variable {A ι σ F : Type*} [NonUnitalNonAssocRing A] [Add ι] [SetLike σ A] (𝒜 : ι → σ)
  [FunLike F A A] [AddMonoidHomClass F A A] {s : ι → ℤˣ} {q : ι} {d : F}

/-- *The square of an odd-sign Leibniz map satisfies the unsigned Leibniz rule* on any homogeneous
left factor {lean}`a ∈ 𝒜 i`: the two middle terms cancel when {lean}`s (i + q) = -s i`. -/
theorem map_map_mul_of_leibniz_of_mem
    (hd : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → d a ∈ 𝒜 (i + q))
    (hl : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → ∀ b : A, d (a * b) = d a * b + s i • (a * d b))
    {i : ι} {a : A} (ha : a ∈ 𝒜 i) (hs : s (i + q) = -s i) (b : A) :
    d (d (a * b)) = d (d a) * b + a * d (d b) := by
  have hda := hd ha
  rw [hl ha, map_add, map_zsmul_unit, hl hda, hl ha, hs]
  simp only [Units.smul_def, Units.val_neg, neg_zsmul, zsmul_add, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
  abel

/-- *The square of an odd-sign Leibniz map is an unsigned derivation* on the whole algebra:
because the unsigned Leibniz rule has no degree sign, it extends additively from homogeneous left
factors to arbitrary elements. -/
theorem map_map_mul_of_leibniz [DecidableEq ι] [AddSubmonoidClass σ A]
    [DirectSum.Decomposition 𝒜]
    (hd : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → d a ∈ 𝒜 (i + q))
    (hl : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → ∀ b : A, d (a * b) = d a * b + s i • (a * d b))
    (hs : ∀ i, s (i + q) = -s i) (a b : A) :
    d (d (a * b)) = d (d a) * b + a * d (d b) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a => exact map_map_mul_of_leibniz_of_mem 𝒜 hd hl a.property (hs _) b
  | add x y hx hy =>
    rw [add_mul, map_add, map_add, hx, hy, map_add, map_add, add_mul, add_mul]
    abel

end SquareLeibniz

section CommutatorLeibniz

variable {R A ι σ : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Add ι] [SetLike σ A]
  (𝒜 : ι → σ) {s₁ s₂ : ι → ℤˣ} {q₁ q₂ : ι} {d₁ d₂ : A →ₗ[R] A}

/-- *The graded commutator of signed Leibniz maps is a signed Leibniz map*: if {lean}`d₁` and
{lean}`d₂` shift degree by {lean}`q₁` and {lean}`q₂`, satisfy the {lean}`s₁`- and {lean}`s₂`-signed
Leibniz rules, and both signs change by the same unit {lean}`c` under the other map's shift,
{lean}`s₁ (i + q₂) = c * s₁ i` and {lean}`s₂ (i + q₁) = c * s₂ i`, then
$`d_1 \circ d_2 - c \cdot d_2 \circ d_1` satisfies the Leibniz rule with the product sign
{lean}`s₁ i * s₂ i` on any homogeneous left factor {lean}`a ∈ 𝒜 i`. -/
theorem comp_sub_smul_comp_mul_of_leibniz (c : ℤˣ)
    (hd₁ : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → d₁ a ∈ 𝒜 (i + q₁))
    (hd₂ : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → d₂ a ∈ 𝒜 (i + q₂))
    (hl₁ : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → ∀ b : A, d₁ (a * b) = d₁ a * b + s₁ i • (a * d₁ b))
    (hl₂ : ∀ {i : ι} {a : A}, a ∈ 𝒜 i → ∀ b : A, d₂ (a * b) = d₂ a * b + s₂ i • (a * d₂ b))
    (hs₁ : ∀ i, s₁ (i + q₂) = c * s₁ i) (hs₂ : ∀ i, s₂ (i + q₁) = c * s₂ i)
    {i : ι} {a : A} (ha : a ∈ 𝒜 i) (b : A) :
    (d₁ ∘ₗ d₂ - c • (d₂ ∘ₗ d₁)) (a * b) =
      (d₁ ∘ₗ d₂ - c • (d₂ ∘ₗ d₁)) a * b + (s₁ i * s₂ i) • (a * (d₁ ∘ₗ d₂ - c • (d₂ ∘ₗ d₁)) b) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, hl₂ ha, hl₁ ha,
    hl₁ (hd₂ ha), hl₂ (hd₁ ha), map_add, map_zsmul, hs₁, hs₂, Units.smul_def, Units.val_mul,
    mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]
  linear_combination (norm := module) Int.units_coe_mul_self c • (-(s₂ i : ℤ) • (d₁ a * d₂ b))

end CommutatorLeibniz

end TauCeti
