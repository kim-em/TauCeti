/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Kernel
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants on quotients

Let $`D` be a $`d`-dimensional determinant on an $`A`-algebra $`R`, over a commutative ring
$`A`, and let $`\varphi : R \to R'` be a surjective $`A`-algebra map. Then $`D` is the restriction
$`D' \circ \varphi` of a determinant $`D'` on $`R'` exactly when the kernel of $`\varphi` lies in
the kernel $`\operatorname{Ker}(D)`, and $`D'` is then unique: it is the determinant
{forward}`TauCeti.Determinant.liftOfSurjective`, whose law sends the image of $`y \in S \otimes R`
in $`S \otimes R'` to $`D_S(y)`. The preimage of its kernel under $`\varphi` is
$`\operatorname{Ker}(D)`, so it is faithful exactly when $`\operatorname{Ker}(D) \le \ker \varphi`.

For a two-sided ideal $`K` of $`R` and the quotient map $`R \to R / K`, this says that
$`\operatorname{Ker}(D)` is the largest two-sided ideal $`K` such that $`D` factors through a
determinant of $`R / K`, and that the determinant induced on $`R / \operatorname{Ker}(D)` is
faithful. Quotients of this kind are how a determinant is passed to the algebra
$`R / \operatorname{Ker}(D)`, or to a group algebra $`A[G / H]` along $`A[G] \to A[G / H]`.

## Main declarations

* {forward}`TauCeti.Determinant.ker_comap_of_surjective`: along a surjective $`\varphi`, the
  kernel of $`D \circ \varphi` is the preimage of $`\operatorname{Ker}(D)`;
  {forward}`TauCeti.Determinant.ker_le_ker_comap`: it contains $`\ker \varphi`.
* {forward}`TauCeti.Determinant.comap_injective`: restriction along a surjective algebra map is
  injective.
* {forward}`TauCeti.Determinant.liftOfSurjective`: the determinant induced on $`R'` when
  $`\ker \varphi \le \operatorname{Ker}(D)`, with
  {forward}`TauCeti.Determinant.comap_liftOfSurjective`,
  {forward}`TauCeti.Determinant.liftOfSurjective_toFun`,
  {forward}`TauCeti.Determinant.liftOfSurjective_apply` and the characteristic polynomial
  {forward}`TauCeti.Determinant.charpoly_liftOfSurjective`.
* {forward}`TauCeti.Determinant.exists_comap_eq_iff_ker_le_ker`: $`D` factors through $`\varphi`
  if and only if $`\ker \varphi \le \operatorname{Ker}(D)`.
* {forward}`TauCeti.Determinant.ker_liftOfSurjective_eq_bot_iff`: the induced determinant is
  faithful if and only if $`\operatorname{Ker}(D) \le \ker \varphi`.
* {forward}`TauCeti.Determinant.liftQ`: the determinant induced on $`R / K` for
  $`K \le \operatorname{Ker}(D)`, with its kernel {forward}`TauCeti.Determinant.comap_ker_liftQ`,
  {forward}`TauCeti.Determinant.ker_liftQ_eq_bot_iff`,
  {forward}`TauCeti.Determinant.exists_comap_mkₐ_eq_iff_le_ker` (the kernel is the largest such
  $`K`) and {forward}`TauCeti.Determinant.ker_liftQ_ker_eq_bot` (the determinant induced on
  $`R / \operatorname{Ker}(D)` is faithful).
* {forward}`TauCeti.Determinant.charpoly_eq_of_sub_mem_ker`: elements congruent modulo
  $`\operatorname{Ker}(D)` have the same characteristic polynomial.

## References

* [G. Chenevier, _The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings_](https://arxiv.org/abs/0809.0415), §1.17 and
  Lemma 1.19(ii), p. 17
-/

public section

noncomputable section

universe u

open TensorProduct

namespace TauCeti.Determinant

variable {A : Type u} [CommRing A] {R : Type*} [Ring R] [Algebra A R] {R' : Type*} [Ring R']
  [Algebra A R'] {d : ℕ}

section Comap

variable (D : Determinant A R' d) (φ : R →ₐ[A] R')

/-- The preimage of $`\operatorname{Ker}(D)` under {lean}`φ` lies in the kernel of the restriction
$`D \circ \varphi`. -/
theorem comap_ker_le_ker_comap : TwoSidedIdeal.comap φ D.ker ≤ (D.comap φ).ker := fun x hx ↦ by
  rw [mem_ker, toLaw_comap]
  exact PolynomialLaw.comap_ker_le_ker_comp_toPolynomialLaw _ _
    ((D.mem_ker).mp ((TwoSidedIdeal.mem_comap φ).mp hx))

/-- The kernel of {lean}`φ` lies in the kernel of the restriction $`D \circ \varphi`. -/
theorem ker_le_ker_comap : TwoSidedIdeal.ker φ ≤ (D.comap φ).ker := fun x hx ↦
  D.comap_ker_le_ker_comap φ <| (TwoSidedIdeal.mem_comap φ).mpr <| by
    rw [(TwoSidedIdeal.mem_ker φ).mp hx]
    exact D.ker.zero_mem

variable {φ}

/-- Along a surjective algebra map {lean}`φ`, the kernel of the restriction $`D \circ \varphi` is
the preimage of $`\operatorname{Ker}(D)`. -/
theorem ker_comap_of_surjective (hφ : Function.Surjective φ) :
    (D.comap φ).ker = TwoSidedIdeal.comap φ D.ker := by
  ext x
  rw [mem_ker, toLaw_comap, PolynomialLaw.ker_comp_toPolynomialLaw_of_surjective _ hφ,
    TwoSidedIdeal.mem_comap, mem_ker, Submodule.mem_comap, AlgHom.toLinearMap_apply]

/-- Restriction of determinants along a surjective algebra map is injective. -/
theorem comap_injective (hφ : Function.Surjective φ) :
    Function.Injective fun D : Determinant A R' d ↦ D.comap φ := fun D₁ D₂ h ↦
  Determinant.ext <| PolynomialLaw.comp_toPolynomialLaw_injective (u := φ.toLinearMap) hφ <| by
    simpa only [toLaw_comap] using congrArg Determinant.toLaw h

end Comap

section LiftOfSurjective

variable (D : Determinant A R d) {φ : R →ₐ[A] R'} (hφ : Function.Surjective φ)
  (h : TwoSidedIdeal.ker φ ≤ D.ker)

/-- The determinant on {lean}`R'` induced by {lean}`D` along a surjective algebra map
{lean}`φ : R →ₐ[A] R'` whose kernel lies in $`\operatorname{Ker}(D)`: the unique determinant whose
restriction along {lean}`φ` is {lean}`D` ({forward}`comap_liftOfSurjective`,
{name}`comap_injective`). -/
def liftOfSurjective : Determinant A R' d where
  toLaw := D.toLaw.liftOfSurjective φ.toLinearMap (by simpa using hφ) fun x hx ↦
    (D.mem_ker).mp <| h <| (TwoSidedIdeal.mem_ker φ).mpr (LinearMap.mem_ker.mp hx)
  isHomogeneousOfDegree :=
    .of_comp_toPolynomialLaw (u := φ.toLinearMap) (by simpa using hφ) <| by
      rw [PolynomialLaw.liftOfSurjective_comp]
      exact D.isHomogeneousOfDegree
  isMultiplicative := .of_comp_toPolynomialLaw hφ <| by
    rw [PolynomialLaw.liftOfSurjective_comp]
    exact D.isMultiplicative

/-- The restriction of {lean}`D.liftOfSurjective hφ h` along {lean}`φ` is {lean}`D`. -/
@[simp]
theorem comap_liftOfSurjective : (D.liftOfSurjective hφ h).comap φ = D :=
  Determinant.ext <| by
    rw [toLaw_comap]
    exact PolynomialLaw.liftOfSurjective_comp _ _

/-- After scalar extension to {lean}`S`, the law of {lean}`D.liftOfSurjective hφ h` sends the image
of $`y \in S \otimes R` to $`D_S(y)`. -/
@[simp]
theorem liftOfSurjective_toFun (S : Type*) [CommSemiring S] [Algebra A S] (y : S ⊗[A] R) :
    (D.liftOfSurjective hφ h).toLaw.toFun S (Algebra.TensorProduct.map (AlgHom.id A S) φ y) =
      D.toLaw.toFun S y := by
  rw [← comap_toFun, comap_liftOfSurjective]

/-- The {name}`PolynomialLaw.toFun'` form of {name}`liftOfSurjective_toFun`, for {lean}`S` in the
universe of {lean}`A`.
-/
theorem liftOfSurjective_toFun' (S : Type u) [CommSemiring S] [Algebra A S] (y : S ⊗[A] R) :
    (D.liftOfSurjective hφ h).toLaw.toFun' S (Algebra.TensorProduct.map (AlgHom.id A S) φ y) =
      D.toLaw.toFun' S y := by
  rw [← comap_toFun', comap_liftOfSurjective]

/-- The value of {lean}`D.liftOfSurjective hφ h` at {lean}`φ x` is {lean}`D x`. -/
@[simp]
theorem liftOfSurjective_apply (x : R) : D.liftOfSurjective hφ h (φ x) = D x := by
  rw [← comap_apply, comap_liftOfSurjective]

/-- The characteristic coefficients of {lean}`D.liftOfSurjective hφ h` at {lean}`φ x` are those of
{lean}`D` at {lean}`x`. -/
@[simp]
theorem charCoeff_liftOfSurjective (i : ℕ) (x : R) :
    (D.liftOfSurjective hφ h).charCoeff i (φ x) = D.charCoeff i x := by
  rw [← charCoeff_comap, comap_liftOfSurjective]

/-- The trace of {lean}`D.liftOfSurjective hφ h` at {lean}`φ x` is the trace of {lean}`D` at
{lean}`x`. -/
@[simp]
theorem trace_liftOfSurjective (x : R) : (D.liftOfSurjective hφ h).trace (φ x) = D.trace x := by
  rw [← trace_comap, comap_liftOfSurjective]

/-- The characteristic polynomial of {lean}`D.liftOfSurjective hφ h` at {lean}`φ x` is that of
{lean}`D` at {lean}`x`. -/
@[simp]
theorem charpoly_liftOfSurjective (x : R) :
    (D.liftOfSurjective hφ h).charpoly (φ x) = D.charpoly x := by
  rw [← charpoly_comap, comap_liftOfSurjective]

/-- A determinant on {lean}`R'` is induced along {lean}`φ` by its own restriction. -/
@[simp]
theorem liftOfSurjective_comap (D' : Determinant A R' d) :
    (D'.comap φ).liftOfSurjective hφ (D'.ker_le_ker_comap φ) = D' :=
  comap_injective hφ (comap_liftOfSurjective _ hφ _)

include hφ in
/-- *A determinant factors through a surjection exactly when the surjection's kernel lies in the
kernel of the determinant* ([Chenevier, Lemma 1.19(ii)](https://arxiv.org/abs/0809.0415)): {lean}`D`
is the restriction along a surjective algebra map {lean}`φ` of a determinant on its target if and
only if $`\ker \varphi \le \operatorname{Ker}(D)`. -/
theorem exists_comap_eq_iff_ker_le_ker :
    (∃ D' : Determinant A R' d, D'.comap φ = D) ↔ TwoSidedIdeal.ker φ ≤ D.ker := by
  refine ⟨?_, fun h ↦ ⟨D.liftOfSurjective hφ h, D.comap_liftOfSurjective hφ h⟩⟩
  rintro ⟨D', rfl⟩
  exact D'.ker_le_ker_comap φ

/-- The preimage under {lean}`φ` of the kernel of {lean}`D.liftOfSurjective hφ h` is
$`\operatorname{Ker}(D)`. -/
@[simp]
theorem comap_ker_liftOfSurjective :
    TwoSidedIdeal.comap φ (D.liftOfSurjective hφ h).ker = D.ker := by
  rw [← ker_comap_of_surjective _ hφ, comap_liftOfSurjective]

/-- The determinant induced along {lean}`φ` is faithful exactly when $`\operatorname{Ker}(D)` lies
in the kernel of {lean}`φ`, that is, when $`\ker \varphi = \operatorname{Ker}(D)`. -/
theorem ker_liftOfSurjective_eq_bot_iff :
    (D.liftOfSurjective hφ h).ker = ⊥ ↔ D.ker ≤ TwoSidedIdeal.ker φ := by
  have hmem (x : R) : φ x ∈ (D.liftOfSurjective hφ h).ker ↔ x ∈ D.ker := by
    rw [← TwoSidedIdeal.mem_comap, comap_ker_liftOfSurjective]
  refine ⟨fun hb x hx ↦ ?_, fun hle ↦ ?_⟩
  · rw [TwoSidedIdeal.mem_ker, ← TwoSidedIdeal.mem_bot, ← hb, hmem]
    exact hx
  · refine eq_bot_iff.mpr fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := hφ y
    rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_ker]
    exact hle ((hmem x).mp hy)

end LiftOfSurjective

section Quotient

variable (D : Determinant A R d) (K : TwoSidedIdeal R)

/-- The determinant on $`R / K` induced by {lean}`D` for a two-sided ideal
$`K \le \operatorname{Ker}(D)`: the unique determinant whose restriction along the quotient map is
{lean}`D` ({forward}`comap_liftQ`). -/
def liftQ (hK : K ≤ D.ker) : Determinant A (R ⧸ K) d :=
  D.liftOfSurjective (TwoSidedIdeal.Quotient.mkₐ_surjective K)
    ((TwoSidedIdeal.Quotient.ker_mkₐ (R := A) K).trans_le hK)

variable {K} (hK : K ≤ D.ker)

/-- The restriction of {lean}`D.liftQ K hK` along the quotient map $`R \to R / K` is {lean}`D`. -/
@[simp]
theorem comap_liftQ : (D.liftQ K hK).comap (TwoSidedIdeal.Quotient.mkₐ A K) = D :=
  comap_liftOfSurjective ..

/-- The value of {lean}`D.liftQ K hK` at the class of {lean}`x` is {lean}`D x`. -/
@[simp]
theorem liftQ_mk (x : R) : D.liftQ K hK (TwoSidedIdeal.Quotient.mk K x) = D x := by
  rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := A), ← comap_apply, comap_liftQ]

/-- The characteristic coefficients of {lean}`D.liftQ K hK` at the class of {lean}`x` are those of
{lean}`D` at {lean}`x`. -/
@[simp]
theorem charCoeff_liftQ_mk (i : ℕ) (x : R) :
    (D.liftQ K hK).charCoeff i (TwoSidedIdeal.Quotient.mk K x) = D.charCoeff i x := by
  rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := A), ← charCoeff_comap, comap_liftQ]

/-- The trace of {lean}`D.liftQ K hK` at the class of {lean}`x` is the trace of {lean}`D` at
{lean}`x`. -/
@[simp]
theorem trace_liftQ_mk (x : R) :
    (D.liftQ K hK).trace (TwoSidedIdeal.Quotient.mk K x) = D.trace x := by
  rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := A), ← trace_comap, comap_liftQ]

/-- The characteristic polynomial of {lean}`D.liftQ K hK` at the class of {lean}`x` is that of
{lean}`D` at {lean}`x`. -/
@[simp]
theorem charpoly_liftQ_mk (x : R) :
    (D.liftQ K hK).charpoly (TwoSidedIdeal.Quotient.mk K x) = D.charpoly x := by
  rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := A), ← charpoly_comap, comap_liftQ]

/-- The preimage under the quotient map of the kernel of {lean}`D.liftQ K hK` is
$`\operatorname{Ker}(D)`. -/
@[simp]
theorem comap_ker_liftQ :
    TwoSidedIdeal.comap (TwoSidedIdeal.Quotient.mkₐ A K) (D.liftQ K hK).ker = D.ker :=
  comap_ker_liftOfSurjective ..

/-- The determinant induced on $`R / K` is faithful exactly when $`K = \operatorname{Ker}(D)`. -/
theorem ker_liftQ_eq_bot_iff : (D.liftQ K hK).ker = ⊥ ↔ D.ker ≤ K := by
  rw [liftQ, ker_liftOfSurjective_eq_bot_iff, TwoSidedIdeal.Quotient.ker_mkₐ]

variable (K) in
/-- *The kernel of a determinant is the largest two-sided ideal through which it factors*
([Chenevier, Lemma 1.19(ii)](https://arxiv.org/abs/0809.0415)): {lean}`D` is the restriction of a
determinant on $`R / K` along the quotient map if and only if $`K \le \operatorname{Ker}(D)`. -/
theorem exists_comap_mkₐ_eq_iff_le_ker :
    (∃ D' : Determinant A (R ⧸ K) d, D'.comap (TwoSidedIdeal.Quotient.mkₐ A K) = D) ↔
      K ≤ D.ker := by
  rw [exists_comap_eq_iff_ker_le_ker _ (TwoSidedIdeal.Quotient.mkₐ_surjective K),
    TwoSidedIdeal.Quotient.ker_mkₐ]

/-- *The determinant induced on $`R / \operatorname{Ker}(D)` is faithful.* -/
@[simp]
theorem ker_liftQ_ker_eq_bot : (D.liftQ D.ker le_rfl).ker = ⊥ :=
  (D.ker_liftQ_eq_bot_iff le_rfl).mpr le_rfl

/-- Elements congruent modulo $`\operatorname{Ker}(D)` have the same characteristic polynomial. -/
theorem charpoly_eq_of_sub_mem_ker {x y : R} (h : x - y ∈ D.ker) :
    D.charpoly x = D.charpoly y := by
  rw [← D.charpoly_liftQ_mk le_rfl x, ← D.charpoly_liftQ_mk le_rfl y,
    TwoSidedIdeal.Quotient.eq.mpr h]

end Quotient

end TauCeti.Determinant
