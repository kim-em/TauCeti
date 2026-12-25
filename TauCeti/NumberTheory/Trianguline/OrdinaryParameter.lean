/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.NumberTheory.LocalField.Units.ContinuousHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Ordinary parameters of trianguline representations

Let $`K` and $`E` be nonarchimedean local fields, in practice a finite extension $`K` of
$`\mathbb{Q}_p` and a coefficient field $`E` containing the images of its embeddings. Newton and
Thorne call an ordered tuple $`\delta = (\delta_i)` of continuous characters
$`\delta_i : K^x \to E^x` *ordinary* if each $`\delta_i(\varpi_K)` is a $`p`-adic unit, that is has
valuation zero, for a uniformizer $`\varpi_K` of $`K`. For an ordinary parameter the rank-one
$`(\varphi, \Gamma)`-modules $`R(\delta_i)` are étale, so a triangulation of parameter $`\delta` is
a $`G_K`-stable flag whose graded pieces are the Galois characters attached to the $`\delta_i`.

A continuous character $`\chi : K^x \to E^x` sends the compact group $`\mathcal{O}[K]^x` into
$`\mathcal{O}[E]^x` ({name}`TauCeti.valuation_apply_eq_one_of_mem_unitFiltration_zero`), so the
valuation of $`\chi(x)` is $`v_K(x)` times that of $`\chi(\varpi_K)`. Hence ordinarity does not
depend on the choice of uniformizer
({forward}`TauCeti.isOrdinaryTriangulineParameter_iff_of_isUniformizer`), and it says exactly that
every $`\delta_i` takes values in $`\mathcal{O}[E]^x`
({forward}`TauCeti.isOrdinaryTriangulineParameter_iff_forall_valuation_apply_eq_one`).

Ordinarity is a condition on each $`\delta_i` separately, not on their product: for a uniformizer
$`\varpi` of $`E` the pair of unramified characters $`(\mu_{\varpi}, \mu_{\varpi^{-1}})` is not
ordinary, although $`\mu_{\varpi} \mu_{\varpi^{-1}}` is trivial
({forward}`TauCeti.not_isOrdinaryTriangulineParameter_unramifiedCharacter_pair`).

## Main definitions

* {forward}`TauCeti.IsOrdinaryTriangulineParameter` of $`\delta`: each $`\delta_i` sends every
  uniformizer of $`K` to an element of valuation $`1`.

## Main results

* {forward}`TauCeti.isOrdinaryTriangulineParameter_iff_of_isUniformizer`: it suffices to test one
  uniformizer.
* {forward}`TauCeti.isOrdinaryTriangulineParameter_iff_forall_valuation_apply_eq_one`: a parameter
  is ordinary exactly when its characters take values in $`\mathcal{O}[E]^x`.
* {forward}`TauCeti.isOrdinaryTriangulineParameter_unramifiedCharacter_iff`: the unramified
  characters $`(\mu_{a_i})` form an ordinary parameter exactly when every $`a_i` is a unit of
  $`\mathcal{O}[E]`.

## References

* J. Newton and J. A. Thorne, _Symmetric power functoriality for holomorphic modular forms_,
  Publ. Math. IHÉS 134 (2021), §2.3.1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [ValuativeRel E] [TopologicalSpace E] {ι : Type*}

/-- A tuple $`\delta = (\delta_i)` of continuous characters $`\delta_i : K^x \to E^x` is an
*ordinary parameter*, in the sense of Newton and Thorne, if each $`\delta_i` sends a uniformizer of
{lean}`K` to a unit of $`\mathcal{O}[E]`. The condition is imposed at every uniformizer; by
{forward}`TauCeti.isOrdinaryTriangulineParameter_iff_of_isUniformizer` one of them suffices. -/
def IsOrdinaryTriangulineParameter (δ : ι → Kˣ →ₜ* Eˣ) : Prop :=
  ∀ i, ∀ π : Kˣ, IsUniformizer K π → valuation E (δ i π : E) = 1

variable {δ : ι → Kˣ →ₜ* Eˣ}

/-- Unfolds {name}`IsOrdinaryTriangulineParameter`: each $`\delta_i` sends every uniformizer to a
unit of $`\mathcal{O}[E]`. -/
theorem isOrdinaryTriangulineParameter_iff :
    IsOrdinaryTriangulineParameter δ ↔
      ∀ i, ∀ π : Kˣ, IsUniformizer K π → valuation E (δ i π : E) = 1 :=
  Iff.rfl

/-- Ordinarity passes to every reindexing, in particular to subfamilies and permutations. -/
theorem IsOrdinaryTriangulineParameter.comp (h : IsOrdinaryTriangulineParameter δ)
    {ι' : Type*} (f : ι' → ι) : IsOrdinaryTriangulineParameter (δ ∘ f) :=
  fun i ↦ h (f i)

variable [IsNonarchimedeanLocalField E]

/-- *Ordinarity at one uniformizer.* A tuple of continuous characters is ordinary exactly when
each of them sends one fixed uniformizer {lean}`π` of {lean}`K` to a unit of $`\mathcal{O}[E]`. -/
theorem isOrdinaryTriangulineParameter_iff_of_isUniformizer {π : Kˣ} (hπ : IsUniformizer K π) :
    IsOrdinaryTriangulineParameter δ ↔ ∀ i, valuation E (δ i π : E) = 1 :=
  ⟨fun h i ↦ h i π hπ, fun h i _ _ ↦
    (valuation_apply_eq_one_iff_forall_of_isUniformizer (δ i) hπ).1 (h i) _⟩

/-- *Ordinary parameters are the unit-valued ones.* A tuple of continuous characters is ordinary
exactly when every $`\delta_i` takes values in $`\mathcal{O}[E]^x`. -/
theorem isOrdinaryTriangulineParameter_iff_forall_valuation_apply_eq_one :
    IsOrdinaryTriangulineParameter δ ↔ ∀ i, ∀ x : Kˣ, valuation E (δ i x : E) = 1 := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  rw [isOrdinaryTriangulineParameter_iff_of_isUniformizer hπ]
  exact forall_congr' fun i ↦ valuation_apply_eq_one_iff_forall_of_isUniformizer (δ i) hπ

/-- The characters of an ordinary parameter take values in $`\mathcal{O}[E]^x`. -/
theorem IsOrdinaryTriangulineParameter.valuation_apply_eq_one
    (h : IsOrdinaryTriangulineParameter δ) (i : ι) (x : Kˣ) : valuation E (δ i x : E) = 1 :=
  isOrdinaryTriangulineParameter_iff_forall_valuation_apply_eq_one.1 h i x

/-- The entrywise product of two ordinary parameters is ordinary. -/
theorem IsOrdinaryTriangulineParameter.mul {δ' : ι → Kˣ →ₜ* Eˣ}
    (h : IsOrdinaryTriangulineParameter δ) (h' : IsOrdinaryTriangulineParameter δ') :
    IsOrdinaryTriangulineParameter (δ * δ') := fun i π hπ ↦ by
  simp [h i π hπ, h' i π hπ]

section Unramified

/-- *Ordinary unramified parameters.* The unramified characters
$`\mu_{a_i} : x \mapsto a_i^{v_K(x)}` form an ordinary parameter exactly when every $`a_i` is a unit
of $`\mathcal{O}[E]`. -/
theorem isOrdinaryTriangulineParameter_unramifiedCharacter_iff (a : ι → Eˣ) :
    IsOrdinaryTriangulineParameter (fun i ↦ unramifiedCharacter K (a i)) ↔
      ∀ i, valuation E (a i : E) = 1 := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  rw [isOrdinaryTriangulineParameter_iff_of_isUniformizer hπ]
  simp only [unramifiedCharacter_apply_of_isUniformizer _ hπ]

/-- *Ordinarity is not a condition on the product.* For a uniformizer {lean}`ϖ` of {lean}`E`, the
pair $`(\mu_{\varpi}, \mu_{\varpi^{-1}})` of unramified characters of $`K^x` is not ordinary,
although its product $`\mu_{\varpi} \mu_{\varpi^{-1}}` is the trivial character. -/
theorem not_isOrdinaryTriangulineParameter_unramifiedCharacter_pair {ϖ : Eˣ}
    (hϖ : IsUniformizer E ϖ) :
    ¬IsOrdinaryTriangulineParameter ![unramifiedCharacter K ϖ, unramifiedCharacter K ϖ⁻¹] := by
  intro h
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  have h0 := h 0 π hπ
  rw [Matrix.cons_val_zero, unramifiedCharacter_apply_of_isUniformizer _ hπ,
    ← normalizedValuation_eq_one_iff, (isUniformizer_def ϖ).1 hϖ] at h0
  exact absurd h0 (by decide)

end Unramified

end TauCeti
