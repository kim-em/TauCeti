/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Critical algebraic infinity types

Let $`\Phi` be a CM type of a field $`K`, and write $`\iota\Phi = \operatorname{star}(\Phi)` for the
complementary type. An algebraic infinity type $`\mu` of $`K`, an integer exponent at each complex
embedding, is *critical for $`\Phi`* when it is negative exactly on $`\Phi`. Equivalently
$`\mu = \beta - \alpha` with $`\alpha : \Phi \to \mathbb{N}` strictly positive and
$`\beta : \iota\Phi \to \mathbb{N}`: the value index $`\alpha = -\mu` on $`\Phi` and the dual index
$`\beta = \mu` on $`\iota\Phi`. The derivative index is $`a = \alpha - 1`, so $`\mu = -(a + 1)` on
$`\Phi`. The monomial of $`\mu` is then
$`\lambda \mapsto \lambda^{\beta - \alpha} = \prod_{\sigma \in \iota\Phi} \sigma(\lambda)^{\beta(\sigma)} / \prod_{\sigma \in \Phi} \sigma(\lambda)^{\alpha(\sigma)}`;
it is the value at $`(\lambda)`, for $`\lambda \equiv 1` modulo the conductor, of an algebraic Hecke
character with ideal exponent $`\mu`. Such characters, indexed by $`(a, \beta)`, are the ones whose
$`L`-values at $`s = 0` are critical.

Without a choice of $`\Phi`, the type $`\mu` is *critical* when its negative support
$`\Sigma_\mu = \{\sigma \mid \mu(\sigma) < 0\}` is a CM type; this CM type is then the only one for
which $`\mu` is critical. An algebraic infinity type that takes the same value at an embedding and
its conjugate, such as a constant one, is never critical.

Norm pullback along an extension $`L / K` preserves criticality, from $`\Phi` to the induced CM type
on $`L`, and keeps the indices at every embedding of $`L` above a fixed embedding of $`K`. For an
algebraic extension criticality also descends, so the negative support of a pulled-back critical
type is the CM type induced from the negative support below.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.IsCriticalFor` μ Φ: $`\mu` is negative
  exactly on the CM type $`\Phi`.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.IsCritical` μ: $`\mu` is critical for
  some CM type, and {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.criticalCMType` μ h:
  that CM type, the negative support $`\{\sigma \mid \mu(\sigma) < 0\}`.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.valueIndex`,
  {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.derivIndex`,
  {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.dualIndex`: the indices
  $`\alpha = -\mu` and $`a = \alpha - 1` on $`\Phi`, and $`\beta = \mu` on $`\iota\Phi`.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.ofIndices` Φ a β: the critical type
  $`\beta - (a + 1)` for $`\Phi`.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.criticalIndexEquiv` Φ: the critical
  types for $`\Phi` correspond to the pairs $`(a, \beta)` of natural-number indices.

## Main results

* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.isCritical_iff`: $`\mu` is critical
  exactly when $`\mu` is negative at the conjugate of each embedding at which it is nonnegative, and
  conversely.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.isCriticalFor_iff_eq_criticalCMType`: a
  critical type is critical for exactly one CM type.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.not_isCritical_of_apply_star_eq`: a
  type with equal exponents at an embedding and its conjugate is not critical.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.IsCriticalFor.coe_embeddingCharacter_apply`:
  the monomial of a critical type is $`x^{\beta - \alpha}`.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.isCriticalFor_baseChange_induced_iff`,
  {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.isCritical_baseChange_iff`: along an
  algebraic extension, norm pullback preserves and reflects criticality.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.criticalCMType_baseChange`: the
  negative support of a pulled-back critical type is induced from the negative support below.
* {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.valueIndex_baseChange`,
  {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.derivIndex_baseChange`,
  {forward}`TauCeti.GlobalNumberFields.AlgebraicInfinityType.dualIndex_baseChange`: the indices of a
  pulled back type are those of the type below at the restricted embedding.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, §1.1, Definition 1.2, Notation 1.3
  and Proposition 1.5.
* A. Weil, *On a certain type of characters of the idèle-class group of an algebraic
  number-field*, Proceedings of the International Symposium on Algebraic Number Theory,
  Tokyo–Nikko, 1955.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields.AlgebraicInfinityType

variable {K : Type*} [Field K]

/-! ### Negative support and criticality -/

/-- An algebraic infinity type {lean}`μ` is *critical for the CM type {lean}`Φ`* when it is negative
exactly on {lean}`Φ`: $`\mu = \beta - \alpha` with $`\alpha \ge 1` on {lean}`Φ` and $`\beta \ge 0`
on the complementary type. -/
def IsCriticalFor (μ : AlgebraicInfinityType K) (Φ : CMType K) : Prop :=
  ∀ σ : K →+* ℂ, σ ∈ Φ ↔ μ σ < 0

theorem isCriticalFor_def {μ : AlgebraicInfinityType K} {Φ : CMType K} :
    μ.IsCriticalFor Φ ↔ ∀ σ : K →+* ℂ, σ ∈ Φ ↔ μ σ < 0 :=
  Iff.rfl

/-- {lean}`μ` is critical for {lean}`Φ` exactly when {lean}`Φ` is its negative support. -/
theorem isCriticalFor_iff_coe_eq {μ : AlgebraicInfinityType K} {Φ : CMType K} :
    μ.IsCriticalFor Φ ↔ (Φ : Set (K →+* ℂ)) = {σ | μ σ < 0} := by
  simp only [IsCriticalFor, Set.ext_iff, Set.mem_ofPred_eq, SetLike.mem_coe]

/-- Criticality for {lean}`Φ` as sign conditions: {lean}`μ` is negative on {lean}`Φ` and nonnegative
on the complementary type $`\iota\Phi`. -/
theorem isCriticalFor_iff {μ : AlgebraicInfinityType K} {Φ : CMType K} :
    μ.IsCriticalFor Φ ↔ (∀ σ ∈ Φ, μ σ < 0) ∧ ∀ σ ∈ star Φ, 0 ≤ μ σ := by
  simp only [IsCriticalFor, CMType.mem_star]
  exact ⟨fun h ↦ ⟨fun σ hσ ↦ (h σ).1 hσ, fun σ hσ ↦ by_contra fun h' ↦ hσ ((h σ).2 (by omega))⟩,
    fun h σ ↦ ⟨h.1 σ, fun hσ ↦ by_contra fun h' ↦ (h.2 σ h').not_gt hσ⟩⟩

namespace IsCriticalFor

variable {μ : AlgebraicInfinityType K} {Φ : CMType K}

theorem apply_neg (h : μ.IsCriticalFor Φ) {σ : K →+* ℂ} (hσ : σ ∈ Φ) : μ σ < 0 :=
  (h σ).1 hσ

theorem apply_nonneg (h : μ.IsCriticalFor Φ) {σ : K →+* ℂ} (hσ : σ ∈ star Φ) : 0 ≤ μ σ :=
  (isCriticalFor_iff.1 h).2 σ hσ

/-- A critical type takes different exponents at an embedding and at its conjugate: one is
negative and the other is not. -/
theorem apply_star_ne (h : μ.IsCriticalFor Φ) (σ : K →+* ℂ) : μ (star σ) ≠ μ σ := by
  intro he
  have h₂ := h (star σ)
  rw [Φ.star_mem_iff, he] at h₂
  exact iff_not_self ((h σ).trans h₂.symm)

/-- A type is critical for at most one CM type. -/
theorem unique {Ψ : CMType K} (hΦ : μ.IsCriticalFor Φ) (hΨ : μ.IsCriticalFor Ψ) : Φ = Ψ :=
  CMType.ext fun σ ↦ (hΦ σ).trans (hΨ σ).symm

end IsCriticalFor

/-- An algebraic infinity type is *critical* when it is critical for some CM type, that is,
when its negative support is a CM type. -/
def IsCritical (μ : AlgebraicInfinityType K) : Prop :=
  ∃ Φ : CMType K, μ.IsCriticalFor Φ

theorem IsCriticalFor.isCritical {μ : AlgebraicInfinityType K} {Φ : CMType K}
    (h : μ.IsCriticalFor Φ) : μ.IsCritical :=
  ⟨Φ, h⟩

/-- {lean}`μ` is critical exactly when, for each embedding $`\sigma`, the exponent at the conjugate
of $`\sigma` is negative if and only if the exponent at $`\sigma` is not: the negative support
contains exactly one embedding of each conjugate pair. -/
theorem isCritical_iff {μ : AlgebraicInfinityType K} :
    μ.IsCritical ↔ ∀ σ : K →+* ℂ, μ (star σ) < 0 ↔ 0 ≤ μ σ := by
  refine ⟨fun ⟨Φ, h⟩ σ ↦ ?_, fun h ↦ ⟨⟨{σ | μ σ < 0}, fun σ ↦ ?_⟩, fun σ ↦ Iff.rfl⟩⟩
  · rw [← h, Φ.star_mem_iff, h, not_lt]
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h, not_lt]

/-- The CM type $`\Sigma_\mu = \{\sigma \mid \mu(\sigma) < 0\}` of a critical type {lean}`μ`: its
negative support. -/
def criticalCMType (μ : AlgebraicInfinityType K) (h : μ.IsCritical) : CMType K where
  carrier := {σ | μ σ < 0}
  star_mem_iff' σ := by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isCritical_iff.1 h, not_lt]

@[simp]
theorem coe_criticalCMType {μ : AlgebraicInfinityType K} (h : μ.IsCritical) :
    (μ.criticalCMType h : Set (K →+* ℂ)) = {σ | μ σ < 0} :=
  (rfl)

@[simp]
theorem mem_criticalCMType {μ : AlgebraicInfinityType K} (h : μ.IsCritical) {σ : K →+* ℂ} :
    σ ∈ μ.criticalCMType h ↔ μ σ < 0 :=
  Iff.rfl

theorem isCriticalFor_criticalCMType {μ : AlgebraicInfinityType K} (h : μ.IsCritical) :
    μ.IsCriticalFor (μ.criticalCMType h) :=
  fun _ ↦ Iff.rfl

/-- A critical type is critical for exactly one CM type, its negative support. -/
theorem isCriticalFor_iff_eq_criticalCMType {μ : AlgebraicInfinityType K} (h : μ.IsCritical)
    {Φ : CMType K} : μ.IsCriticalFor Φ ↔ Φ = μ.criticalCMType h :=
  ⟨fun hΦ ↦ hΦ.unique (isCriticalFor_criticalCMType h),
    fun hΦ ↦ hΦ ▸ isCriticalFor_criticalCMType h⟩

/-- A type with equal exponents at some embedding and its conjugate is not critical. In
particular a constant type is not critical once {lean}`K` has a complex embedding. -/
theorem not_isCritical_of_apply_star_eq {μ : AlgebraicInfinityType K} (σ : K →+* ℂ)
    (h : μ (star σ) = μ σ) : ¬μ.IsCritical :=
  fun ⟨_, hΦ⟩ ↦ hΦ.apply_star_ne σ h

/-! ### Critical indices -/

/-- The *value index* $`\alpha = -\mu` of {lean}`μ` on the embeddings of {lean}`Φ`, truncated at
zero. For a type critical for {lean}`Φ` it is strictly positive. -/
def valueIndex (μ : AlgebraicInfinityType K) (Φ : CMType K) (σ : Φ) : ℕ :=
  (-μ σ).toNat

/-- The *derivative index* $`a = \alpha - 1` of {lean}`μ` on the embeddings of {lean}`Φ`. -/
def derivIndex (μ : AlgebraicInfinityType K) (Φ : CMType K) (σ : Φ) : ℕ :=
  μ.valueIndex Φ σ - 1

/-- The *dual index* $`\beta = \mu` of {lean}`μ` on the embeddings of the complementary type
$`\iota\Phi`, truncated at zero. -/
def dualIndex (μ : AlgebraicInfinityType K) (Φ : CMType K) (σ : ↥(star Φ)) : ℕ :=
  (μ σ).toNat

theorem valueIndex_def (μ : AlgebraicInfinityType K) (Φ : CMType K) (σ : Φ) :
    μ.valueIndex Φ σ = (-μ σ).toNat :=
  (rfl)

theorem derivIndex_def (μ : AlgebraicInfinityType K) (Φ : CMType K) (σ : Φ) :
    μ.derivIndex Φ σ = μ.valueIndex Φ σ - 1 :=
  (rfl)

theorem dualIndex_def (μ : AlgebraicInfinityType K) (Φ : CMType K) (σ : ↥(star Φ)) :
    μ.dualIndex Φ σ = (μ σ).toNat :=
  (rfl)

namespace IsCriticalFor

variable {μ : AlgebraicInfinityType K} {Φ : CMType K}

/-- On {lean}`Φ` a critical type is minus its value index. -/
theorem apply_eq_neg_valueIndex (h : μ.IsCriticalFor Φ) (σ : Φ) :
    μ σ = -(μ.valueIndex Φ σ : ℤ) := by
  have := h.apply_neg σ.property
  rw [valueIndex_def]
  omega

/-- On the complementary type a critical type is its dual index. -/
theorem apply_eq_dualIndex (h : μ.IsCriticalFor Φ) (σ : ↥(star Φ)) :
    μ σ = μ.dualIndex Φ σ := by
  have := h.apply_nonneg σ.property
  rw [dualIndex_def]
  omega

theorem valueIndex_pos (h : μ.IsCriticalFor Φ) (σ : Φ) : 0 < μ.valueIndex Φ σ := by
  have := h.apply_neg σ.property
  rw [valueIndex_def]
  omega

theorem valueIndex_eq_derivIndex_add_one (h : μ.IsCriticalFor Φ) (σ : Φ) :
    μ.valueIndex Φ σ = μ.derivIndex Φ σ + 1 := by
  have := h.valueIndex_pos σ
  rw [derivIndex_def]
  omega

/-- On {lean}`Φ` a critical type is $`-(a + 1)` for its derivative index $`a`. -/
theorem apply_eq_neg_derivIndex_sub_one (h : μ.IsCriticalFor Φ) (σ : Φ) :
    μ σ = -(μ.derivIndex Φ σ : ℤ) - 1 := by
  rw [h.apply_eq_neg_valueIndex, h.valueIndex_eq_derivIndex_add_one]
  push_cast
  ring

/-- *The monomial of a critical type.* For {lean}`μ` critical for {lean}`Φ`, with value index
$`\alpha` and dual index $`\beta`, the monomial $`x \mapsto \prod_{\sigma} \sigma(x)^{\mu(\sigma)}`
is
$`x^{\beta - \alpha} = \prod_{\sigma \in \iota\Phi} \sigma(x)^{\beta(\sigma)} / \prod_{\sigma \in \Phi} \sigma(x)^{\alpha(\sigma)}`.
-/
theorem coe_embeddingCharacter_apply [NumberField K] [Fintype Φ] [Fintype ↥(star Φ)]
    (h : μ.IsCriticalFor Φ) (x : Kˣ) :
    (μ.embeddingCharacter x : ℂ) =
      (∏ σ : ↥(star Φ), (σ : K →+* ℂ) x ^ μ.dualIndex Φ σ) /
        ∏ σ : Φ, (σ : K →+* ℂ) x ^ μ.valueIndex Φ σ := by
  classical
  rw [AlgebraicInfinityType.coe_embeddingCharacter_apply, ← (Equiv.sumCompl (· ∈ Φ)).prod_comp,
    Fintype.prod_sum_type, div_eq_inv_mul, ← Finset.prod_inv_distrib]
  congr 1
  · refine Fintype.prod_congr _ _ fun σ ↦ ?_
    rw [Equiv.sumCompl_apply_inl, h.apply_eq_neg_valueIndex, zpow_neg, zpow_natCast]
  · exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ CMType.mem_star.symm) _ _
      fun σ ↦ by
        rw [Equiv.sumCompl_apply_inr, Equiv.subtypeEquivRight_apply,
          h.apply_eq_dualIndex ⟨σ, CMType.mem_star.2 σ.property⟩, zpow_natCast]

end IsCriticalFor

/-! ### Critical types from their indices -/

open Classical in
/-- The algebraic infinity type $`\beta - (a + 1)` with derivative index {lean}`a` on the CM type
{lean}`Φ` and dual index {lean}`β` on the complementary type $`\iota\Phi`: it is $`-(a \sigma + 1)`
at $`\sigma \in \Phi` and $`\beta \sigma` at $`\sigma \in \iota\Phi`. -/
def ofIndices (Φ : CMType K) (a : Φ → ℕ) (β : ↥(star Φ) → ℕ) : AlgebraicInfinityType K :=
  fun σ ↦ if hσ : σ ∈ Φ then -(a ⟨σ, hσ⟩ : ℤ) - 1 else β ⟨σ, CMType.mem_star.2 hσ⟩

@[simp]
theorem ofIndices_apply_of_mem (Φ : CMType K) (a : Φ → ℕ) (β : ↥(star Φ) → ℕ) (σ : Φ) :
    ofIndices Φ a β σ = -(a σ : ℤ) - 1 := by
  simp [ofIndices, σ.property]

@[simp]
theorem ofIndices_apply_of_mem_star (Φ : CMType K) (a : Φ → ℕ) (β : ↥(star Φ) → ℕ)
    (σ : ↥(star Φ)) :
    ofIndices Φ a β σ = β σ := by
  simp [ofIndices, CMType.mem_star.1 σ.property]

@[simp]
theorem isCriticalFor_ofIndices (Φ : CMType K) (a : Φ → ℕ) (β : ↥(star Φ) → ℕ) :
    (ofIndices Φ a β).IsCriticalFor Φ := by
  refine isCriticalFor_iff.2 ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · rw [ofIndices_apply_of_mem Φ a β ⟨σ, hσ⟩]
    omega
  · rw [ofIndices_apply_of_mem_star Φ a β ⟨σ, hσ⟩]
    omega

@[simp]
theorem valueIndex_ofIndices (Φ : CMType K) (a : Φ → ℕ) (β : ↥(star Φ) → ℕ) (σ : Φ) :
    (ofIndices Φ a β).valueIndex Φ σ = a σ + 1 := by
  rw [valueIndex_def, ofIndices_apply_of_mem]
  omega

@[simp]
theorem derivIndex_ofIndices (Φ : CMType K) (a : Φ → ℕ) (β : ↥(star Φ) → ℕ) :
    (ofIndices Φ a β).derivIndex Φ = a :=
  funext fun σ ↦ by rw [derivIndex_def, valueIndex_ofIndices, Nat.add_sub_cancel]

@[simp]
theorem dualIndex_ofIndices (Φ : CMType K) (a : Φ → ℕ) (β : ↥(star Φ) → ℕ) :
    (ofIndices Φ a β).dualIndex Φ = β :=
  funext fun σ ↦ by rw [dualIndex_def, ofIndices_apply_of_mem_star, Int.toNat_natCast]

/-- A type critical for {lean}`Φ` is recovered from its derivative and dual indices. -/
theorem IsCriticalFor.ofIndices_derivIndex_dualIndex {μ : AlgebraicInfinityType K}
    {Φ : CMType K} (h : μ.IsCriticalFor Φ) :
    ofIndices Φ (μ.derivIndex Φ) (μ.dualIndex Φ) = μ := by
  funext σ
  by_cases hσ : σ ∈ Φ
  · rw [ofIndices_apply_of_mem Φ _ _ ⟨σ, hσ⟩, h.apply_eq_neg_derivIndex_sub_one ⟨σ, hσ⟩]
  · have hσ' := CMType.mem_star.2 hσ
    rw [ofIndices_apply_of_mem_star Φ _ _ ⟨σ, hσ'⟩, h.apply_eq_dualIndex ⟨σ, hσ'⟩]

/-- The indices determine a critical type: {lean}`ofIndices Φ` is injective. -/
theorem ofIndices_injective (Φ : CMType K) :
    Function.Injective fun p : (Φ → ℕ) × (↥(star Φ) → ℕ) ↦ ofIndices Φ p.1 p.2 := by
  rintro ⟨a, β⟩ ⟨a', β'⟩ h
  have ha := congrArg (derivIndex · Φ) h
  have hβ := congrArg (dualIndex · Φ) h
  simp only [derivIndex_ofIndices, dualIndex_ofIndices] at ha hβ
  rw [ha, hβ]

@[simp]
theorem ofIndices_inj {Φ : CMType K} {a a' : Φ → ℕ} {β β' : ↥(star Φ) → ℕ} :
    ofIndices Φ a β = ofIndices Φ a' β' ↔ a = a' ∧ β = β' :=
  (ofIndices_injective Φ).eq_iff.trans Prod.mk_inj

/-- *Critical indices.* The algebraic infinity types critical for the CM type {lean}`Φ` correspond
to the pairs $`(a, \beta)` of a derivative index $`a : \Phi \to \mathbb{N}` and a dual index
$`\beta : \iota\Phi \to \mathbb{N}`, through $`\mu = \beta - (a + 1)`. -/
def criticalIndexEquiv (Φ : CMType K) :
    {μ : AlgebraicInfinityType K // μ.IsCriticalFor Φ} ≃ (Φ → ℕ) × (↥(star Φ) → ℕ) where
  toFun μ := (μ.val.derivIndex Φ, μ.val.dualIndex Φ)
  invFun p := ⟨ofIndices Φ p.1 p.2, isCriticalFor_ofIndices Φ p.1 p.2⟩
  left_inv μ := Subtype.ext μ.property.ofIndices_derivIndex_dualIndex
  right_inv p := by simp

@[simp]
theorem criticalIndexEquiv_apply (Φ : CMType K)
    (μ : {μ : AlgebraicInfinityType K // μ.IsCriticalFor Φ}) :
    criticalIndexEquiv Φ μ = (μ.val.derivIndex Φ, μ.val.dualIndex Φ) :=
  (rfl)

@[simp]
theorem coe_criticalIndexEquiv_symm_apply (Φ : CMType K) (p : (Φ → ℕ) × (↥(star Φ) → ℕ)) :
    ((criticalIndexEquiv Φ).symm p : AlgebraicInfinityType K) = ofIndices Φ p.1 p.2 :=
  (rfl)

/-! ### Norm pullback -/

section BaseChange

variable {L : Type*} [Field L] [Algebra K L]

/-- The norm pullback of a type critical for {lean}`Φ` is critical for the induced CM type. -/
theorem IsCriticalFor.baseChange {μ : AlgebraicInfinityType K} {Φ : CMType K}
    (h : μ.IsCriticalFor Φ) : (baseChange L μ).IsCriticalFor (Φ.induced (algebraMap K L)) :=
  fun τ ↦ by rw [CMType.mem_induced, baseChange_apply]; exact h _

theorem IsCritical.baseChange {μ : AlgebraicInfinityType K} (h : μ.IsCritical) :
    (baseChange L μ).IsCritical :=
  let ⟨_, hΦ⟩ := h
  hΦ.baseChange.isCritical

/-- The negative support of a pulled-back critical type is the CM type induced from the
negative support below. -/
@[simp]
theorem criticalCMType_baseChange {μ : AlgebraicInfinityType K} (h : μ.IsCritical) :
    (baseChange L μ).criticalCMType h.baseChange =
      (μ.criticalCMType h).induced (algebraMap K L) :=
  ((isCriticalFor_criticalCMType h).baseChange.unique
    (isCriticalFor_criticalCMType h.baseChange)).symm

variable [Algebra.IsAlgebraic K L]

/-- Along an algebraic extension, the norm pullback of {lean}`μ` is critical for the CM type induced
by {lean}`Φ` exactly when {lean}`μ` is critical for {lean}`Φ`. -/
@[simp]
theorem isCriticalFor_baseChange_induced_iff {μ : AlgebraicInfinityType K} {Φ : CMType K} :
    (baseChange L μ).IsCriticalFor (Φ.induced (algebraMap K L)) ↔ μ.IsCriticalFor Φ := by
  refine ⟨fun h σ ↦ ?_, IsCriticalFor.baseChange⟩
  have := h (ComplexEmbedding.lift L σ)
  rwa [CMType.mem_induced, baseChange_apply, ComplexEmbedding.lift_comp_algebraMap] at this

/-- Along an algebraic extension, the norm pullback of {lean}`μ` is critical exactly when {lean}`μ`
is. -/
@[simp]
theorem isCritical_baseChange_iff {μ : AlgebraicInfinityType K} :
    (baseChange L μ).IsCritical ↔ μ.IsCritical := by
  refine ⟨fun h ↦ isCritical_iff.2 fun σ ↦ ?_, IsCritical.baseChange⟩
  have := isCritical_iff.1 h (ComplexEmbedding.lift L σ)
  rwa [baseChange_apply, baseChange_apply, ← RingHom.star_comp_right,
    ComplexEmbedding.lift_comp_algebraMap] at this

end BaseChange

section BaseChangeIndex

variable {L : Type*} [Field L] [Algebra K L] (μ : AlgebraicInfinityType K) (Φ : CMType K)

/-- The value index of a pulled-back type at an embedding of {lean}`L` is the value index below at
its restriction to {lean}`K`. -/
@[simp]
theorem valueIndex_baseChange (τ : Φ.induced (algebraMap K L)) :
    (baseChange L μ).valueIndex (Φ.induced (algebraMap K L)) τ =
      μ.valueIndex Φ ⟨(τ : L →+* ℂ).comp (algebraMap K L), CMType.mem_induced.1 τ.property⟩ := by
  rw [valueIndex_def, valueIndex_def, baseChange_apply]

/-- The derivative index of a pulled-back type at an embedding of {lean}`L` is the derivative index
below at its restriction to {lean}`K`. -/
@[simp]
theorem derivIndex_baseChange (τ : Φ.induced (algebraMap K L)) :
    (baseChange L μ).derivIndex (Φ.induced (algebraMap K L)) τ =
      μ.derivIndex Φ ⟨(τ : L →+* ℂ).comp (algebraMap K L), CMType.mem_induced.1 τ.property⟩ := by
  rw [derivIndex_def, derivIndex_def, valueIndex_baseChange]

/-- The dual index of a pulled-back type at an embedding of {lean}`L` is the dual index below at its
restriction to {lean}`K`. -/
@[simp]
theorem dualIndex_baseChange (τ : ↥(star (Φ.induced (algebraMap K L)))) :
    (baseChange L μ).dualIndex (Φ.induced (algebraMap K L)) τ =
      μ.dualIndex Φ ⟨(τ : L →+* ℂ).comp (algebraMap K L), by
        rw [← CMType.mem_induced, ← CMType.star_induced]
        exact τ.property⟩ := by
  rw [dualIndex_def, dualIndex_def, baseChange_apply]

end BaseChangeIndex

end TauCeti.GlobalNumberFields.AlgebraicInfinityType
