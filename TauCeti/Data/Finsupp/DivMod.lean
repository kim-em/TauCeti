/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Order.Preorder.Finsupp
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Nat.Cast.Basic
import TauCeti.Data.Nat.ModEq
import scripts.DocRoles

set_option doc.verso true

/-!
# Entrywise division with remainder of exponents

Dividing every entry of an exponent {forward_lean}`(α : σ →₀ ℕ)` by $`p` with remainder writes
$`\alpha` as $`p \cdot \mu + \nu` with $`\nu i < p` for all $`i`, where $`\mu` and $`\nu` are the
entrywise quotients and remainders. For $`0 < p` the pair of remainders, valued in
{forward_lean}`Fin p`, and quotients determines $`\alpha`.

More generally, for exponents $`s : \sigma \to \mathbb{N}` with $`s i \ne 0` chosen per entry,
acting on {forward_lean}`σ →₀ ℕ` by the pointwise product $`(s \cdot \mu)(i) = s(i) \cdot \mu(i)`,
dividing each entry $`\alpha i` by $`s i` with remainder writes $`\alpha` as $`s \cdot \mu + \nu`
with $`\nu i < s i`.

## Main definitions

* {forward}`Finsupp.modDivEquiv`: for $`0 < p`, the equivalence
  $`\alpha \mapsto (\alpha \bmod p, \alpha / p)` between {forward_lean}`σ →₀ ℕ` and the product of
  the finitely supported functions from $`\sigma` to $`\operatorname{Fin}(p)` with those from
  $`\sigma` to $`\mathbb{N}`.

## Main results

* {forward}`Finsupp.equivFunOnFinite_symm_sub_one_lt`,
  {forward}`Finsupp.mapRange_finVal_le_sub_one`: the constant exponent vector at $`p - 1` is below
  $`p` and bounds all residue exponent vectors.
* {forward}`Finsupp.nsmul_mapRange_div_add_mapRange_mod`:
  $`p \cdot (\alpha / p) + \alpha \bmod p = \alpha` entrywise.
* {forward}`Finsupp.exists_pointwise_smul_add_eq`: every exponent is $`s \cdot \mu + \nu` with
  $`\nu i < s i`.
* {forward}`Finsupp.exists_pointwise_smul_eq_of_forall_dvd`: an exponent whose entries are divisible
  by the entries of $`s` is $`s \cdot \mu`.
* {forward}`Finsupp.modDivEquiv_nsmul_add`: adding $`p \cdot \gamma` keeps the remainders and adds
  $`\gamma` to the quotients.
* {forward}`Finsupp.nsmul_add_eq_nsmul_add_iff`: $`p \cdot \mu + \nu` determines $`\mu` and $`\nu`
  when the entries of $`\nu` are below $`p`.
* {forward}`Finsupp.nsmul_add_injective`: for $`p \ne 0`, $`\mu \mapsto p \cdot \mu + \nu` is
  injective.
-/

public section

namespace Finsupp

variable {σ : Type*} (p : ℕ)

/-- Each coordinate of the constant exponent vector at $`n - 1` is below the positive modulus. -/
theorem equivFunOnFinite_symm_sub_one_lt {n : ℕ} [Finite σ] (hn : n ≠ 0) (i : σ) :
    (equivFunOnFinite.symm fun _ : σ ↦ n - 1) i < n := by
  simpa using Nat.sub_one_lt hn

/-- A residue exponent vector is coordinatewise at most the constant vector at $`n - 1`. -/
theorem mapRange_finVal_le_sub_one {n : ℕ} [NeZero n] [Finite σ] (β : σ →₀ Fin n) :
    β.mapRange Fin.val (Fin.val_zero n) ≤ (equivFunOnFinite.symm fun _ : σ ↦ n - 1) :=
  fun i ↦ by simpa using Nat.le_sub_one_of_lt (β i).isLt

/-- Every exponent is $`p \cdot \mu + \nu` for its entrywise quotients $`\mu` and remainders $`\nu`
by {lean}`p`. -/
theorem nsmul_mapRange_div_add_mapRange_mod (α : σ →₀ ℕ) :
    p • α.mapRange (· / p) (Nat.zero_div p) + α.mapRange (· % p) (Nat.zero_mod p) = α := by
  ext i
  simp [Nat.div_add_mod]

/-- An exponent $`p \cdot \mu + \nu` whose entries of {lean}`ν` are all below {lean}`p` determines
its entrywise quotient {lean}`μ` and remainder {lean}`ν` by {lean}`p`. -/
theorem nsmul_add_eq_nsmul_add_iff {μ μ' ν ν' : σ →₀ ℕ} (hν : ∀ i, ν i < p) (hν' : ∀ i, ν' i < p) :
    p • μ + ν = p • μ' + ν' ↔ μ = μ' ∧ ν = ν' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have hi (i : σ) := (Nat.mul_add_eq_mul_add_iff_of_lt (hν i) (hν' i)).1
    (by simpa using DFunLike.congr_fun h i)
  exact ⟨Finsupp.ext fun i ↦ (hi i).1, Finsupp.ext fun i ↦ (hi i).2⟩

section PointwiseSMul

variable {s : σ → ℕ}

/-- The exponent {lean}`fun i ↦ f (α i) (s i)` for an operation {lean}`f` with
{lean}`∀ n, f 0 n = 0`, such as the entrywise quotient or remainder of {lean}`α` by {lean}`s`; it is
supported in the support of {lean}`α`. -/
private noncomputable def entrywise (f : ℕ → ℕ → ℕ) (hf : ∀ n, f 0 n = 0) (s : σ → ℕ) (α : σ →₀ ℕ) :
    σ →₀ ℕ :=
  onFinset α.support (fun i ↦ f (α i) (s i)) fun i h ↦
    mem_support_iff.mpr fun h0 ↦ h (by simp [h0, hf])

/-- Every exponent {lean}`α` is $`s \cdot \mu + \nu` with $`\nu i < s i` for all $`i`, for the
entrywise quotients $`\mu i = \alpha i / s i` and remainders $`\nu i = \alpha i \bmod s i`. -/
theorem exists_pointwise_smul_add_eq (hs : ∀ i, s i ≠ 0) (α : σ →₀ ℕ) :
    ∃ μ ν : σ →₀ ℕ, (∀ i, ν i < s i) ∧ s • μ + ν = α :=
  ⟨entrywise (· / ·) Nat.zero_div s α, entrywise (· % ·) Nat.zero_mod s α,
    fun i ↦ by simpa [entrywise] using Nat.mod_lt _ (Nat.pos_of_ne_zero (hs i)),
    Finsupp.ext fun i ↦ by simp [entrywise, Nat.div_add_mod]⟩

/-- An exponent {lean}`α` with $`s i \mid \alpha i` for all $`i` is $`s \cdot \mu` for its entrywise
quotients $`\mu`. -/
theorem exists_pointwise_smul_eq_of_forall_dvd {α : σ →₀ ℕ} (h : ∀ i, s i ∣ α i) :
    ∃ μ : σ →₀ ℕ, s • μ = α :=
  ⟨entrywise (· / ·) Nat.zero_div s α,
    Finsupp.ext fun i ↦ by simp [entrywise, Nat.mul_div_cancel' (h i)]⟩

end PointwiseSMul

section ModDivEquiv

variable [NeZero p]

/-- Adding a fixed exponent after scaling by $`p \ne 0` is injective on exponents. -/
theorem nsmul_add_injective (ν : σ →₀ ℕ) : Function.Injective fun μ : σ →₀ ℕ ↦ p • μ + ν :=
  (add_left_injective ν).comp (nsmul_right_injective (NeZero.ne p))

/-- For $`0 < p`, an exponent $`\alpha` is determined by its entrywise remainders by {lean}`p`,
valued in {lean}`Fin p`, and its entrywise quotients by {lean}`p`:
$`\alpha = p \cdot (\alpha / p) + \alpha \bmod p`. -/
noncomputable def modDivEquiv : (σ →₀ ℕ) ≃ (σ →₀ Fin p) × (σ →₀ ℕ) where
  toFun α := (α.mapRange (Fin.ofNat p) (Fin.ofNat_zero p), α.mapRange (· / p) (Nat.zero_div p))
  invFun βγ := βγ.1.mapRange Fin.val (Fin.val_zero p) + p • βγ.2
  left_inv α := by
    ext i
    simp [Nat.mod_add_div]
  right_inv βγ := by
    have hp : 0 < p := Nat.pos_of_neZero p
    ext i
    · simp [Nat.mod_eq_of_lt (βγ.1 i).isLt]
    · simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (βγ.1 i).isLt]

/-- The first component of {lean}`modDivEquiv p α` is the vector of remainders of {lean}`α` by
{lean}`p`. -/
@[simp]
theorem modDivEquiv_apply_fst (α : σ →₀ ℕ) :
    (modDivEquiv p α).1 = α.mapRange (Fin.ofNat p) (Fin.ofNat_zero p) :=
  (rfl)

/-- The second component of {lean}`modDivEquiv p α` is the vector of quotients of {lean}`α` by
{lean}`p`. -/
@[simp]
theorem modDivEquiv_apply_snd (α : σ →₀ ℕ) :
    (modDivEquiv p α).2 = α.mapRange (· / p) (Nat.zero_div p) :=
  (rfl)

/-- The inverse of {lean}`modDivEquiv p` sends remainders $`\beta` and quotients $`\gamma` to
$`\beta + p \cdot \gamma`. -/
@[simp]
theorem modDivEquiv_symm_apply (βγ : (σ →₀ Fin p) × (σ →₀ ℕ)) :
    (modDivEquiv p).symm βγ = βγ.1.mapRange Fin.val (Fin.val_zero p) + p • βγ.2 :=
  (rfl)

/-- Adding $`p \cdot \gamma` to an exponent keeps its remainders by {lean}`p` and adds {lean}`γ` to
its quotients. -/
theorem modDivEquiv_nsmul_add (γ α : σ →₀ ℕ) :
    modDivEquiv p (p • γ + α) = ((modDivEquiv p α).1, γ + (modDivEquiv p α).2) := by
  have hp : 0 < p := Nat.pos_of_neZero p
  ext i
  · simp
  · simp [Nat.mul_add_div hp]

end ModDivEquiv

end Finsupp
