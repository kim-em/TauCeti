/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Algebra.Module.ZMod.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensoring an abelian group with $`\mathbb{Z}/n`

For an abelian group $`G` and a natural number $`n`, the tensor product
$`\mathbb{Z}/n \otimes_{\mathbb{Z}} G` is the quotient $`G / nG` (Mathlib's
{name}`TensorProduct.quotTensorEquivQuotSMul`, read through {name}`Int.quotientSpanNatEquivZMod`).
So it vanishes exactly when $`G` is $`n`-divisible, that is, when multiplication by $`n` on $`G` is
surjective. Both tensor factor orders are recorded.

For $`n = 2` this is the statement $`G \otimes \mathbb{Z}/2 = 0` in which the vanishing of mod-two
homology is usually phrased: it says that $`G` is two-divisible, and it holds in particular for
every uniquely two-divisible group.

In the other direction, when $`G` is killed by $`n \ne 0`, scalar extension to a
$`\mathbb{Z}/n`-algebra $`k` whose structure map is injective loses no element: a homomorphism from
$`G` to $`\mathbb{Z}/n` that does not vanish at $`g \ne 0` gives an additive map
$`k \otimes_{\mathbb{Z}} G \to k` that sends $`1 \otimes g` to a nonzero element.

## Main results

* {forward}`TauCeti.subsingleton_zmod_tensorProduct_iff`: $`\mathbb{Z}/n \otimes_{\mathbb{Z}} G = 0`
  exactly when multiplication by $`n` on $`G` is surjective.
* {forward}`TauCeti.subsingleton_tensorProduct_zmod_iff`: the same with $`G` as the left factor.
* {forward}`TauCeti.one_tmul_ne_zero_of_nsmul_eq_zero`: for $`G` killed by $`n \ne 0` and a
  $`\mathbb{Z}/n`-algebra $`k` with injective structure map, $`1 \otimes g \ne 0` in
  $`k \otimes_{\mathbb{Z}} G` for every $`g \ne 0`.
-/

public section

namespace TauCeti

variable {G : Type*} [AddCommGroup G]

/-- *$`\mathbb{Z}/n \otimes_{\mathbb{Z}} G` vanishes exactly when {lean}`G` is {lean}`n`-divisible*:
the tensor product is the quotient $`G / nG`. -/
theorem subsingleton_zmod_tensorProduct_iff (n : ℕ) :
    Subsingleton (TensorProduct ℤ (ZMod n) G) ↔ Function.Surjective fun x : G ↦ (n : ℤ) • x := by
  let e : TensorProduct ℤ (ZMod n) G ≃ₗ[ℤ] G ⧸ (Ideal.span {(n : ℤ)} • (⊤ : Submodule ℤ G)) :=
    (TensorProduct.congr (Int.quotientSpanNatEquivZMod n).toAddEquiv.toIntLinearEquiv.symm
      (LinearEquiv.refl ℤ G)).trans (TensorProduct.quotTensorEquivQuotSMul G _)
  rw [e.toEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff,
    Submodule.ideal_span_singleton_smul, eq_top_iff]
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ ?_⟩
  · obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h trivial)
    exact ⟨y, hy⟩
  · obtain ⟨y, rfl⟩ := h x
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

/-- *$`G \otimes_{\mathbb{Z}} \mathbb{Z}/n` vanishes exactly when {lean}`G` is {lean}`n`-divisible*,
with {lean}`G` as the left tensor factor. -/
theorem subsingleton_tensorProduct_zmod_iff (n : ℕ) :
    Subsingleton (TensorProduct ℤ G (ZMod n)) ↔ Function.Surjective fun x : G ↦ (n : ℤ) • x := by
  rw [← subsingleton_zmod_tensorProduct_iff,
    (TensorProduct.comm ℤ G (ZMod n)).toEquiv.subsingleton_congr]

/-- *Scalar extension of a group killed by {lean}`n` is faithful on elements.* If {lean}`G` is
killed by $`n \ne 0` and {lean}`k` is a {lean}`ZMod n`-algebra whose structure map is injective, for
instance a nonzero ring of prime characteristic {lean}`n`, then $`1 \otimes g` is nonzero in
$`k \otimes_{\mathbb{Z}} G` for every nonzero {lean}`g`. -/
theorem one_tmul_ne_zero_of_nsmul_eq_zero {n : ℕ} [NeZero n] {k : Type*} [Ring k]
    [Algebra (ZMod n) k] [FaithfulSMul (ZMod n) k] (hG : ∀ x : G, n • x = 0) {g : G}
    (hg : g ≠ 0) : (1 : k) ⊗ₜ[ℤ] g ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_zmod_apply_ne_zero hG hg
  intro h
  have h0 : TensorProduct.lift ((LinearMap.mul ℤ k).compl₂
      ((algebraMap (ZMod n) k).toAddMonoidHom.comp φ).toIntLinearMap) ((1 : k) ⊗ₜ[ℤ] g) = 0 := by
    rw [h, map_zero]
  rw [TensorProduct.lift.tmul] at h0
  exact hφ ((FaithfulSMul.algebraMap_injective (ZMod n) k).eq_iff.1 (by simpa using h0))

end TauCeti
