/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# Polar factors of coordinate blocks of Euclidean operators

Let $`\iota : \mathbb{k}^k \to \mathbb{k}^n` be the zero extension onto the first $`k` coordinates.
For an operator $`A` of $`\mathbb{k}^n`, the block $`\iota^\dagger A \iota` is the first diagonal
block of $`A` in the splitting $`\mathbb{k}^n \simeq \mathbb{k}^k \times \mathbb{k}^{n-k}` along
$`j < k` ({name}`EuclideanSpace.sumComplEquivProd`), read on $`\mathbb{k}^k` through
{name}`EuclideanSpace.finCastLEEquiv`. By naturality of polar factors under linear isometric
equivalences ({name}`ContinuousLinearMap.polarFactor_conj`), the same holds for its polar factor.

## Main declarations

* {forward}`EuclideanSpace.polarFactor_adjoint_comp_comp_piLpExtendByZero`: the polar factor of
  $`\iota^\dagger A \iota` is that of the first diagonal block of $`A` in the splitting along
  $`j < k`.
-/

public section

open LinearIsometry (piLpExtendByZero)

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- The block $`\iota^\dagger A \iota` of an operator {lean}`A` of $`\mathbb{k}^n`, for the zero
extension $`\iota : \mathbb{k}^k \to \mathbb{k}^n`, is the first diagonal block of {lean}`A` in the
splitting of $`\mathbb{k}^n` along $`j < k`, read on $`\mathbb{k}^k`; so is its polar factor. -/
theorem polarFactor_adjoint_comp_comp_piLpExtendByZero (hk : k ≤ n)
    (A : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    (ContinuousLinearMap.adjoint
        (piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hk)).toContinuousLinearMap ∘L A ∘L
          (piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hk)).toContinuousLinearMap).polarFactor =
      ((finCastLEEquiv 𝕜 hk).symm :
          EuclideanSpace 𝕜 {j : Fin n // j.val < k} →L[𝕜] EuclideanSpace 𝕜 (Fin k)) ∘L
        (ContinuousLinearMap.fst 𝕜 _ _ ∘L
          ((sumComplEquivProd 𝕜 (fun j : Fin n ↦ j.val < k)).toContinuousLinearMap ∘L
            A ∘L (sumComplEquivProd 𝕜 (fun j : Fin n ↦ j.val < k)).symm.toContinuousLinearMap) ∘L
          ContinuousLinearMap.inl 𝕜 _ _).polarFactor ∘L
        ((finCastLEEquiv 𝕜 hk).symm.symm :
          EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 {j : Fin n // j.val < k}) := by
  rw [← ContinuousLinearMap.polarFactor_conj]
  congr 1
  ext1 w
  simp [← finCastLEEquiv_symm_fst_sumComplEquivProd]

end EuclideanSpace
