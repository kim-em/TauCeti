/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.ProductRepresentation
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm
import TauCeti.Analysis.CStarAlgebra.Matrix.Azumaya
import scripts.DocRoles

set_option doc.verso true

/-!
# The bimodule identification $`M_k \otimes M_k^{\mathrm{op}} \cong B(L^2(M_k, tr_k))`

For a faithful tracial positive functional $`f` on a finite-dimensional unital C⋆-algebra $`A`, the
GNS class map $`A \to L^2(A, f)` is a linear bijection
({name}`PositiveLinearMap.toGNS_bijective_of_finiteDimensional`). Through it, the product
representation $`a \otimes b^{\mathrm{op}} \mapsto ([c] \mapsto [a c b])` of $`A \otimes A^{mop}` is
the map {name}`AlgHom.mulLeftRight` over $`\mathbb{C}` for $`A`, an algebra map
$`A \otimes A^{\mathrm{op}} \to \operatorname{End}(A)`, so it is bijective when that map is
bijective, for instance when $`A` is Azumaya over $`\mathbb{C}`
({name}`PositiveLinearMap.gnsProductNonUnitalStarAlgHom_bijective`).

For $`A = M_k` and the normalized trace $`tr_k`, {name}`AlgHom.mulLeftRight` over
$`\mathbb{C}` for $`M_k` is bijective
({name}`CStarMatrix.mulLeftRight_bijective`):

* {forward}`CStarMatrix.normalizedTraceBimoduleEquiv`: the star isomorphism
  $`M_k \otimes M_k^{\mathrm{op}} \simeq_{\star\mathrm{a}[\mathbb{C}]} B(L^2(M_k, tr_k))`,
  $`x \otimes y^{\mathrm{op}} \mapsto (z \mapsto x z y)`;
* {forward}`CStarMatrix.minTensorNorm_eq_norm_normalizedTraceBimoduleEquiv`: it is isometric for the
  minimal C⋆-norm, which is the unique C⋆-norm on $`M_k \odot M_k^{\mathrm{op}}`;
* {forward}`CStarMatrix.normalizedTrace_mul_eq_inner_normalizedTraceBimoduleEquiv`: its vector
  functional at the GNS vector $`\Omega = [1]` is $`x \otimes y^{\mathrm{op}} \mapsto tr_k(x y)`.

Thus the tracial vector functional $`x \otimes y^{\mathrm{op}} \mapsto tr_k(x y)` of
$`M_k \otimes M_k^{\mathrm{op}}` is realised by a faithful representation on $`L^2(M_k, tr_k)`.

## References

* N. P. Brown, _Invariant means and finite representation theory of C⋆-algebras_,
  Mem. Amer. Math. Soc. 184 (2006), no. 865; arXiv:math/0304009v2, proof of Theorem 3.1.6.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder TensorProduct
open MulOpposite

namespace CStarMatrix

open PositiveLinearMap

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- *The bimodule identification*
$`M_k \otimes M_k^{\mathrm{op}} \simeq_{\star\mathrm{a}[\mathbb{C}]} B(L^2(M_k, tr_k))`: the product
representation $`x \otimes y^{\mathrm{op}} \mapsto ([z] \mapsto [x z y])` of the normalized trace on
its GNS space.
-/
def normalizedTraceBimoduleEquiv :
    CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ ≃⋆ₐ[ℂ]
      ((normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).GNS →L[ℂ]
        (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).GNS) :=
  StarAlgEquiv.ofBijective
    ((normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsProductStarAlgHom
      normalizedTrace_mul_comm)
    (by
      rw [coe_gnsProductStarAlgHom]
      exact gnsProductNonUnitalStarAlgHom_bijective _ normalizedTrace_mul_comm
        (fun _ h ↦ normalizedTrace_star_mul_self_eq_zero_iff.1 (by simpa using h))
        (mulLeftRight_bijective ℂ n))

variable {n}

@[simp]
theorem normalizedTraceBimoduleEquiv_apply (t : CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    normalizedTraceBimoduleEquiv n t =
      (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsProductNonUnitalStarAlgHom
        normalizedTrace_mul_comm t := by
  simp [normalizedTraceBimoduleEquiv]

/-- The bimodule identification sends $`x \otimes y^{\mathrm{op}}` to $`[z] \mapsto [x z y]`. -/
theorem normalizedTraceBimoduleEquiv_tmul_apply_toGNS (x y z : CStarMatrix n n ℂ) :
    normalizedTraceBimoduleEquiv n (x ⊗ₜ op y)
        ((normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).toGNS z) =
      (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).toGNS (x * z * y) := by
  rw [normalizedTraceBimoduleEquiv_apply, gnsProductNonUnitalStarAlgHom_tmul_apply_toGNS]

/-- The bimodule identification is isometric for the minimal C⋆-norm, the unique C⋆-norm on
$`M_k \odot M_k^{\mathrm{op}}`. -/
theorem minTensorNorm_eq_norm_normalizedTraceBimoduleEquiv
    (t : CStarMatrix n n ℂ ⊗[ℂ] (CStarMatrix n n ℂ)ᵐᵒᵖ) :
    TauCeti.minTensorNorm (CStarMatrix n n ℂ) (CStarMatrix n n ℂ)ᵐᵒᵖ t =
      ‖normalizedTraceBimoduleEquiv n t‖ :=
  TauCeti.minTensorNorm_eq_norm_of_bijective
    (Φ := (normalizedTraceBimoduleEquiv n).toNonUnitalStarAlgHom)
    (normalizedTraceBimoduleEquiv n).bijective t

/-- The vector functional of the bimodule identification at the GNS vector $`\Omega = [1]` is
$`x \otimes y^{\mathrm{op}} \mapsto tr_k(x y)`. -/
theorem normalizedTrace_mul_eq_inner_normalizedTraceBimoduleEquiv (x y : CStarMatrix n n ℂ) :
    normalizedTrace (x * y) =
      ⟪(normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsVector,
        normalizedTraceBimoduleEquiv n (x ⊗ₜ op y)
          (normalizedTrace (n := n) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ).gnsVector⟫_ℂ := by
  rw [normalizedTraceBimoduleEquiv_apply, ← gnsTensorFunctional_eq_inner,
    gnsTensorFunctional_tmul]
  simp

end CStarMatrix
