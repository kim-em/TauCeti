/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Tensor
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm

set_option doc.verso true

/-!
# The minimal and maximal norms on $`M_n \odot A`

For every, possibly non-unital, C\*-algebra $`A`, the map
$`M_n(\mathbb{C}) \otimes_{\mathbb{C}} A \to M_n(A)`, $`m \otimes a \mapsto [m_{ij} a]`, is a star
algebra isomorphism ({name}`TauCeti.cstarMatrixTensorEquiv`, in
{module}`TauCeti.Analysis.CStarAlgebra.Matrix.Tensor`), with inverse
$`x \mapsto \sum_{ij} E_{ij} \otimes x_{ij}`. Since $`M_n(A)` is a C\*-algebra, every injective star
homomorphism from $`M_n(\mathbb{C}) \otimes_{\mathbb{C}} A` into a C\*-algebra induces the
{name}`CStarMatrix` norm ({name}`NonUnitalStarAlgHom.norm_apply_eq_of_bijective`).
In particular the minimal and the maximal norm
on $`M_n \odot A` coincide with the {name}`CStarMatrix` norm
({forward}`TauCeti.minTensorNorm_eq_norm_cstarMatrixTensorEquiv`,
{forward}`TauCeti.maxTensorNorm_eq_norm_cstarMatrixTensorEquiv`), and both norms of
$`\sum E_{ij} \otimes a_{ij}` are $`\|[a_{ij}]\|`
({forward}`TauCeti.minTensorNorm_cstarMatrixTensorEquiv_symm`,
{forward}`TauCeti.maxTensorNorm_cstarMatrixTensorEquiv_symm`).

That $`M_n \odot A` carries exactly one C\*-norm also needs that the completion of an arbitrary
C\*-norm gives an injective star homomorphism into a C\*-algebra; that step is not in this file.

## Main declarations

* {forward}`TauCeti.minTensorNorm_eq_norm_cstarMatrixTensorEquiv`,
  {forward}`TauCeti.maxTensorNorm_eq_norm_cstarMatrixTensorEquiv`: both norms on
  $`M_n(\mathbb{C}) \otimes_{\mathbb{C}} A` are the {name}`CStarMatrix` norm, and
  {forward}`TauCeti.minTensorNorm_cstarMatrixTensorEquiv_symm`,
  {forward}`TauCeti.maxTensorNorm_cstarMatrixTensorEquiv_symm`: both norms of
  $`\sum E_{ij} \otimes a_{ij}` are $`\|[a_{ij}]\|`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_, II.9.4.2.
-/

public section

noncomputable section

open TensorProduct
open scoped ComplexOrder

universe u

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type u} [NonUnitalCStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

/-- *The minimal norm on $`M_n \odot A`* is the {name}`CStarMatrix` norm (Blackadar II.9.4.2). -/
theorem minTensorNorm_eq_norm_cstarMatrixTensorEquiv (x : CStarMatrix n n ℂ ⊗[ℂ] A) :
    minTensorNorm (CStarMatrix n n ℂ) A x = ‖cstarMatrixTensorEquiv n A x‖ :=
  minTensorNorm_eq_norm_of_bijective
    (Φ := NonUnitalStarAlgHom.ofClass (cstarMatrixTensorEquiv n A))
    (cstarMatrixTensorEquiv n A).bijective x

/-- *The maximal norm on $`M_n \odot A`* is the {name}`CStarMatrix` norm (Blackadar II.9.4.2). -/
theorem maxTensorNorm_eq_norm_cstarMatrixTensorEquiv (x : CStarMatrix n n ℂ ⊗[ℂ] A) :
    maxTensorNorm (CStarMatrix n n ℂ) A x = ‖cstarMatrixTensorEquiv n A x‖ :=
  maxTensorNorm_eq_norm_of_bijective
    (Φ := NonUnitalStarAlgHom.ofClass (cstarMatrixTensorEquiv n A))
    (cstarMatrixTensorEquiv n A).bijective x

/-- The minimal norm of $`\Sigma_{ij} E_{ij} \otimes a_{ij}` is the {name}`CStarMatrix` norm of
$`[a_{ij}]`. -/
theorem minTensorNorm_cstarMatrixTensorEquiv_symm (x : CStarMatrix n n A) :
    minTensorNorm (CStarMatrix n n ℂ) A ((cstarMatrixTensorEquiv n A).symm x) = ‖x‖ := by
  rw [minTensorNorm_eq_norm_cstarMatrixTensorEquiv, StarAlgEquiv.apply_symm_apply]

/-- The maximal norm of $`\Sigma_{ij} E_{ij} \otimes a_{ij}` is the {name}`CStarMatrix` norm of
$`[a_{ij}]`. -/
theorem maxTensorNorm_cstarMatrixTensorEquiv_symm (x : CStarMatrix n n A) :
    maxTensorNorm (CStarMatrix n n ℂ) A ((cstarMatrixTensorEquiv n A).symm x) = ‖x‖ := by
  rw [maxTensorNorm_eq_norm_cstarMatrixTensorEquiv, StarAlgEquiv.apply_symm_apply]

end TauCeti
