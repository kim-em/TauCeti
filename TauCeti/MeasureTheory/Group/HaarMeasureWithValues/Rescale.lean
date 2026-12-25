/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Rescaling the Haar measure of a Hecke algebra

For $`c \in A` and an $`A`-valued Haar measure $`\mu`, convolution against $`c \cdot \mu` is $`c`
times convolution against $`\mu` ({name}`TauCeti.HaarMeasureWithValues.convolution_smul_measure`).
For a unit $`c`, multiplication by $`c` is therefore a ring isomorphism
$`H(G, c\mu) \simeq H(G, \mu)` of Hecke algebras ({forward}`TauCeti.HeckeAlgebra.rescaleRingEquiv`):
the Hecke algebra is unchanged, up to isomorphism, when the Haar measure is rescaled by a unit. Only
unit rescalings are covered; for instance rescaling by $`0` gives the zero measure, whose
convolution is the zero multiplication.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, pp. 11–12.
-/

public section

namespace TauCeti

variable {A G : Type*} [Group G] [TopologicalSpace G]

namespace HeckeAlgebra

variable [CommSemiring A] [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)

/-- *Rescaling the Haar measure by a unit does not change the Hecke algebra*: multiplication by
{lean}`c` is a ring isomorphism $`H(G, c\mu) \simeq H(G, \mu)`, since
$`(c f_1) \star_\mu (c f_2) = c(c(f_1 \star_\mu f_2)) = c(f_1 \star_{c\mu} f_2)`. -/
noncomputable def rescaleRingEquiv (c : Aˣ) :
    HeckeAlgebra ((c : A) • μ) ≃+* HeckeAlgebra μ where
  toFun f := ⟨(c : A) • f.toCompactlySupported⟩
  invFun f := ⟨((c⁻¹ : Aˣ) : A) • f.toCompactlySupported⟩
  left_inv f := by
    ext1
    simp [smul_smul]
  right_inv f := by
    ext1
    simp [smul_smul]
  map_mul' f₁ f₂ := by
    ext1
    simp [smul_smul]
  map_add' f₁ f₂ := by
    ext1
    simp

/-- {lean}`rescaleRingEquiv μ c` multiplies the underlying function by {lean}`c`. -/
@[simp]
theorem toCompactlySupported_rescaleRingEquiv (c : Aˣ) (f : HeckeAlgebra ((c : A) • μ)) :
    (rescaleRingEquiv μ c f).toCompactlySupported = (c : A) • f.toCompactlySupported :=
  (rfl)

/-- The inverse of {lean}`rescaleRingEquiv μ c` multiplies the underlying function by $`c^{-1}`. -/
@[simp]
theorem toCompactlySupported_rescaleRingEquiv_symm (c : Aˣ) (f : HeckeAlgebra μ) :
    ((rescaleRingEquiv μ c).symm f).toCompactlySupported =
      ((c⁻¹ : Aˣ) : A) • f.toCompactlySupported :=
  (rfl)

/-- {lean}`rescaleRingEquiv μ c` is {lean}`A`-linear. -/
theorem rescaleRingEquiv_smul (c : Aˣ) (a : A) (f : HeckeAlgebra ((c : A) • μ)) :
    rescaleRingEquiv μ c (a • f) = a • rescaleRingEquiv μ c f := by
  ext1
  simp [toCompactlySupported_smul, smul_comm a (c : A)]

end HeckeAlgebra

end TauCeti
