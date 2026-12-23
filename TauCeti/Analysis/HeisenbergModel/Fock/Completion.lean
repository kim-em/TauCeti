/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.HilbertBasis
public import TauCeti.Analysis.HeisenbergModel.HilbertCompletion
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.Normed.Operator.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# The completion of the Fock space is the Bargmann space

Let $`\mathcal{F}(\varepsilon)` be the Fock space ({name}`TauCeti.Fock.FockSpace`) and
$`\mathcal{B}` the Bargmann space of entire functions $`F` on $`\iota \to \mathbb{C}` with
$`\int |F(z)|^2 \exp(-|z|^2) \, d\mu(z) < \infty`, for $`\mu = \pi^{-|\iota|} dz`
({name}`TauCeti.Fock.bargmannSpace`). The Bargmann map
$`\mathfrak{b} : \mathcal{F}(\varepsilon) \to \mathcal{B}`,
$`(\mathfrak{b} v)(z) = \exp(|z|^2 / 2) \, v(\zeta(z))` ({name}`TauCeti.Fock.bargmannL2`), preserves
the inner product $`\langle v, w \rangle = \int \operatorname{conj}(v(x)) \cdot w(x) \, d\mu(x)` of
$`\mathcal{F}(\varepsilon)` and has dense range. Since $`\mathcal{B}` is complete, $`\mathfrak{b}`
extends to a unitary isomorphism, a linear isometric equivalence, of the completion of
$`\mathcal{F}(\varepsilon)` for $`\langle \cdot, \cdot \rangle`
({name}`TauCeti.ReproducingModel.HilbertCompletion`) onto $`\mathcal{B}`.

For a multi-index $`\alpha`, a finitely supported function from $`\iota` to $`\mathbb{N}`, write
$`X^{\alpha}` for the monomial, $`\alpha! = \prod_{i} (\alpha(i))!` and $`v_{X^{\alpha}}` for the
polynomial vector of $`X^{\alpha}` in $`\mathcal{F}(\varepsilon)` ({name}`TauCeti.Fock.polyVector`).
As $`\mathfrak{b} v_{X^{\alpha}} = X^{\alpha}` and the normalised monomials
$`(\alpha!)^{-1/2} X^{\alpha}` form a Hilbert basis of $`\mathcal{B}`
({name}`TauCeti.Fock.monomialBasis`), the vectors $`(\alpha!)^{-1/2} v_{X^{\alpha}}` form a Hilbert
basis, that is a complete orthonormal family, of the completion of $`\mathcal{F}(\varepsilon)`.

## Main definitions

* {forward}`TauCeti.Fock.bargmannUnitary`: the unitary isomorphism of the completion of
  $`\mathcal{F}(\varepsilon)` for $`\langle \cdot, \cdot \rangle` onto $`\mathcal{B}` extending
  $`\mathfrak{b}`.
* {forward}`TauCeti.Fock.completionMonomialBasis`: the Hilbert basis
  $`\alpha \mapsto (\alpha!)^{-1/2} v_{X^{\alpha}}` of the completion of
  $`\mathcal{F}(\varepsilon)`.

## Main results

* {forward}`TauCeti.Fock.bargmannUnitary_toHilbertCompletion`: on $`\mathcal{F}(\varepsilon)` it is
  $`\mathfrak{b}`.
* {forward}`TauCeti.Fock.bargmannUnitary_symm_bargmannL2`: its inverse maps $`\mathfrak{b} v` to
  $`v`.
* {forward}`TauCeti.Fock.completionMonomialBasis_apply`: the basis vector of index $`\alpha` is
  $`(\alpha!)^{-1/2} v_{X^{\alpha}}`.
* {forward}`TauCeti.Fock.bargmannUnitary_completionMonomialBasis`: the extension of $`\mathfrak{b}`
  maps it to the normalised monomial $`(\alpha!)^{-1/2} X^{\alpha}`.
-/

public noncomputable section

namespace TauCeti.Fock

open ReproducingModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-- The Bargmann map on the pre-Hilbert space of $`\mathcal{F}(\varepsilon)`, as a linear isometry
into $`\mathcal{B}`. -/
private def bargmannIsometry :
    PreHilbert (heisenbergDatum ε) (measure ι) (gaussian ι) →ₗᵢ[ℂ] bargmannSpace ι :=
  (bargmannL2 ε ∘ₗ toPreHilbert.symm.toLinearMap).isometryOfInner fun v w ↦ by
    obtain ⟨v, rfl⟩ := toPreHilbert.surjective v
    obtain ⟨w, rfl⟩ := toPreHilbert.surjective w
    simpa using inner_bargmannL2 v w

private theorem bargmannIsometry_toPreHilbert (v : FockSpace ε) :
    bargmannIsometry ε (toPreHilbert v) = bargmannL2 ε v := by
  simp [bargmannIsometry]

/-- The Bargmann map: the unitary isomorphism of the completion of the Fock space
$`\mathcal{F}(\varepsilon)` for its inner product
$`\langle v, w \rangle = \int \operatorname{conj}(v(x)) \cdot w(x) \, d\mu(x)` onto the Bargmann
space $`\mathcal{B}` that extends $`\mathfrak{b} : \mathcal{F}(\varepsilon) \to \mathcal{B}`,
$`(\mathfrak{b} v)(z) = \exp(|z|^2 / 2) \, v(\zeta(z))`. -/
def bargmannUnitary :
    HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι) ≃ₗᵢ[ℂ] bargmannSpace ι :=
  LinearIsometryEquiv.ofSurjective (bargmannIsometry ε).fromCompletion <|
    (bargmannIsometry ε).fromCompletion_surjective_of_denseRange <| by
      simpa only [DenseRange, bargmannIsometry, LinearMap.coe_isometryOfInner, LinearMap.coe_comp,
        LinearEquiv.coe_toLinearMap, toPreHilbert.symm.surjective.range_comp]
        using denseRange_bargmannL2 (ε := ε)

/-- On the Fock space, the extension of the Bargmann map to the completion is $`\mathfrak{b}`. -/
@[simp]
theorem bargmannUnitary_toHilbertCompletion (v : FockSpace ε) :
    bargmannUnitary ε (toHilbertCompletion v) = bargmannL2 ε v := by
  rw [toHilbertCompletion_apply, ← bargmannIsometry_toPreHilbert]
  exact (bargmannIsometry ε).fromCompletion_apply_coe _

/-- The inverse of the extension of the Bargmann map sends $`\mathfrak{b} v` to {lean}`v`. -/
@[simp]
theorem bargmannUnitary_symm_bargmannL2 (v : FockSpace ε) :
    (bargmannUnitary ε).symm (bargmannL2 ε v) = toHilbertCompletion v := by
  rw [LinearIsometryEquiv.symm_apply_eq, bargmannUnitary_toHilbertCompletion]

/-- *The normalised monomial vectors form a Hilbert basis of the completion of the Fock space*: the
Hilbert basis of the completion of $`\mathcal{F}(\varepsilon)` for $`\langle \cdot, \cdot \rangle`
whose vector of index $`\alpha`, a finitely supported function from $`\iota` to $`\mathbb{N}`, is
$`(\alpha!)^{-1/2} v_{X^{\alpha}}`, for the polynomial vector $`v_{X^{\alpha}}` of the monomial
$`X^{\alpha}` and $`\alpha! = \prod_{i} (\alpha(i))!`
({forward}`TauCeti.Fock.completionMonomialBasis_apply`). It is the Hilbert basis of normalised
monomials of the Bargmann space, transported by the inverse of {lean}`bargmannUnitary ε`. -/
def completionMonomialBasis :
    HilbertBasis (ι →₀ ℕ) ℂ (HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι)) :=
  (monomialBasis ι).mapₗᵢ (bargmannUnitary ε).symm

/-- The extension of the Bargmann map sends the basis vector of index {lean}`α` of
{lean}`completionMonomialBasis ε` to the normalised monomial $`(\alpha!)^{-1/2} X^{\alpha}` of the
Bargmann space. -/
theorem bargmannUnitary_completionMonomialBasis (α : ι →₀ ℕ) :
    bargmannUnitary ε (completionMonomialBasis ε α) = monomialBasis ι α := by
  simp [completionMonomialBasis]

/-- The basis vector of index {lean}`α` of {lean}`completionMonomialBasis ε` is
$`(\alpha!)^{-1/2} v_{X^{\alpha}}`, the normalised polynomial vector of the monomial $`X^{\alpha}`,
with $`\alpha! = \prod_{i} (\alpha(i))!`. -/
@[simp]
theorem completionMonomialBasis_apply (α : ι →₀ ℕ) :
    completionMonomialBasis ε α = ((Real.sqrt (α.prod fun _ n ↦ (n.factorial : ℝ)))⁻¹ : ℂ) •
      toHilbertCompletion (polyVector ε (MvPolynomial.monomial α 1)) := by
  rw [← (bargmannUnitary ε).injective.eq_iff]
  simp [bargmannUnitary_completionMonomialBasis]

end TauCeti.Fock
