/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ParameterFamily
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import TauCeti.LinearAlgebra.Basis.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational evaluation of bounded-degree polynomials at a tuple of a number field

Let $`K` be a number field and $`\kappa : \sigma \to K` a tuple. Evaluating at $`\kappa` the
rational polynomials of total degree at most $`d` gives a $`\mathbb{Q}`-subspace

  $`W` is the image of {name}`MvPolynomial.restrictTotalDegree` $`\sigma`, $`\mathbb{Q}`, $`d` under
  the map ({name}`Submodule.map`) induced by {name}`MvPolynomial.aeval` $`\kappa`

of $`K`. Its complex counterpart is the value map at the conjugate points of $`\kappa`: the complex
polynomials of total degree at most $`d` are evaluated at the points
$`(\tau (\kappa j))_j \in \mathbb{C}^{\sigma}`, one for each complex embedding $`\tau`, a ring
homomorphism from $`K` to $`\mathbb{C}`, which is {name}`TauCeti.firstJetValueMap` at these points.

This file shows that the two have the same rank. The vectors of conjugates $`(\tau x)_{\tau}` of the
elements $`x` of any $`\mathbb{Q}`-subspace $`W` of $`K` span a complex subspace of dimension
$`\dim_{\mathbb{Q}} W` ({name}`TauCeti.NumberField.finrank_span_canonicalEmbedding_image`), and for
the subspace of values of bounded-degree polynomials this complex span is exactly the range of the
complex value map ({forward}`TauCeti.NumberField.range_firstJetValueMap_conjugate`), since both are
spanned by the conjugate vectors of the monomials $`\kappa^{\alpha}` with $`|\alpha| \le d`. Hence
the complex value map at the conjugate points is onto the space $`\mathbb{C}^{E}` of complex vectors
indexed by the set $`E` of ring homomorphisms from $`K` to $`\mathbb{C}` if and only if every
element of $`K` is the value at $`\kappa` of a rational polynomial of total degree at most $`d`
({forward}`TauCeti.NumberField.firstJetValueMap_conjugate_surjective_iff`). In matrix terms, the
complex matrix of the value map is the rational matrix of bounded evaluation in a
$`\mathbb{Q}`-basis of $`K` multiplied by the invertible embedding matrix of that basis, so both
have the same rank.

In particular, if the conjugate points of $`\kappa` are well poised in degree $`d`, so that values
and first derivatives at them can be prescribed independently, then their values alone can be
prescribed, so rational bounded evaluation at $`\kappa` is onto $`K`, polynomial evaluation
$`\mathbb{Q}[X] \to K` at $`\kappa` is surjective, and $`\kappa` generates $`K` as a
$`\mathbb{Q}`-algebra. This is how generators of a number field are obtained from a nonvanishing
first-jet minor in Couveignes' construction of small models of number fields.

The surjectivity is over $`\mathbb{Q}` only. For $`\kappa = \sqrt{5}` in $`\mathbb{Q}(\sqrt{5})` and
$`d = 1`, the rational values $`a + b\sqrt{5}` exhaust the field, but the integral values form
$`\mathbb{Z}[\sqrt{5}]`, of index $`2` in the ring of integers. Conversely, at $`\kappa = 0` in a
quadratic field every rational polynomial value is rational, and the conjugate value map has rank
$`1`.

## Main results

* {forward}`TauCeti.NumberField.range_firstJetValueMap_conjugate`: the range of the complex value
  map at the conjugate points of $`\kappa` is the complex span of the conjugate vectors of the
  rational values at $`\kappa` of the polynomials of total degree at most $`d`.
* {forward}`TauCeti.NumberField.firstJetValueMap_conjugate_surjective_iff`: the complex value map at
  the conjugate points is onto if and only if rational evaluation at $`\kappa` of the polynomials of
  total degree at most $`d` is onto $`K`.
* {forward}`TauCeti.NumberField.map_aeval_restrictTotalDegree_eq_top_of_wellPoised`: if the
  conjugate points of $`\kappa` are well poised in degree $`d`, then rational bounded evaluation at
  $`\kappa` is onto $`K`.
* {forward}`TauCeti.NumberField.aeval_surjective_of_firstJetValueMap_surjective`: if the complex
  value map at the conjugate points of $`\kappa` is onto, then polynomial evaluation at $`\kappa` is
  surjective, so $`\kappa` generates $`K` as a $`\mathbb{Q}`-algebra
  ({name (scope := "TauCeti.Algebra.MvPolynomial.Eval")}`MvPolynomial.aeval_surjective_iff_adjoin_range_eq_top`).

## References

* J.-M. Couveignes, _Enumerating number fields_, Ann. of Math. 192 (2020), 487–497, §3, p. 492.
-/

public section

open Module MvPolynomial NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-! ### Bounded evaluation at a tuple and at its conjugates -/

variable {σ : Type*} (κ : σ → K) (d : ℕ)

/-- The value of a monomial at the conjugate points of {lean}`κ` is the vector of conjugates of its
value at {lean}`κ`. -/
theorem firstJetValueMap_conjugate_basisRestrictTotalDegree (s : {s : σ →₀ ℕ // s.degree ≤ d}) :
    firstJetValueMap (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d (basisRestrictTotalDegree σ ℂ d s) =
      canonicalEmbedding K (aeval κ (monomial (s : σ →₀ ℕ) (1 : ℚ))) := by
  funext τ
  simp [eval_monomial, aeval_monomial, map_finsuppProd]

/-- The range of the complex value map at the conjugate points $`(\tau (\kappa j))_j` of {lean}`κ`
is the complex span of the conjugate vectors of the values at {lean}`κ` of the rational polynomials
of total degree at most {lean}`d`. Both are spanned by the conjugate vectors of the monomials
$`\kappa^{\alpha}` with $`|\alpha| \le d`. -/
theorem range_firstJetValueMap_conjugate :
    LinearMap.range (firstJetValueMap (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d) =
      Submodule.span ℂ
        (canonicalEmbedding K '' (restrictTotalDegree σ ℚ d).map (aeval κ).toLinearMap) := by
  -- The conjugate vectors of the rational values at `κ` span the same complex subspace as the
  -- conjugate vectors of the values of the monomial basis.
  have hspan : Submodule.span ℂ
      (canonicalEmbedding K '' (restrictTotalDegree σ ℚ d).map (aeval κ).toLinearMap) =
        Submodule.span ℂ (Set.range fun s ↦ canonicalEmbedding K
          (aeval κ (basisRestrictTotalDegree σ ℚ d s : MvPolynomial σ ℚ))) := by
    rw [Submodule.map_coe, ← Set.image_comp]
    exact (basisRestrictTotalDegree σ ℚ d).span_image
      ((canonicalEmbedding K).toRatAlgHom.toLinearMap ∘ₗ (aeval κ).toLinearMap)
  rw [hspan, LinearMap.range_eq_map, ← (basisRestrictTotalDegree σ ℂ d).span_eq,
    Submodule.map_span, ← Set.range_comp]
  congr 2
  funext s
  simpa using firstJetValueMap_conjugate_basisRestrictTotalDegree κ d s

/-- The complex value map at the conjugate points $`(\tau (\kappa j))_j` of {lean}`κ` in degree
{lean}`d` is onto if and only if every element of {lean}`K` is the value at {lean}`κ` of a rational
polynomial of total degree at most {lean}`d`. -/
theorem firstJetValueMap_conjugate_surjective_iff :
    Function.Surjective (firstJetValueMap (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d) ↔
      (restrictTotalDegree σ ℚ d).map (aeval κ).toLinearMap = ⊤ := by
  rw [← LinearMap.range_eq_top, range_firstJetValueMap_conjugate,
    span_canonicalEmbedding_image_eq_top_iff]

variable {κ d}

/-- If the conjugate points $`(\tau (\kappa j))_j` of {lean}`κ` are well poised in degree {lean}`d`,
then every element of {lean}`K` is the value at {lean}`κ` of a rational polynomial of total degree
at most {lean}`d`. -/
theorem map_aeval_restrictTotalDegree_eq_top_of_wellPoised
    (h : WellPoised (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d) :
    (restrictTotalDegree σ ℚ d).map (aeval κ).toLinearMap = ⊤ :=
  (firstJetValueMap_conjugate_surjective_iff κ d).1 h.firstJetValueMap_surjective

/-- If the complex value map at the conjugate points $`(\tau (\kappa j))_j` of {lean}`κ` is onto in
some degree, then evaluation of rational polynomials at {lean}`κ` is onto {lean}`K`. -/
theorem aeval_surjective_of_firstJetValueMap_surjective
    (h : Function.Surjective (firstJetValueMap (fun (τ : K →+* ℂ) j ↦ τ (κ j)) d)) :
    Function.Surjective (aeval κ : MvPolynomial σ ℚ →ₐ[ℚ] K) := by
  intro x
  obtain ⟨f, -, hf⟩ := (Submodule.mem_map (f := (aeval κ).toLinearMap)).1
    (((firstJetValueMap_conjugate_surjective_iff κ d).1 h).ge (Submodule.mem_top (x := x)))
  exact ⟨f, hf⟩

end TauCeti.NumberField
