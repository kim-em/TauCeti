/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Envelope
import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.RingTheory.DividedPowers.DPMorphism
import TauCeti.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison of divided power algebras with the rational pre-envelope

Let $`T` be a commutative ring, $`J \subseteq T` a subset, and $`D` a $`T`-algebra carrying divided
powers $`\gamma`, a term of {name}`DividedPowers` $`I`, on an ideal $`I` containing the image of
$`J`. For any $`x : T` with $`\operatorname{algebraMap}(T, D, x) \in I` and any $`T`-algebra map
$`f : D \to T \otimes_{\mathbb{Z}} \mathbb{Q}`, the factorial identity
({name}`DividedPowers.map_dpow_eq_inverse_mul_pow`) forces
$`f(\operatorname{dpow}_\gamma(n, \operatorname{algebraMap}(T, D, x))) = x^n \otimes_{\mathbb{Z}} (n!)^{-1}`
({forward}`DividedPowers.algHom_dpow_algebraMap_eq_tmul`).

When $`D` is generated as a $`T`-algebra by the divided powers
$`\operatorname{dpow}_\gamma(n, \operatorname{algebraMap}(T, D, x))` for $`x \in J`, the range of
$`f` is {forward}`TauCeti.rationalPDPreEnvelope` of $`T` and $`J`
({forward}`TauCeti.rationalPDPreEnvelope.range_eq_of_adjoin_dpow`). This yields:

* {forward}`TauCeti.rationalPDPreEnvelope.comparisonHom`: the surjective $`T`-algebra homomorphism
  from $`D` to {forward}`TauCeti.rationalPDPreEnvelope` of $`T` and $`J`
  ({forward (full := TauCeti.rationalPDPreEnvelope.comparisonHom_surjective)}`comparisonHom_surjective`).
* {forward}`TauCeti.rationalPDPreEnvelope.completedComparisonHom`,
  {forward}`TauCeti.rationalPDPreEnvelope.completedComparisonHom_of`, and
  {forward}`TauCeti.rationalPDPreEnvelope.completedComparisonHom_surjective`: the induced
  $`T`-algebra surjection from {name}`AdicCompletion` of $`D` at {name}`Ideal.span` of $`p` to
  {name}`TauCeti.completedPDEnvelope` of $`p` and $`J`.

## References

* P. Berthelot and A. Ogus, _Notes on crystalline cohomology_, Princeton Univ. Press (1978), §3.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean][DividedPowerEnvelope].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[DividedPowerEnvelope]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean
-/

public section

open scoped Nat TensorProduct

section DividedPowerEval

variable {T D : Type*} [CommRing T] [CommRing D] [Algebra T D] {I : Ideal D}

/-- For $`x : T` with {lean}`algebraMap T D x ∈ I`, any {lean}`T`-algebra map
{lean}`f : D →ₐ[T] T ⊗[ℤ] ℚ` sends {lean}`γ.dpow n (algebraMap T D x)` to
{lean}`(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹`. -/
theorem DividedPowers.algHom_dpow_algebraMap_eq_tmul (γ : DividedPowers I)
    (f : D →ₐ[T] T ⊗[ℤ] ℚ) {x : T} (hx : algebraMap T D x ∈ I) (n : ℕ) :
    f (γ.dpow n (algebraMap T D x)) = (x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ := by
  have hu : IsUnit (n ! : T ⊗[ℤ] ℚ) :=
    IsUnit.of_mul_eq_one ((1 : T) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹) <| by
      rw [Algebra.TensorProduct.factorial_mul_tmul_factorial_inv, Algebra.TensorProduct.one_def]
  have h := γ.map_dpow_eq_inverse_mul_pow f.toRingHom hu hx
  have hinv : Ring.inverse (n ! : T ⊗[ℤ] ℚ) * ((x ^ n) ⊗ₜ[ℤ] (1 : ℚ)) =
      (x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ :=
    (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hu).mpr
      (Algebra.TensorProduct.factorial_mul_tmul_factorial_inv (R := ℤ) (B := ℚ) (x ^ n) n).symm
  simpa [f.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_pow,
    hinv] using h

end DividedPowerEval

namespace TauCeti.rationalPDPreEnvelope

variable {T D : Type*} [CommRing T] [CommRing D] [Algebra T D] {J : Set T} {I : Ideal D}

/-- If {lean}`D` is generated over {lean}`T` by the divided powers
$`\operatorname{dpow}_\gamma(n, \operatorname{algebraMap}(T, D, x))` for $`x \in J`, then the range
of any {lean}`T`-algebra map {lean}`f : D →ₐ[T] T ⊗[ℤ] ℚ` equals {lean}`rationalPDPreEnvelope T J`.
-/
theorem range_eq_of_adjoin_dpow (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    f.range = rationalPDPreEnvelope T J := by
  rw [← Algebra.map_top, ← hgen, AlgHom.map_adjoin, rationalPDPreEnvelope_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, n, rfl⟩, rfl⟩
    exact ⟨x, hx, n, (γ.algHom_dpow_algebraMap_eq_tmul f (hJ x hx) n).symm⟩
  · rintro ⟨x, hx, n, rfl⟩
    exact ⟨γ.dpow n (algebraMap T D x), ⟨x, hx, n, rfl⟩,
      γ.algHom_dpow_algebraMap_eq_tmul f (hJ x hx) n⟩

/-- When {lean}`D` is generated over {lean}`T` by the divided powers of {lean}`J`, any
{lean}`T`-algebra map {lean}`f : D →ₐ[T] T ⊗[ℤ] ℚ` corestricts to a {lean}`T`-algebra map
{lean}`D →ₐ[T] rationalPDPreEnvelope T J`. -/
noncomputable def comparisonHom (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    D →ₐ[T] rationalPDPreEnvelope T J :=
  f.codRestrict (rationalPDPreEnvelope T J) fun d =>
    (range_eq_of_adjoin_dpow γ f hJ hgen) ▸ ⟨d, rfl⟩

/-- The underlying element of {lean}`comparisonHom γ f hJ hgen d` in
$`T \otimes_{\mathbb{Z}} \mathbb{Q}` is {lean}`f d`. -/
@[simp]
theorem coe_comparisonHom_apply (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) (d : D) :
    (comparisonHom γ f hJ hgen d : T ⊗[ℤ] ℚ) = f d := by
  simp [comparisonHom]

/-- Under the generation hypothesis, {name}`comparisonHom` is surjective onto
{lean}`rationalPDPreEnvelope T J`. -/
theorem comparisonHom_surjective (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    Function.Surjective (comparisonHom γ f hJ hgen) := by
  rintro ⟨y, hy⟩
  rw [← range_eq_of_adjoin_dpow γ f hJ hgen] at hy
  rcases hy with ⟨d, rfl⟩
  exact ⟨d, Subtype.ext (coe_comparisonHom_apply γ f hJ hgen d)⟩

/-- The {lean}`T`-algebra homomorphism from the {lean}`p`-adic completion of {lean}`D` to
{lean}`completedPDEnvelope p J` induced by {name}`comparisonHom`. -/
noncomputable def completedComparisonHom (p : ℕ) (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    AdicCompletion (Ideal.span {(p : D)}) D →ₐ[T] completedPDEnvelope p J :=
  AdicCompletion.mapₐ (comparisonHom γ f hJ hgen) (Ideal.span_le.mpr (by simp))

/-- {name}`completedComparisonHom` extends {name}`comparisonHom` along the canonical completion
maps. -/
@[simp]
theorem completedComparisonHom_of (p : ℕ) (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) (d : D) :
    completedComparisonHom p γ f hJ hgen (AdicCompletion.of (Ideal.span {(p : D)}) D d) =
      AdicCompletion.of (Ideal.span {(p : rationalPDPreEnvelope T J)})
        (rationalPDPreEnvelope T J) (comparisonHom γ f hJ hgen d) :=
  AdicCompletion.mapₐ_of _ _ d

/-- Under the generation hypothesis, the induced {lean}`T`-algebra homomorphism from the
{lean}`p`-adic completion of {lean}`D` to {lean}`completedPDEnvelope p J` is surjective. -/
theorem completedComparisonHom_surjective (p : ℕ) (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    Function.Surjective (completedComparisonHom p γ f hJ hgen) := by
  unfold completedComparisonHom
  refine AdicCompletion.mapₐ_surjective (S' := rationalPDPreEnvelope T J)
    (comparisonHom γ f hJ hgen) _
    ((Ideal.Quotient.mk_surjective (I := Ideal.span {(p : rationalPDPreEnvelope T J)})).comp
      (comparisonHom_surjective γ f hJ hgen)) ?_
  simp [Ideal.map_span]

end TauCeti.rationalPDPreEnvelope
