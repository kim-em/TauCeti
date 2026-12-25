/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.BaseChange.Basic
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatibility of finite free base change with bounded coefficient extension

Let $`X` be a profinite space, $`R` a compact topological commutative ring, $`O` a Hausdorff
topological $`R`-algebra with continuous $`R`-action, and $`j : O \to K` a uniformly bounded ring
homomorphism into a complete ultrametric normed commutative ring $`K`. Two operations move measures
across the diagram $`R \to O \to K`:

* when $`O` is finite and free over $`R`,
  {name}`AbstractMeasure.extendScalars` $`O`, a semilinear map $`D(X, R) \to D(X, O)` over
  {name}`algebraMap` $`R` $`O`, and its tensor lift {name}`AbstractMeasure.baseChangeLinearEquiv`
  $`O`, an $`O`-linear equivalence $`O \otimes_R D(X, R) \simeq_{O} D(X, O)`;
* {name}`AbstractMeasure.extendCoefficients` $`j` $`hj`, an additive map from $`D(X, O)` to
  $`D(X, K)`, extending integral coefficients into $`K` via locally constant functions and
  ultrametric completion.

This file proves that these constructions are compatible without assuming continuity of $`j`:

* for finite free $`O`,
  $`\operatorname{extendCoefficients}(j, hj, \operatorname{extendScalars}(O, \mu))` equals the
  coefficient extension of $`\mu` along {name}`RingHom.comp` of $`j` with {name}`algebraMap` $`R`
  $`O` ({forward}`AbstractMeasure.extendCoefficients_extendScalars`), and for an $`R`-algebra map
  $`j` from $`O` to $`K` with uniformly bounded image it equals the extension along
  {name}`algebraMap` $`R` $`K` ({forward}`AbstractMeasure.extendCoefficients_algHom_extendScalars`);
* in any finite $`R`-basis $`b` of $`O`, the extension of every $`\nu \in D(X, O)` decomposes via
  the coordinate retractions $`\operatorname{mapScalars}(\operatorname{coord}_b(i), \nu)`
  ({forward}`AbstractMeasure.extendCoefficients_eq_sum_basis`);
* on a profinite topological monoid $`G`, extended character integration
  {name}`ContinuousMonoidHom.extendedCharacterRingHom` decomposes correspondingly in any finite
  $`R`-basis $`b` of $`O` ({forward}`ContinuousMonoidHom.extendedCharacterRingHom_eq_sum_basis`).

Use {tactic}`simp` with {name}`AbstractMeasure.baseChangeLinearEquiv_tmul`,
{name}`AbstractMeasure.coe_baseChangeAlgEquiv`, and {name}`AbstractMeasure.extendCoefficients_smul`
to evaluate coefficient extension and character integration on base-changed pure tensors. Examples
for $`\mathbb{Z}_p`-algebras, including the Amice-transform calculation, are in
{module -checked}`TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Examples`.

## References

* J. Rodrigues Jacinto and C. Williams,
  [_An introduction to p-adic L-functions_](https://doi.org/10.2140/ent.2025.4.101),
  Essential Number Theory *4* (2025), no. 1, 101–216, Proposition 3.16 and Remark 3.28.
-/

public noncomputable section

open ContinuousMap

namespace AbstractMeasure

section ProfiniteSpace

variable {X R O K : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
  [Algebra R O] [ContinuousSMul R O] [Module.Free R O] [Module.Finite R O]
  [NormedCommRing K] [CompleteSpace K] [IsUltrametricDist K] {B : ℝ}

/-- Extending scalars from {lean}`R` to {lean}`O` and then extending coefficients along the
uniformly bounded map {lean}`j : O →+* K` agrees with extending coefficients directly along
{lean}`j.comp (algebraMap R O)`, without assuming continuity of {lean}`j`. -/
@[simp]
theorem extendCoefficients_extendScalars (j : O →+* K) (hj : ∀ a, ‖j a‖ ≤ B) (μ : D(X, R)) :
    extendCoefficients j hj (extendScalars O μ) =
      extendCoefficients (j.comp (algebraMap R O)) (fun r ↦ hj (algebraMap R O r)) μ :=
  finiteProjection_ext _ _ fun q ↦ by
    ext a
    simp

/-- When {lean}`K` is an {lean}`R`-algebra and {lean}`j : O →ₐ[R] K` is a uniformly bounded
{lean}`R`-algebra homomorphism, extending {lean}`extendScalars O μ` along {lean}`j` agrees with
extending {lean}`μ` along {lean}`algebraMap R K`. -/
@[simp]
theorem extendCoefficients_algHom_extendScalars [Algebra R K] (j : O →ₐ[R] K)
    (hj : ∀ a, ‖j a‖ ≤ B) (μ : D(X, R)) :
    extendCoefficients (j : O →+* K) hj (extendScalars O μ) =
      extendCoefficients (B := B) (algebraMap R K)
        (fun r ↦ by simpa only [AlgHom.commutes] using hj (algebraMap R O r)) μ :=
  (extendCoefficients_extendScalars (j : O →+* K) hj μ).trans <| by
    simp only [j.comp_algebraMap]

omit [Module.Free R O] [Module.Finite R O] in
/-- In any finite {lean}`R`-basis {lean}`b` of {lean}`O`, the coefficient extension of an arbitrary
{lean}`O`-valued measure $`\nu \in D(X, O)` decomposes as a {lean}`K`-linear combination of the
extensions of its {lean}`R`-valued coordinate retractions {name}`AbstractMeasure.mapScalars`
({lean}`b.coord` $`i`) {lean}`ν`. -/
theorem extendCoefficients_eq_sum_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι R O)
    (j : O →+* K) (hj : ∀ a, ‖j a‖ ≤ B) (ν : D(X, O)) :
    letI : Module.Finite R O := Module.Finite.of_basis b
    extendCoefficients j hj ν =
      ∑ i : ι, j (b i) •
        extendCoefficients (j.comp (algebraMap R O)) (fun r ↦ hj (algebraMap R O r))
          (mapScalars (b.coord i) ν) := by
  have : Module.Free R O := Module.Free.of_basis b
  have : Module.Finite R O := Module.Finite.of_basis b
  have hν : ν = baseChangeLinearEquiv O (∑ i : ι, b i ⊗ₜ[R] mapScalars (b.coord i) ν) := by
    rw [← baseChangeLinearEquiv_symm_apply b ν, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [hν]
  simp [map_sum]

end ProfiniteSpace

end AbstractMeasure

namespace ContinuousMonoidHom

open AbstractMeasure

variable {G R O K : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] [Monoid G] [ContinuousMul G]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
  [Algebra R O] [ContinuousSMul R O] [Module.Free R O] [Module.Finite R O]
  [NormedCommRing K] [CompleteSpace K] [IsUltrametricDist K] {B : ℝ}

omit [Module.Free R O] [Module.Finite R O] in
/-- In any finite {lean}`R`-basis {lean}`b` of {lean}`O`, extended character integration of an
arbitrary {lean}`O`-valued measure $`\nu \in D(G, O)` decomposes as a {lean}`K`-linear combination
of the extended character integrals of its {lean}`R`-valued coordinate retractions
{name}`AbstractMeasure.mapScalars` ({lean}`b.coord` $`i`) {lean}`ν`. -/
theorem extendedCharacterRingHom_eq_sum_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι R O)
    (χ : G →ₜ* K) (j : O →+* K) (hj : ∀ a, ‖j a‖ ≤ B) (ν : D(G, O)) :
    letI : Module.Finite R O := Module.Finite.of_basis b
    χ.extendedCharacterRingHom j hj ν =
      ∑ i : ι, j (b i) *
        χ.extendedCharacterRingHom (j.comp (algebraMap R O))
          (fun r ↦ hj (algebraMap R O r)) (mapScalars (b.coord i) ν) := by
  have h := congrArg (fun μ : D(G, K) ↦ toCLMEquiv μ χ.toContinuousMap)
    (extendCoefficients_eq_sum_basis b j hj ν)
  rw [map_sum] at h
  simpa using h

end ContinuousMonoidHom
