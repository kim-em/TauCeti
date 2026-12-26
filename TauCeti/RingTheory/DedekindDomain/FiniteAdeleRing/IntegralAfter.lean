/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import scripts.DocRoles

set_option doc.verso true

/-!
# Vectors of finite adeles that become $`S`-integral after scaling

Let $`R` be a Dedekind domain with fraction field $`K`, let $`\delta \in R` and let $`S` be a set of
places of $`R`. A vector $`x` of $`\mathbb{A}_f^i` is _$`\delta`-integral outside $`S`_ if every
coordinate of $`\delta x` is integral at every place outside $`S`. These vectors form an additive
subgroup of $`\mathbb{A}_f^i` that contains the integral vectors $`\hat{O}^i`. For a prime $`p` and
$`S` the places not above $`p`, these are the vectors that are $`\delta`-integral above $`p`.

## Main definitions

* {forward}`IsDedekindDomain.FiniteAdeleRing.integralAfter` of $`R`, $`K`, $`\iota`, $`\delta`,
  $`S`: the additive subgroup of $`\iota \to \operatorname{FiniteAdeleRing}(R, K)`
  of the vectors $`x` with $`\delta x` integral outside $`S`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.mem_integralAfter`: membership is $`S`-integrality of
  every coordinate of $`\delta x`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.piIntegralAdeles_le_integralAfter`: $`\hat{O}^i` is
  contained in every {forward}`IsDedekindDomain.FiniteAdeleRing.integralAfter` subgroup.
* {forward}`IsDedekindDomain.FiniteAdeleRing.mulVec_mem_integralAfter`: multiplying by a matrix
  whose entries are integral outside $`S` preserves
  {forward}`IsDedekindDomain.FiniteAdeleRing.integralAfter` of $`R`, $`K`, $`\iota`, $`\delta`,
  $`S`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files [grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean][IntegralVacuum] (the source's
definition New.Parameters.integralAfter) and
[grh/src/New/Derivatives/Vacuum/JetIntegrality.lean][JetIntegrality] (the source's lemma
New.Parameters.integralAfter.stdLattice\_le, the source's lemma
New.Parameters.mulVec\_mem\_integralAfter), generalized from the cyclotomic fields there to any
Dedekind domain and any set of places.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[IntegralVacuum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean
[JetIntegrality]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/JetIntegrality.lean
-/

public section

noncomputable section

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (ι : Type*)

/-- The vectors $`x` of $`\mathbb{A}_f^i` that are *{lean}`δ`-integral outside {lean}`S`*: every
coordinate of $`\delta x` is integral at every place outside {lean}`S`. -/
def integralAfter (δ : R) (S : Set (HeightOneSpectrum R)) :
    AddSubgroup (ι → FiniteAdeleRing R K) :=
  (AddSubgroup.pi Set.univ fun _ ↦ (sIntegralAdeles R K S).toSubring.toAddSubgroup).comap
    ((AddMonoidHom.mulLeft (algebraMap R (FiniteAdeleRing R K) δ)).compLeft ι)

variable {R K ι}

/-- {lean}`integralAfter R K ι δ S` is the preimage under multiplication by {lean}`δ` of the vectors
whose coordinates are all integral outside {lean}`S`. -/
theorem integralAfter_def (δ : R) (S : Set (HeightOneSpectrum R)) :
    integralAfter R K ι δ S =
      (AddSubgroup.pi Set.univ fun _ ↦ (sIntegralAdeles R K S).toSubring.toAddSubgroup).comap
        ((AddMonoidHom.mulLeft (algebraMap R (FiniteAdeleRing R K) δ)).compLeft ι) :=
  (rfl)

/-- A vector is {lean}`δ`-integral outside {lean}`S` exactly when every coordinate of $`\delta x` is
integral outside {lean}`S`. -/
@[simp]
theorem mem_integralAfter {δ : R} {S : Set (HeightOneSpectrum R)} {x : ι → FiniteAdeleRing R K} :
    x ∈ integralAfter R K ι δ S ↔
      ∀ i, algebraMap R (FiniteAdeleRing R K) δ * x i ∈ sIntegralAdeles R K S := by
  simp only [integralAfter_def, AddSubgroup.mem_comap, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const, AddMonoidHom.compLeft_apply, Function.comp_apply, AddMonoidHom.coe_mulLeft,
    Subring.mem_toAddSubgroup, Subalgebra.mem_toSubring]

variable (R K ι) in
/-- Every integral vector is {lean}`δ`-integral outside {lean}`S`: $`\hat{O}^i \le`
{lean}`integralAfter R K ι δ S`.
-/
theorem piIntegralAdeles_le_integralAfter (δ : R) (S : Set (HeightOneSpectrum R)) :
    piIntegralAdeles R K ι ≤ integralAfter R K ι δ S := fun x hx ↦ by
  refine mem_integralAfter.2 fun i ↦ mul_mem (Subalgebra.algebraMap_mem _ δ) ?_
  exact sIntegralAdeles_mono R K (Set.empty_subset S)
    (by rw [sIntegralAdeles_empty]; exact mem_piIntegralAdeles.1 hx i)

/-- Multiplying a {lean}`δ`-integral vector outside {lean}`S` by a matrix whose entries are integral
outside {lean}`S` preserves {lean}`δ`-integrality outside {lean}`S`. -/
theorem mulVec_mem_integralAfter {m : Type*} [Fintype ι] {δ : R} {S : Set (HeightOneSpectrum R)}
    {M : Matrix m ι (FiniteAdeleRing R K)} (hM : ∀ i j, M i j ∈ sIntegralAdeles R K S)
    {x : ι → FiniteAdeleRing R K} (hx : x ∈ integralAfter R K ι δ S) :
    Matrix.mulVec M x ∈ integralAfter R K m δ S := by
  refine mem_integralAfter.2 fun i ↦ ?_
  rw [← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul]
  exact Matrix.mulVec_apply_mem hM (fun j ↦ by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mem_integralAfter.1 hx j) i

end IsDedekindDomain.FiniteAdeleRing
