/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.Geometry.Manifold.Morse.CWModel.Lacunary
import scripts.DocRoles

set_option doc.verso true

/-!
# The lacunary principle for the integral cohomology of a Morse function

Let $`f` be a Morse function on a compact boundaryless manifold $`M` such that no two critical
points of $`f` have indices differing by one, for instance one all of whose indices are even. By the
lacunary principle the integral homology $`H_n(M; \mathbb{Z})` is the free abelian group
$`\mathbb{Z}^{C_n}` on the set $`C_n` of critical points of index $`n`
({name}`TauCeti.IsMorse.nonempty_singularHomology_int_linearEquiv_finsupp_of_forall_ne_add_one`).
This file deduces the cohomology of $`M` with coefficients in any abelian group $`A`.

Since the integral homology is free, hence projective, in every degree, the $`\operatorname{Ext}^1`
terms of the universal coefficient sequence vanish and the Kronecker map identifies
$`H^n(M; \mathbb{Z}, A)` with $`\operatorname{Hom}(H_n(M; \mathbb{Z}), A)`
({name}`TopCat.singularKroneckerLinearEquivOfProjectiveHomology`). A homomorphism out of the free
abelian group on $`C_n` is a function on $`C_n` ({name}`Finsupp.llift`), so

$`H^n(M; A) \simeq A^{C_n}`

({forward}`TauCeti.IsMorse.nonempty_singularCohomology_int_linearEquiv_pi_of_forall_ne_add_one`).
Hence:

* $`H^n(M; A)` is free when $`A` is, and finitely generated when $`A` is
  ({forward}`TauCeti.IsMorse.free_singularCohomology_int_of_forall_ne_add_one`,
  {forward}`TauCeti.IsMorse.finite_singularCohomology_int_of_forall_ne_add_one`);
* the rank of $`H^n(M; \mathbb{Z})` is the number of critical points of index $`n`
  ({forward}`TauCeti.IsMorse.finrank_singularCohomology_int_eq_ncard_of_forall_ne_add_one`);
* if all indices are even, $`H^n(M; A)` vanishes in odd degrees
  ({forward}`TauCeti.IsMorse.isZero_singularCohomology_int_of_odd`).

The integral coefficients are the integers lifted to the universe of $`M`, as for the singular
homology of a space in an arbitrary universe.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5 (the CW model).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.1, Theorem 3.2
  (the universal coefficient theorem).
-/

public section

open AlgebraicTopology CategoryTheory Limits Module Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}

/-- Under the lacunary hypothesis the integral homology is projective in every degree, being free on
the critical points. -/
private theorem IsMorse.projective_singularHomology_int_of_forall_ne_add_one (hf : IsMorse I f)
    (hind : ∀ x ∈ criticalPoints I f, ∀ y ∈ criticalPoints I f,
      manifoldMorseIndex I f x ≠ manifoldMorseIndex I f y + 1) (n : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
  have := hf.free_singularHomology_int_of_forall_ne_add_one hind n
  inferInstance

/-- *Cohomology is a product over the critical points.* If no two critical points of a Morse
function {lean}`f` on a compact boundaryless manifold have indices differing by one, then the
cohomology $`H^n(M; A)` with coefficients in an abelian group {lean}`A` is the group $`A^{C_n}` of
functions on the set $`C_n` of critical points of index {lean}`n`. -/
theorem IsMorse.nonempty_singularCohomology_int_linearEquiv_pi_of_forall_ne_add_one
    (hf : IsMorse I f)
    (hind : ∀ x ∈ criticalPoints I f, ∀ y ∈ criticalPoints I f,
      manifoldMorseIndex I f x ≠ manifoldMorseIndex I f y + 1)
    (A : Type u) [AddCommGroup A] (n : ℕ) :
    Nonempty ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ A) n ≃ₗ[ℤ]
      (↥{x ∈ criticalPoints I f | manifoldMorseIndex I f x = n} → A)) := by
  have := hf.projective_singularHomology_int_of_forall_ne_add_one hind
  obtain ⟨e⟩ := hf.nonempty_singularHomology_int_linearEquiv_finsupp_of_forall_ne_add_one hind n
  exact ⟨(TopCat.of M).singularKroneckerLinearEquivOfProjectiveHomology _ (ModuleCat.of ℤ A) n ≪≫ₗ
    e.arrowCongr (LinearEquiv.refl ℤ A) ≪≫ₗ (Finsupp.llift A ℤ ℤ _).symm⟩

/-- *Cohomology is free.* If no two critical points of a Morse function on a compact boundaryless
manifold have indices differing by one, then the cohomology $`H^n(M; A)` is a free abelian group in
every degree when {lean}`A` is free; in particular the integral cohomology is free. -/
theorem IsMorse.free_singularCohomology_int_of_forall_ne_add_one (hf : IsMorse I f)
    (hind : ∀ x ∈ criticalPoints I f, ∀ y ∈ criticalPoints I f,
      manifoldMorseIndex I f x ≠ manifoldMorseIndex I f y + 1)
    (A : Type u) [AddCommGroup A] [Module.Free ℤ A] (n : ℕ) :
    Module.Free ℤ ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ A) n) :=
  have := hf.free_singularHomology_int_of_forall_ne_add_one hind n
  have := hf.finite_singularHomology_int_of_forall_ne_add_one hind n
  TopCat.free_singularCohomology_of_projective_homology_lt _ _ n
    fun j _ ↦ hf.projective_singularHomology_int_of_forall_ne_add_one hind j

/-- *Cohomology is finitely generated.* If no two critical points of a Morse function on a compact
boundaryless manifold have indices differing by one, then the cohomology $`H^n(M; A)` is a finitely
generated abelian group in every degree when {lean}`A` is finitely generated. -/
theorem IsMorse.finite_singularCohomology_int_of_forall_ne_add_one (hf : IsMorse I f)
    (hind : ∀ x ∈ criticalPoints I f, ∀ y ∈ criticalPoints I f,
      manifoldMorseIndex I f x ≠ manifoldMorseIndex I f y + 1)
    (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] (n : ℕ) :
    Module.Finite ℤ ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ A) n) :=
  have := hf.projective_singularHomology_int_of_forall_ne_add_one hind n
  have := hf.finite_singularHomology_int_of_forall_ne_add_one hind n
  TopCat.finite_singularCohomology_of_projective_homology_lt _ _ n
    fun j _ ↦ hf.projective_singularHomology_int_of_forall_ne_add_one hind j

/-- *The rank of integral cohomology counts critical points.* If no two critical points of a Morse
function {lean}`f` on a compact boundaryless manifold have indices differing by one, then the rank
of $`H^n(M; \mathbb{Z})` is the number of critical points of index {lean}`n`. -/
theorem IsMorse.finrank_singularCohomology_int_eq_ncard_of_forall_ne_add_one (hf : IsMorse I f)
    (hind : ∀ x ∈ criticalPoints I f, ∀ y ∈ criticalPoints I f,
      manifoldMorseIndex I f x ≠ manifoldMorseIndex I f y + 1) (n : ℕ) :
    finrank ℤ ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) n) =
      {x ∈ criticalPoints I f | manifoldMorseIndex I f x = n}.ncard := by
  have := hf.projective_singularHomology_int_of_forall_ne_add_one hind
  have := hf.free_singularHomology_int_of_forall_ne_add_one hind n
  have := hf.finite_singularHomology_int_of_forall_ne_add_one hind n
  refine ((TopCat.of M).singularKroneckerLinearEquivOfProjectiveHomology _ _ n).finrank_eq.trans ?_
  rw [Module.finrank_linearMap, finrank_ulift, finrank_self, mul_one,
    hf.finrank_singularHomology_int_eq_ncard_of_forall_ne_add_one hind]

/-- *Odd cohomology vanishes for a Morse function with only even indices.* On a compact
boundaryless manifold carrying a Morse function all of whose critical points have even index, the
cohomology $`H^n(M; A)` vanishes in odd degrees {lean}`n`, for every abelian group {lean}`A`. -/
theorem IsMorse.isZero_singularCohomology_int_of_odd (hf : IsMorse I f)
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x))
    (A : Type u) [AddCommGroup A] {n : ℕ} (hn : Odd n) :
    IsZero ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ A) n) :=
  TopCat.isZero_singularCohomology_of_projective_homology_lt _ _
    (fun j _ ↦ hf.projective_singularHomology_int_of_forall_ne_add_one
      (forall_manifoldMorseIndex_ne_add_one_of_even heven) j)
    (hf.isZero_singularHomology_of_odd heven _ hn)

end TauCeti
