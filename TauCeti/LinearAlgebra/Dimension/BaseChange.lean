/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.Basis.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# The dimension of a base change

A module specified as a base change of a finite module is finite. If the module being extended is
free and the target semiring is nontrivial, then the two modules have the same natural-number rank
({name}`Module.finrank`), including when their rank is infinite and
{name (full := Module.finrank)}`finrank` is zero. Both statements are about Mathlib's
{name}`IsBaseChange` predicate rather than about the concrete tensor product $`S \otimes_{R} M`, so
they apply to a model of the base change that is not literally a tensor product — the situation the
{name}`IsBaseChange` interface exists to serve.

Mathlib proves the corresponding facts for the concrete tensor product
({name}`Module.finrank_baseChange` and the {name}`Module.Finite` instance on $`S \otimes_{R} M`);
transporting them along the $`S`-linear equivalence {name}`IsBaseChange.equiv` from
$`S \otimes_{R} M` to $`N` is all that is needed.

We also record {forward}`Submodule.finrank_span_image_comp`: extending scalars of a subspace of
$`\iota \to K` entrywise along any ring homomorphism $`\varphi` from $`K` to $`L` into an integral
domain preserves {name (full := Module.finrank)}`finrank`.
-/

public section

namespace IsBaseChange

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
variable [IsScalarTower R S N] {f : M →ₗ[R] N}

/-- A base change of a finite module is a finite module. -/
theorem finite (hf : IsBaseChange S f) [Module.Finite R M] : Module.Finite S N :=
  Module.Finite.equiv hf.equiv

/-- A base change of a free module to a nontrivial semiring preserves {name}`Module.finrank`. No
finite-generation assumption is needed. -/
theorem finrank_eq_of_free (hf : IsBaseChange S f) [Nontrivial S] [Module.Free R M] :
    Module.finrank S N = Module.finrank R M := by
  -- Nontrivial commutative semirings satisfy the strong rank condition
  -- (`CommSemiring.strongRankCondition_of_nontrivial`), and `R` is nontrivial because `S` is.
  have := (algebraMap R S).domain_nontrivial
  rw [← hf.equiv.finrank_eq, Module.finrank_baseChange]

end IsBaseChange

namespace Submodule

/-- Extending scalars of a subspace {lean}`W` of $`\iota \to K` entrywise along a ring homomorphism
{lean}`φ : K →+* L` into an integral domain {lean}`L` preserves its rank. -/
theorem finrank_span_image_comp {K L ι : Type*} [Field K] [CommRing L] [IsDomain L] [Finite ι]
    (W : Submodule K (ι → K)) (φ : K →+* L) :
    Module.finrank L (span L ((fun v : ι → K ↦ φ ∘ v) '' (W : Set (ι → K)))) =
      Module.finrank K W := by
  cases nonempty_fintype ι
  let _ : Algebra K L := φ.toAlgebra
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2 φ.injective
  let b := Module.finBasis K W
  have hli : LinearIndependent L (fun j ↦ Pi.algebraMap ι K L (b j : ι → K)) :=
    linearIndependent_algebraMap_comp_iff.2 b.linearIndependent_coe_basis
  have himg : (fun v : ι → K ↦ φ ∘ v) '' (W : Set (ι → K)) =
      (Pi.algebraMap ι K L) '' (W : Set (ι → K)) := by
    ext; simp [Pi.algebraMap, Function.comp_def, RingHom.algebraMap_toAlgebra]
  rw [himg, b.span_image (Pi.algebraMap ι K L), finrank_span_eq_card hli, Fintype.card_fin]

end Submodule
