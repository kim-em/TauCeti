/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace
public import TauCeti.Topology.Category.TopPair.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The cofiber sequence of a based pair

Let $`X` be a based space and $`A` a subset of $`X` containing its basepoint. This file supplies the
two based maps of the cofiber sequence $`A \to X \to X/A`:

* the subspace $`A`, based at the basepoint of $`X`
  ({forward}`TauCeti.BasedTopologicalSpace.ofSubset`), with its inclusion into $`X`
  ({forward}`TauCeti.BasedTopologicalSpace.ofSubsetι`);
* the pointed quotient $`X/A` ({forward}`TauCeti.BasedTopologicalSpace.pairQuotient`), the quotient
  {name}`TopPair.ordinaryPairQuotient` of the pair $`(X, A)` based at the collapsed point, with the
  collapse map $`X \to X/A` ({forward}`TauCeti.BasedTopologicalSpace.pairQuotientπ`).

The composite $`A \to X \to X/A` is the basepoint-constant map
({forward}`TauCeti.BasedTopologicalSpace.ofSubsetι_comp_pairQuotientπ`). Reduced cohomology theories
are required to carry this sequence to an exact sequence when $`(X, A)` is a CW pair.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Chapter 0 (quotient spaces)
  and Section 4.E, p. 448 (the exactness axiom of reduced cohomology theories).
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.BasedTopologicalSpace

variable (X : BasedTopologicalSpace.{u}) {A : Set X.carrier}

/-- A subspace {lean}`A` of a based space {lean}`X` containing its basepoint, based at that point.
-/
@[expose, implicit_reducible]
def ofSubset (A : Set X.carrier) (hA : X.basepoint ∈ A) : BasedTopologicalSpace.{u} where
  carrier := A
  basepoint := ⟨X.basepoint, hA⟩

@[simp]
lemma ofSubset_basepoint (hA : X.basepoint ∈ A) :
    (ofSubset X A hA).basepoint = ⟨X.basepoint, hA⟩ :=
  (rfl)

/-- The inclusion $`A \longrightarrow X` of a subspace containing the basepoint, a based map. -/
def ofSubsetι (hA : X.basepoint ∈ A) : ofSubset X A hA ⟶ X :=
  ⟨⟨Subtype.val, continuous_subtypeVal⟩, rfl⟩

@[simp]
lemma ofSubsetι_apply (hA : X.basepoint ∈ A) (a : A) :
    DFunLike.coe (F := Hom (ofSubset X A hA) X) (ofSubsetι X hA) a = a :=
  (rfl)

/-- The *pointed quotient* $`X/A` of a based space by a subset, based at the collapsed point.
For {lean}`A` empty it is {lean}`X` with a disjoint basepoint added. -/
@[expose, implicit_reducible]
def pairQuotient (A : Set X.carrier) : BasedTopologicalSpace.{u} where
  carrier := (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotient
  basepoint := (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientBasepoint

@[simp]
lemma pairQuotient_basepoint :
    (pairQuotient X A).basepoint =
      (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientBasepoint :=
  (rfl)

/-- The collapse map $`X \longrightarrow X/A`, a based map when {lean}`A` contains the basepoint. -/
def pairQuotientπ (hA : X.basepoint ∈ A) : X ⟶ pairQuotient X A :=
  ⟨(TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ.hom,
    (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ_map ⟨_, hA⟩⟩

@[simp]
lemma pairQuotientπ_apply (hA : X.basepoint ∈ A) (x : X.carrier) :
    DFunLike.coe (F := Hom X (pairQuotient X A)) (pairQuotientπ X hA) x =
      (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x :=
  (rfl)

/-- The composite $`A \longrightarrow X \longrightarrow X/A` of the cofiber sequence is the
basepoint-constant map. -/
@[reassoc]
lemma ofSubsetι_comp_pairQuotientπ (hA : X.basepoint ∈ A) :
    ofSubsetι X hA ≫ pairQuotientπ X hA =
      ⟨ContinuousMap.const _ (pairQuotient X A).basepoint, rfl⟩ :=
  Hom.ext <| ContinuousMap.ext fun a ↦ by
    rw [comp_eq_hom_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    exact (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ_map a

end TauCeti.BasedTopologicalSpace
