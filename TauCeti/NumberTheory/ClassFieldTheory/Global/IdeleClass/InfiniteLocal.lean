/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import scripts.DocRoles

set_option doc.verso true

/-!
# Archimedean components of the absolute global Artin map

Let $`K` be a number field and let $`F` be a completion at an infinite place. An embedding of
algebraic closures over $`K` gives the homomorphism {name}`Field.absoluteGaloisGroup.mapOfAlgebra`
applied to $`K` and $`F`. The absolute global Artin symbol of a class supported at this place is the
image in $`G_K^{ab}` of any representative of its archimedean Artin symbol
({forward (full := TauCeti.ClassFieldTheory.absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt)}`absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt`).

The general criterion
{name (full := TauCeti.ClassFieldTheory.absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict)}`absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict`
reduces this identity to its restrictions to finite abelian extensions, where it follows from
{name (full := TauCeti.ClassFieldTheory.globalArtinMap_infiniteLocal)}`globalArtinMap_infiniteLocal`.
The finite-place comparison is in
{module -checked}`TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal`.

## References

* J. S. Milne, _Class Field Theory_, Chapter V, Proposition 5.2 and Theorem 5.3.
-/

public noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- On an idele concentrated at an infinite place the absolute global Artin symbol is
represented by the image of any representative of the archimedean local symbol. -/
theorem absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt
    (w : InfinitePlace K)
    [Algebra (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    (x : w.Completionˣ) {σ : Field.absoluteGaloisGroup w.Completion}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization w.Completion) = infiniteArtinAt w x) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w x) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K w.Completion σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  apply absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict
  intro L _ _ _ _
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul,
    infiniteLocalArtinAt_apply, hσ]

end TauCeti.ClassFieldTheory
