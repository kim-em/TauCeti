/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Level.Basis
public import TauCeti.RingTheory.LaurentSeries.NewtonPuiseux
import scripts.DocRoles

set_option doc.verso true

/-!
# The Puiseux field is an algebraic closure of the Laurent-series field

Let $`K` be an algebraically closed field of characteristic zero. This file proves that the Puiseux
field $`\operatorname{puiseuxField}(K)` is algebraically closed, and hence, being algebraic over
$`K(\!(X)\!)`, an algebraic closure of $`K(\!(X)\!)`.

A polynomial $`P` over the Puiseux field has its finitely many coefficients in a single ramified
level $`n`, so it is the image of a polynomial $`Q` over $`K(\!(u)\!)` under the level-$`n`
embedding $`u \mapsto t^{1 / n}`. The Newton–Puiseux theorem over $`K(\!(u)\!)` gives a root of $`Q`
after a further ramification $`u \mapsto u^m`, and the level-$`n \cdot m` embedding carries it to a
root of $`P`. In particular every root found this way lies in one ramified level.

Explicit roots of binomial equations over the Puiseux field are computed in
{module -checked}`TauCeti.RingTheory.LaurentSeries.Puiseux.Binomial`.

## Main results

* {forward}`TauCeti.puiseuxField.exists_isRoot_levelEmbedding`: a nonconstant polynomial over the
  Puiseux field has a root lying in a single ramified level.
* {forward}`TauCeti.puiseuxField.instIsAlgClosed`: the Puiseux field is algebraically closed.
* {forward}`TauCeti.puiseuxField.instIsAlgClosure`: the Puiseux field is an algebraic closure of
  $`K(\!(X)\!)`.

## References

* H. Mannaa and T. Coquand, _Dynamic Newton–Puiseux Theorem_, arXiv:1304.6770, §1.
-/

public section

open Polynomial hiding expand
open scoped LaurentSeries

namespace TauCeti.puiseuxField

open _root_.LaurentSeries

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- *Newton–Puiseux theorem.* Over an algebraically closed field {lean}`K` of characteristic zero,
every nonconstant polynomial over the Puiseux field has a root lying in a single ramified level. -/
theorem exists_isRoot_levelEmbedding {P : (puiseuxField K)[X]} (hP : P.degree ≠ 0) :
    ∃ (n : ℕ+) (y : K⸨X⸩), P.IsRoot (levelEmbedding K n y) := by
  obtain ⟨n, Q, rfl⟩ := exists_map_levelEmbedding_eq P
  rw [degree_map] at hP
  obtain ⟨m, y, hy⟩ := exists_isRoot_map_levelEmbedding n hP
  exact ⟨n * m, y, hy⟩

/-- Over an algebraically closed field {lean}`K` of characteristic zero, the Puiseux field is
algebraically closed. -/
instance instIsAlgClosed : IsAlgClosed (puiseuxField K) :=
  IsAlgClosed.of_exists_root _ fun _ _ hirr ↦
    let ⟨_, _, hy⟩ := exists_isRoot_levelEmbedding (degree_pos_of_irreducible hirr).ne'
    ⟨_, hy⟩

/-- Over an algebraically closed field {lean}`K` of characteristic zero, the Puiseux field is an
algebraic closure of the Laurent-series field {lean}`K⸨X⸩`. -/
instance instIsAlgClosure : IsAlgClosure K⸨X⸩ (puiseuxField K) :=
  ⟨inferInstance, isAlgebraic_laurentSeries K⟩

end AlgClosed

end TauCeti.puiseuxField
