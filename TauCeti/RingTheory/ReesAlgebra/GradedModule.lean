/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely generated graded modules over the Rees algebra

Let $`I` be an ideal of a commutative ring $`R` and $`R[It] = \bigoplus_n I^n t^n` its Rees algebra,
graded by {name}`reesAlgebra.grade` of $`I`. The Rees algebra is generated in degree one in the
strong sense that $`I^{n+1} t^{n+1} = (I t) \cdot (I^n t^n)` (the case $`m = 1` of
{name}`reesAlgebra.grade_mul_grade`). Consequently, by the general
{name}`TauCeti.GradedModule.exists_forall_ge_piece_add_one_eq_smul`, a finitely generated graded
$`R[It]`-module $`M = \bigoplus_k M_k` is eventually generated in degree one: there is $`d` such
that $`M_{k+1} = (I t) \cdot M_k` for every $`k \ge d`
({forward}`reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul`). Every element of
$`M_{k+1}` is then a sum of products $`(a t) \cdot x` with $`a \in I` and $`x \in M_k`.

For a graded submodule of $`M[t]` coming from a filtration of a fixed module $`M`, this is the
Rees-algebra criterion for stable filtrations, Mathlib's
{name (scope := "Mathlib.RingTheory.Filtration")}`Ideal.Filtration.submodule_fg_iff_stable`. Here
the graded pieces are arbitrary modules, not submodules of a fixed one. Cohomology modules
$`H^p(Y, I^k\mathcal{G})` are of this kind: the maps between them induced by the inclusions
$`I^{k+1}\mathcal{G} \subseteq I^k\mathcal{G}` need not be injective. Their direct sum is a finitely
generated module over the Rees algebra when $`Y` is proper over a noetherian ring (EGA III, 3.3.2).
The eventual generation in degree one is what makes the transitions of the tower
$`k \mapsto H^p(Y, I^k\mathcal{G})` land in $`I` times their targets, the hypothesis of
{name (scope := "TauCeti.Algebra.Category.ModuleCat.Tower.ProZero")}`TauCeti.ModuleTower.isProZero_of_range_transition_le_smul_top`.

## Main results

* {forward}`reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul`: a finitely generated
  graded module over the Rees algebra satisfies $`M_{k+1} = (I t) \cdot M_k` for all large $`k`.

## References

* A. Grothendieck, _Éléments de géométrie algébrique III_, Publ. Math. IHÉS 11 (1961),
  Ch. 0, (13.7.4) and Ch. III, (3.3.1).
* The Stacks Project, Lemma 10.51.2 (Artin–Rees),
  [Tag 00IN](https://stacks.math.columbia.edu/tag/00IN), whose proof treats the filtration case.
-/

public section

open Polynomial DirectSum

namespace reesAlgebra

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommMonoid M] [Module R M]
  [Module (reesAlgebra I) M] [IsScalarTower R (reesAlgebra I) M] (ℳ : ℕ → Submodule R M)
  [SetLike.GradedSMul (grade I) ℳ]

/-- *Eventual generation in degree one.* Let {lean}`ℳ` be a grading of a finitely generated module
{lean}`M` over the Rees algebra $`R[It]` by {lean}`R`-submodules, so that a scalar of degree $`i`
sends $`\mathcal{M} j` into $`\mathcal{M} (i + j)` ({lean}`SetLike.GradedSMul (grade I) ℳ`). Then
there is $`d` such that $`\mathcal{M} (k + 1) = (I t) \cdot \mathcal{M} k` for all $`k \ge d`. This
is the case of the Rees algebra of
{name}`TauCeti.GradedModule.exists_forall_ge_piece_add_one_eq_smul`. -/
theorem exists_forall_ge_piece_add_one_eq_grade_one_smul [Decomposition ℳ]
    [Module.Finite (reesAlgebra I) M] :
    ∃ d, ∀ k ≥ d, ℳ (k + 1) = grade I 1 • ℳ k :=
  TauCeti.GradedModule.exists_forall_ge_piece_add_one_eq_smul (grade I) ℳ fun n ↦ by
    rw [grade_mul_grade, add_comm]

end reesAlgebra
