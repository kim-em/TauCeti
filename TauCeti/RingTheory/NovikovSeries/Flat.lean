/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import TauCeti.RingTheory.Flat.Pi
public import TauCeti.RingTheory.NovikovSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Novikov series are flat over a coherent ring

Let $`R` be a coherent commutative ring, for instance a noetherian one such as $`\mathbb{Z}` or a
field, and let $`M` be a flat $`R`-module. Then the Novikov series with coefficients in $`M`, for
any additive period homomorphism $`N : H \to \mathbb{R}`, form a flat $`R`-module
({forward}`TauCeti.NovikovSeries.flat`). In particular the Novikov ring $`\Lambda_R` $`=`
{forward_lean (ns := TauCeti)}`NovikovSeries R H N` is flat over $`R`, and so is the Floer Novikov
ring
{name (scope := "TauCeti.Geometry.Symplectic.Floer.NovikovRing")}`TauCeti.Floer.NovikovRing`
of $`R`, $`\omega` and $`c`. So singular homology with coefficients in $`\Lambda_R` is
the extension of scalars of singular homology with coefficients in $`R`,
$`H_n(X; \Lambda_R) \cong \Lambda_R \otimes_R H_n(X; R)`
({name (scope := "TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange")}`TauCeti.singularHomologyTensorIso`):
this is the homology base-change step of the completed PSS comparison
$`HF_i \cong H_{i+n}(X; \Lambda_R) \cong H_{i+n}(X; R) \otimes \Lambda_R` for $`R = \mathbb{Z}`.

Novikov series form a submodule of the product $`H \to M`, and over a coherent ring products of flat
modules are flat ({name}`Module.Flat.pi_of_isCoherentRing`, Chase's theorem), but a submodule of a
flat module need not be flat. The instance assumes only that $`H \to M` is flat. A relation
$`\sum_i f_i x_i = 0` among Novikov series is a relation among their coefficient functions in
$`H \to M`, so by the equational criterion it is trivial there: $`x_i = \sum_j a_{ij} y_j` with
$`\sum_i f_i a_{ij} = 0`, for some functions $`y_j : H \to M`. Replacing each $`y_j` by zero outside
the union of the supports of the $`x_i` keeps these equations, and makes the $`y_j` Novikov series.
So the relation is trivial among Novikov series as well.

Some hypothesis on $`R` is needed here. Over the non-coherent trivial square-zero extension of a
nontrivial ring by a free module of countable rank, the Novikov ring on $`\mathbb{Z}` is not flat
({module -checked}`TauCeti.RingTheory.NovikovSeries.Examples.Flat`), by the argument showing that
a product of copies of that ring is not flat.

## Main results

* {forward}`TauCeti.NovikovSeries.flat`: if the product $`H \to M` is flat, for instance over a
  coherent commutative ring with $`M` flat, then Novikov series with coefficients in $`M` form a
  flat module.

## References

* S. U. Chase, _Direct products of modules_, Trans. Amer. Math. Soc. 97 (1960), Theorem 2.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

noncomputable section

open Set

namespace TauCeti.NovikovSeries

variable {R M H : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddZeroClass H]
  {N : H →+ ℝ}

/-- *Novikov series are flat over a coherent ring.* If the product $`H \to M` is a flat
{lean}`R`-module, then so are the Novikov series with coefficients in {lean}`M`. The hypothesis
holds when {lean}`R` is coherent, in particular noetherian, and {lean}`M` is flat
({name}`Module.Flat.pi_of_isCoherentRing`, Chase's theorem), and when {lean}`H` is finite and
{lean}`M` is flat ({name}`Module.Flat.pi`). -/
instance flat [Module.Flat R (H → M)] : Module.Flat R (NovikovSeries M H N) := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hx ↦ ?_
  -- The coefficient functions satisfy the same relation in the flat product `H → M`.
  have hcoeff : ∑ i, f i • (x i).coeff = 0 := by
    ext h
    simpa [coeff_sum, coeff_smul] using congrArg (fun a ↦ a.coeff h) hx
  obtain ⟨k, a, y, hxy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hcoeff
  -- Cut the witnesses down to the union of the supports, where they are Novikov series.
  let S : Set H := ⋃ i, (x i).support
  have hS {h : H} (hh : h ∉ S) (i : Fin l) : (x i).coeff h = 0 :=
    not_ne_iff.1 fun hi ↦ hh (mem_iUnion.2 ⟨i, mem_support.2 hi⟩)
  let y' (j : Fin k) : NovikovSeries M H N :=
    ⟨S.indicator (y j), fun C ↦ (finite_iUnion fun i ↦ (x i).finite_lt C).subset fun h hh ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_of_indicator_ne_zero hh.1)
      exact mem_iUnion.2 ⟨i, mem_support.1 hi, hh.2⟩⟩
  refine ⟨k, a, y', fun i ↦ ?_, ha⟩
  ext h
  by_cases hh : h ∈ S
  · simpa [coeff_sum, coeff_smul, y', indicator_of_mem hh] using congrFun (hxy i) h
  · simp [coeff_sum, coeff_smul, y', indicator_of_notMem hh, hS hh i]

end TauCeti.NovikovSeries
