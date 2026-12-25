/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Cosets
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a constant diagonal double coset

A constant tuple $`a = (c, \ldots, c)` has {forward_lean (ns := HeckeRing.GLn)}`natDiagGL n a` a
scalar matrix, which is central in $`\operatorname{GL}_n(\mathbb{Q})` and so normalizes
$`\operatorname{SL}_n(\mathbb{Z})`; the double coset $`T(c, \ldots, c)` is therefore a single coset
and $`\deg T(c, \ldots, c) = 1`, at every rank.

The rank-two computation
$`\deg T(a_0, a_1) = [\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(a_1 / a_0)]`, which is not
rank-general, is in {module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.DiagonalCosetDegree`.

## Main results

* {forward (full := HeckeRing.GLn.degree_diagCoset_const)}`degree_diagCoset_const`:
  $`\deg T(c, \ldots, c) = 1`, at every rank and for every $`c : \mathbb{N}` — unconditionally,
  since a non-positive entry sends {forward_lean (ns := HeckeRing.GLn)}`natDiagGL` to its junk value
  $`1`, whose double coset is the identity.

Ported from the AINTLIB LeanModularForms project
([its file LeanModularForms/HeckeRIngs/GLn/Degree.lean](https://github.com/CBirkbeck/AINTLIB),
Chris Birkbeck), keeping only the rank-general constant case; the rank-two
computation is split into {module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.DiagonalCosetDegree`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Proposition 3.14.
-/

public section

open HeckeRing Matrix.SpecialLinearGroup Matrix
open scoped Pointwise MatrixGroups

namespace HeckeRing.GLn

variable (n : ℕ)

/-- *The constant degree*: a constant diagonal matrix is scalar, hence central, so its
double coset is a single coset and $`\deg T(c, \ldots, c) = 1`.

The statement is unconditional in {lean}`c`: for $`c = 0` the value comes from {name}`natDiagGL`'s
junk branch, which is $`1`, whose double coset is the identity — not from centrality. -/
@[simp]
theorem degree_diagCoset_const (c : ℕ) : (diagCoset (fun _ : Fin n ↦ c)).degree = 1 := by
  rw [diagCoset_def, HeckeCoset.degree_mk]
  have hnorm := natDiagGL_const_mem_normalizer n c (SLnZ n)
  rw [Subgroup.conjAct_pointwise_smul_eq_self hnorm, Subgroup.relIndex_self]

end HeckeRing.GLn
