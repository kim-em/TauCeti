/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basis.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.Sl2.WeightString
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre system carried by a Lie algebra basis

A {name}`LieAlgebra.Basis` carries four of the six families of Serre relations as fields: the $`h_i`
commute, $`[e_i, f_i] = h_i`, $`[e_i, f_j] = 0` for $`i \ne j`, and the two eigenvector equations
for $`ad h_i`. This file proves the remaining two, the higher relations

```
(ad eᵢ) ^ (1 - Aⱼᵢ) eⱼ = 0    and    (ad fᵢ) ^ (1 - Aⱼᵢ) fⱼ = 0,
```

so that the generators of a basis form a {name}`TauCeti.IsSerreSystem` and the Lie algebra is a
quotient of the Serre algebra of the transposed matrix of the basis.

The coefficient ring is a characteristic-zero integral domain, and the Lie algebra is torsion-free
and Noetherian as a module over it, which is what makes the $`sl_2`-strings finite. In particular no
Killing form, splitting Cartan subalgebra or triangularizability is assumed, and the argument never
mentions a root system.

The proof is $`sl_2` theory rather than root strings. For $`i \ne j` the vector $`e_j` is primitive
for the triple $`(-h_i, f_i, e_i)` obtained from {name}`LieAlgebra.Basis.sl2` by exchanging the
raising and lowering generators, because $`[f_i, e_j] = 0`, and its eigenvalue for $`-h_i` is
$`-A_{ji}`. A primitive vector in a Noetherian module has a natural number as eigenvalue, so
$`-A_{ji}` is one, and one further step along its string is zero. The $`f` family follows by
applying the result for $`e` to the symmetric basis, which exchanges $`e` and $`f` and negates $`h`.

Reading $`-A_{ji}` off
{name (scope := "Mathlib.Algebra.Lie.Sl2")}`LieAlgebra.IsSl2Triple.HasPrimitiveVectorWith.exists_nat`
rather than assuming it is why no sign condition on the off-diagonal entries of
{name}`LieAlgebra.Basis.A` is needed: that $`-A_{ji}` is a nonnegative integer is a consequence of
the relations.

## Main results

* {forward}`TauCeti.ad_pow_lie_lieBasis_e_e` and {forward}`TauCeti.ad_pow_lie_lieBasis_f_f`: the two
  higher Serre relations for the generators of a Lie algebra basis.
* {forward}`TauCeti.isSerreSystem_lieBasis`: those generators form a Serre system for the transposed
  matrix of the basis.
* {forward}`TauCeti.serreLift_lieBasis_surjective`: the homomorphism induced by those generators is
  surjective.

## References

* {cite "serre1965"}[J.P. Serre, _Complex Semisimple Lie Algebras_], chapter VI
* {cite "humphreys1972"}[J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_],
  §18.1

## Applications

{name (scope := "Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis")}`RootPairing.GeckConstruction.basis`
produces a {name}`LieAlgebra.Basis` for the explicit matrix Lie algebra of a root system over any
field of characteristic zero, whereas that algebra is known to have a nondegenerate Killing form
only over an algebraically closed one. So a form of these relations that does not assume
{name (scope := "Mathlib.Algebra.Lie.Killing")}`LieAlgebra.IsKilling` is what a pinned construction
over $`\mathbb{Q}` can use, and
{module -checked}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SerrePresentation` is
the consumer. {module -checked}`TauCeti.Algebra.Lie.Presentation.Serre.Killing` keeps the
root-string form of the same relations, which applies to a split semisimple Lie algebra presented by
a base rather than by a basis.
-/

public section

namespace TauCeti

open LieAlgebra LieModule
open scoped Matrix

variable {ι K L : Type*} [Finite ι] [CommRing K] [IsDomain K] [CharZero K] [LieRing L]
  [LieAlgebra K L] [Module.IsTorsionFree K L] [IsNoetherian K L]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

/-! ## The higher Serre relations -/

/-- *The higher Serre relation on the raising generators of a Lie algebra basis.* -/
theorem ad_pow_lie_lieBasis_e_e (i j : ι) :
    ((ad K L (b.e i)) ^ (-b.Aᵀ i j).toNat) ⁅b.e i, b.e j⁆ = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [Matrix.transpose_apply]
    exact ad_pow_lie_eq_zero_of_isSl2Triple_of_lie_h_eq_smul_of_lie_f_eq_zero (b.sl2 i)
      (by rw [b.lie_h_e j i, Int.cast_smul_eq_zsmul])
      (by rw [← lie_skew, b.lie_e_f_ne j i hij.symm, neg_zero])

/-- *The higher Serre relation on the lowering generators of a Lie algebra basis.* -/
theorem ad_pow_lie_lieBasis_f_f (i j : ι) :
    ((ad K L (b.f i)) ^ (-b.Aᵀ i j).toNat) ⁅b.f i, b.f j⁆ = 0 := by
  simpa using ad_pow_lie_lieBasis_e_e b.symm i j

/-! ## The Serre system and the presentation -/

/-- *The generators of a Lie algebra basis form a Serre system.* The relevant Cartan matrix is the
transpose of {name}`LieAlgebra.Basis.A`, because {name}`TauCeti.IsSerreSystem` follows Serre's
convention $`[H_i, E_j] = CM_{ij} E_j` while {name}`LieAlgebra.Basis.lie_h_e` reads
$`[h_j, e_i] = A_{ij} e_i`. -/
theorem isSerreSystem_lieBasis : IsSerreSystem K b.Aᵀ b.h b.e b.f where
  lie_H_H := b.lie_h_h
  lie_E_F_self i := (b.sl2 i).lie_e_f
  lie_E_F_of_ne _ _ hij := b.lie_e_f_ne _ _ hij
  lie_H_E i j := by rw [Matrix.transpose_apply]; exact b.lie_h_e j i
  lie_H_F i j := by rw [Matrix.transpose_apply, ← neg_smul]; exact b.lie_h_f j i
  ad_pow_lie_E_E := ad_pow_lie_lieBasis_e_e b
  ad_pow_lie_F_F := ad_pow_lie_lieBasis_f_f b

open scoped Classical in
/-- *The homomorphism induced by the generators of a Lie algebra basis is surjective.* -/
theorem serreLift_lieBasis_surjective :
    Function.Surjective (serreLift (isSerreSystem_lieBasis b)) :=
  serreLift_surjective _ b.span_ef

end TauCeti
