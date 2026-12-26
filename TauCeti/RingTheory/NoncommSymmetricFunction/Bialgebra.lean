/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.Algebra.Bialgebra.NatAntidiagonal
public import TauCeti.RingTheory.NoncommSymmetricFunction.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import TauCeti.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The bialgebra of noncommutative symmetric functions

The comultiplication $`\Delta(H_n) = \sum_{i + j = n} H_i \otimes H_j` and the counit
$`\varepsilon(H_n) = 0` for $`n \ge 1` make the semiring $`\operatorname{NSym}` of noncommutative
symmetric functions a cocommutative bialgebra. On the basis $`H_{\alpha}`, the coproduct is the
ordered product of the coproducts of the parts, and the counit is $`1` on the empty composition and
$`0` otherwise.

## Main definitions

* {forward}`TauCeti.NoncommSymmetricFunction.instBialgebra`: the bialgebra structure on
  $`\operatorname{NSym}`.

## Main results

* {forward}`TauCeti.NoncommSymmetricFunction.comul_hsymm`:
  $`\Delta(H_n) = \sum_{i + j = n} H_i \otimes H_j`.
* {forward}`TauCeti.NoncommSymmetricFunction.counit_hsymm`: $`\varepsilon(H_n)` is $`1` for $`n = 0`
  and $`0` otherwise.
* {forward}`TauCeti.NoncommSymmetricFunction.comul_hsymmComposition`: $`\Delta(H_{\alpha})` is the
  ordered product of the $`\Delta(H_{a_k})`.
* {forward}`TauCeti.NoncommSymmetricFunction.comul_prod_ofFn_hsymm`: for an exponent vector $`a`,
  $`\Delta\left(\prod_i H_{a_i}\right) = \sum_{b + c = a} \prod_i H_{b_i} \otimes \prod_i H_{c_i}`,
  with ordered products.
* {forward}`TauCeti.NoncommSymmetricFunction.counit_hsymmComposition`: $`\varepsilon(H_{\alpha})` is
  $`1` for $`\alpha` a composition of $`0` and $`0` otherwise.
* {forward}`TauCeti.NoncommSymmetricFunction.instIsCocomm`: the comultiplication is cocommutative.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  _Noncommutative symmetric functions_, Adv. Math. 112 (1995), 218–348.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, arXiv:1409.8356, §5.4.
* The bialgebra instance is built with {name}`Bialgebra.ofAlgHom` from maps given by the universal
  property, and its cocommutativity is checked on generators, following
  {name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra")}`TauCeti.SymmetricFunction.instBialgebra`
  and
  {name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra")}`TauCeti.SymmetricFunction.instIsCocomm`
  and Mathlib's
  {name (scope := "Mathlib.RingTheory.Bialgebra.SymmetricAlgebra")}`SymmetricAlgebra.instBialgebra`
  and
  {name (scope := "Mathlib.RingTheory.Bialgebra.SymmetricAlgebra")}`SymmetricAlgebra.instIsCocomm`.
-/

public section

open Finset Finsupp TensorProduct

namespace TauCeti

namespace NoncommSymmetricFunction

variable (R : Type*) [CommSemiring R]

/- The comultiplication is the algebra homomorphism prescribed on the generators by
`H_(r + 1) ↦ ∑_{i + j = r + 1} H_i ⊗ H_j`, and the counit is the one killing every generator. The
two are written out in the statements below, rather than named by private definitions, because the
bialgebra instance must not refer to private declarations. -/

private theorem lift_comul_hsymm (n : ℕ) :
    (lift fun r => ∑ p ∈ antidiagonal (r + 1), hsymm R p.1 ⊗ₜ[R] hsymm R p.2) (hsymm R n) =
      ∑ p ∈ antidiagonal n, hsymm R p.1 ⊗ₜ[R] hsymm R p.2 :=
  lift_hsymm (fun n => ∑ p ∈ antidiagonal n, hsymm R p.1 ⊗ₜ[R] hsymm R p.2)
    (by simp [Algebra.TensorProduct.one_def]) n

private theorem lift_counit_hsymm (n : ℕ) :
    (lift fun _ => (0 : R)) (hsymm R n) = if n = 0 then 1 else 0 :=
  lift_hsymm (fun n => if n = 0 then (1 : R) else 0) (by simp) n

/-- *The bialgebra of noncommutative symmetric functions*: the comultiplication sends $`H_n` to
$`\sum_{i + j = n} H_i \otimes H_j` ({forward}`TauCeti.NoncommSymmetricFunction.comul_hsymm`), and
the counit kills $`H_n` for $`n \ge 1` ({forward}`TauCeti.NoncommSymmetricFunction.counit_hsymm`).
-/
noncomputable instance instBialgebra : Bialgebra R (NoncommSymmetricFunction R) :=
  .ofAlgHom (lift fun r => ∑ p ∈ antidiagonal (r + 1), hsymm R p.1 ⊗ₜ[R] hsymm R p.2)
    (lift fun _ => 0)
    (algHom_ext fun r => by
      exact Bialgebra.coassoc_apply_of_comul_eq_sum_antidiagonal (lift_comul_hsymm R) (r + 1))
    (algHom_ext fun r => by
      exact (Bialgebra.rTensor_counit_comul_apply_of_eq_sum_antidiagonal (lift_comul_hsymm R)
        (lift_counit_hsymm R) (r + 1)).trans (Algebra.TensorProduct.lid_symm_apply R _).symm)
    (algHom_ext fun r => by
      exact (Bialgebra.lTensor_counit_comul_apply_of_eq_sum_antidiagonal (lift_comul_hsymm R)
        (lift_counit_hsymm R) (r + 1)).trans (Algebra.TensorProduct.rid_symm_apply R R _).symm)

/-- *The coproduct of a complete homogeneous function*:
$`\Delta(H_n) = \sum_{i + j = n} H_i \otimes H_j`. -/
@[simp]
theorem comul_hsymm (n : ℕ) :
    Coalgebra.comul (R := R) (hsymm R n) =
      ∑ p ∈ antidiagonal n, hsymm R p.1 ⊗ₜ[R] hsymm R p.2 :=
  lift_comul_hsymm R n

/-- *The counit of a complete homogeneous function*: $`\varepsilon(H_0) = 1` and
$`\varepsilon(H_n) = 0` for $`n \ge 1`. -/
@[simp]
theorem counit_hsymm (n : ℕ) :
    Coalgebra.counit (R := R) (hsymm R n) = if n = 0 then 1 else 0 :=
  lift_counit_hsymm R n

/-- *The coproduct of $`H_{\alpha}`* is the ordered product of the coproducts
$`\Delta(H_{a_k}) = \sum_{i + j = a_k} H_i \otimes H_j` of its parts. -/
theorem comul_hsymmComposition {n : ℕ} (α : Composition n) :
    Coalgebra.comul (R := R) (hsymmComposition R α) =
      (α.blocks.map fun b => ∑ p ∈ antidiagonal b, hsymm R p.1 ⊗ₜ[R] hsymm R p.2).prod := by
  rw [hsymmComposition_def, ← Bialgebra.comulAlgHom_apply, map_list_prod, List.map_map]
  simp [Function.comp_def]

/-- *The coproduct of $`H_{a_0} \cdots H_{a_{d-1}}`* for an exponent vector {lean}`a` on
{lean}`Fin d`: it is the sum over the splittings $`a = b + c` into two exponent vectors of
$`H_{b_0} \cdots H_{b_{d-1}} \otimes H_{c_0} \cdots H_{c_{d-1}}`. -/
theorem comul_prod_ofFn_hsymm {d : ℕ} (a : Fin d →₀ ℕ) :
    Coalgebra.comul (R := R) (List.ofFn fun i => hsymm R (a i)).prod =
      ∑ p ∈ antidiagonal a, (List.ofFn fun i => hsymm R (p.1 i)).prod ⊗ₜ[R]
        (List.ofFn fun i => hsymm R (p.2 i)).prod := by
  classical
  -- Multilinearity expands the ordered product of the sums `Δ(H_(a_i))`.
  have h := (MultilinearMap.mkPiAlgebraFin R d
    (NoncommSymmetricFunction R ⊗[R] NoncommSymmetricFunction R)).map_sum_finset
      (fun _ p => hsymm R p.1 ⊗ₜ[R] hsymm R p.2) (fun i => antidiagonal (a i))
  simp only [MultilinearMap.mkPiAlgebraFin_apply, list_prod_ofFn_tmul] at h
  rw [← Bialgebra.comulAlgHom_apply, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, Bialgebra.comulAlgHom_apply, comul_hsymm]
  rw [h]
  -- A choice of splittings of all the `a_i` is a splitting of `a`.
  exact sum_nbij' (fun p => (equivFunOnFinite.symm fun i => (p i).1,
      equivFunOnFinite.symm fun i => (p i).2)) (fun p i => (p.1 i, p.2 i))
    (by simp [Finsupp.ext_iff]) (by simp [Finsupp.ext_iff]) (by simp) (by simp) (by simp)

/-- *The counit of $`H_{\alpha}`* is $`1` for the composition of $`0` and $`0` otherwise. -/
@[simp]
theorem counit_hsymmComposition {n : ℕ} (α : Composition n) :
    Coalgebra.counit (R := R) (hsymmComposition R α) = if n = 0 then 1 else 0 := by
  rw [hsymmComposition_def, ← Bialgebra.counitAlgHom_apply, map_list_prod, List.map_map]
  split_ifs with hn
  · simp [α.blocks_eq_nil.mpr hn]
  · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (mt α.blocks_eq_nil.mp hn)
    exact List.prod_eq_zero (List.mem_map.mpr ⟨b, hb, by simp [(α.blocks_pos hb).ne']⟩)

/-- *The comultiplication of $`\operatorname{NSym}` is cocommutative.* -/
instance instIsCocomm : Coalgebra.IsCocomm R (NoncommSymmetricFunction R) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (NoncommSymmetricFunction R)
        (NoncommSymmetricFunction R)).toAlgHom.comp (Bialgebra.comulAlgHom R _) =
        Bialgebra.comulAlgHom R (NoncommSymmetricFunction R) :=
      algHom_ext fun r => Bialgebra.comm_comul_apply_of_eq_sum_antidiagonal (comul_hsymm R) (r + 1)
    congrm ($h).toLinearMap

end NoncommSymmetricFunction

end TauCeti
