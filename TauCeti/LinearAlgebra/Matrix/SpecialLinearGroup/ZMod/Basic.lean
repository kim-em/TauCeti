/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

set_option doc.verso true

/-!
# Prime-power decomposition and reduction of $`\operatorname{SL}(n, \mathbb{Z}/N\mathbb{Z})`

This file develops the prime-power decomposition
$`\operatorname{SL}(n, \mathbb{Z}/N\mathbb{Z}) \simeq_{*} \prod_{p \in \operatorname{primeFactors}(N)} \operatorname{SL}(n, \mathbb{Z}/p^{v_p(N)}\mathbb{Z})`
(a multiplicative equivalence) for $`N \ne 0` and surjectivity of the reduction map from
$`\operatorname{SL}(n, \mathbb{Z}/N\mathbb{Z})` to $`\operatorname{SL}(n, \mathbb{Z}/M\mathbb{Z})`
(a monoid homomorphism) whenever $`M \mid N` (exact cardinalities live in
{module -checked}`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card`).

The $`p`-group/solvability structure of congruence kernels is in
{module -checked}`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.CongruenceKernel`,
signed-quotient orders are in
{module -checked}`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.SignedQuotient`, and
prime-field $`\operatorname{PSL}_2(\mathbb{F}_p)` orders are in
{module -checked}`TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ZMod`.

## References

* G. Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton University
  Press, 1971, §1.6.
* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §1.2 and Exercise 1.2.3.
-/

public section

open Matrix

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-! ### Prime-power decomposition and reduction modulo divisors -/

/-- For $`N \ne 0`, $`\operatorname{SL}(n, \mathbb{Z}/N\mathbb{Z})` decomposes as the product of
$`\operatorname{SL}(n, \mathbb{Z}/p^{v_p(N)}\mathbb{Z})` over the prime factors of {lean}`N`. -/
noncomputable def zmodEquivPi (n : Type*) [Fintype n] [DecidableEq n] {N : ℕ} (hN : N ≠ 0) :
    SpecialLinearGroup n (ZMod N) ≃*
      ∀ p : N.primeFactors, SpecialLinearGroup n (ZMod (p ^ N.factorization p)) :=
  (mapEquiv n (ZMod.equivPi N hN)).trans
    (piEquiv n fun p : N.primeFactors ↦ ZMod (p ^ N.factorization p))

/-- The {lean}`p`-th component of {lean}`zmodEquivPi n hN A` is reduction modulo
{lean}`(p : ℕ) ^ N.factorization p`. -/
@[simp]
theorem zmodEquivPi_apply {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ} (hN : N ≠ 0)
    (A : SpecialLinearGroup n (ZMod N)) (p : N.primeFactors) :
    zmodEquivPi n hN A p =
      map (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (p ^ N.factorization p))) A := by
  ext i j
  simp only [zmodEquivPi, MulEquiv.trans_apply, piEquiv_apply_coe, coe_mapEquiv_apply,
    Matrix.map_apply, RingEquiv.mapMatrix_apply, map_apply_coe, ← RingEquiv.coe_toRingHom,
    ← RingHom.comp_apply]
  exact congrArg (· (A i j)) <| Subsingleton.elim
    ((Pi.evalRingHom (fun q : N.primeFactors ↦ ZMod (q ^ N.factorization q)) p).comp
      (ZMod.equivPi N hN).toRingHom)
    (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (p ^ N.factorization p)))

/-- *Surjectivity of reduction modulo a divisor*: whenever $`M \mid N`, the natural reduction from
$`\operatorname{SL}(n, \mathbb{Z}/N\mathbb{Z})` to $`\operatorname{SL}(n, \mathbb{Z}/M\mathbb{Z})`
(a monoid homomorphism) is surjective (at $`N = 0`, {lean}`ZMod 0 = ℤ`, so this is reduction from
integral matrices $`\operatorname{SL}(n, \mathbb{Z})`). -/
theorem map_zmod_castHom_surjective {n : Type*} [Fintype n] [DecidableEq n] {M N : ℕ}
    (h : M ∣ N) :
    Function.Surjective (map (n := n) (ZMod.castHom h (ZMod M))) := fun A ↦ by
  obtain ⟨γ, rfl⟩ := map_intCast_zmod_surjective (n := n) (d := M) A
  refine ⟨map (Int.castRingHom (ZMod N)) γ, ?_⟩
  rw [← MonoidHom.comp_apply, map_comp_map,
    RingHom.ext_int ((ZMod.castHom h (ZMod M)).comp (Int.castRingHom (ZMod N)))
      (Int.castRingHom (ZMod M))]

end Matrix.SpecialLinearGroup
