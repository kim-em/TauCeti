/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.Data.Matrix.Block
public import TauCeti.RingTheory.CyclicCohomology.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The even pairing of cyclic cohomology with idempotents

Let $`A` be a unital algebra over a field $`R` of characteristic zero and $`M` an $`R`-module. For
an idempotent $`e` of $`A` and a cyclic $`M`-valued cocycle $`\varphi` of degree $`2m`, the value
$`(m!)^{-1} \varphi(e, \ldots, e)` depends only on the cyclic cohomology class of $`\varphi`. This
file constructs the resulting linear map $`\operatorname{HC}^{2m}(A; M) \to M`. Composed with matrix
extension
$`\operatorname{HC}^{2m}(A; M) \to \operatorname{HC}^{2m}(\operatorname{Matrix}(\iota, \iota, A); M)`,
it gives Connes' even pairing
$`\langle[e], [\varphi]\rangle = (m!)^{-1} (\varphi \# \operatorname{Tr})(e, \ldots, e)` of
idempotent matrices with cyclic cohomology, the pairing from which the Chern character of $`K_0` is
built.

The pairing descends to cohomology because every Hochschild face fixes the constant tuple
$`(e, \ldots, e)`: if $`\varphi = b\psi` with $`\psi` cyclic of odd degree, then
$`\varphi(e, \ldots, e) = \psi(e, \ldots, e)`, while cyclicity in odd degree forces
$`\psi(e, \ldots, e) = -\psi(e, \ldots, e)`.

## Main definitions

* {forward}`TauCeti.cyclicCohomology.evenPairing`: the pairing $`\operatorname{HC}^{2m}(A; M) \to M`
  with an idempotent.

## Main results

* {forward}`TauCeti.apply_const_eq_zero_of_mem_cyclicCoboundaries`: when $`2` is invertible, an
  even-degree cyclic coboundary vanishes on constant idempotent tuples.
* {forward}`TauCeti.cyclicCohomology.evenPairing_mk`: the pairing evaluated on the class of a
  cocycle.
* {forward}`TauCeti.cyclicCohomology.evenPairing_zero`: the zero idempotent pairs to zero.
* {forward}`TauCeti.cyclicCohomology.evenPairing_matrixExtension_mk`: Connes' formula
  $`\langle[e], [\varphi]\rangle = (m!)^{-1} (\varphi \# \operatorname{Tr})(e, \ldots, e)` for an
  idempotent matrix $`e`.
* {forward}`TauCeti.cyclicCohomology.evenPairing_fromBlocks_matrixExtension`: the pairing is
  additive on direct sums,
  $`\langle[e \oplus f], [\varphi]\rangle = \langle[e], [\varphi]\rangle + \langle[f], [\varphi]\rangle`.

## References

* A. Connes, _Noncommutative Geometry_, Chapter III, §3.
* J.-L. Loday, _Cyclic Homology_, §8.3.
-/

public section

noncomputable section

namespace TauCeti

open scoped Nat

section Coboundary

variable {R A M : Type*} [Semiring R] [Invertible (2 : R)] [NonUnitalNonAssocSemiring A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
  [SMulCommClass R R M]

/-- When $`2` is invertible, a cyclic coboundary of even degree vanishes on a constant tuple with
idempotent entry. Associativity is not required: each Hochschild face fixes this tuple. -/
theorem apply_const_eq_zero_of_mem_cyclicCoboundaries {n : ℕ} (hn : Even n)
    {φ : cyclicCochains R A M n} (hφ : φ ∈ cyclicCoboundaries R A M n) {e : A}
    (he : IsIdempotentElem e) :
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) (fun _ ↦ e) = 0 := by
  cases n with
  | zero =>
    rw [cyclicCoboundaries_zero, Submodule.mem_bot] at hφ
    rw [hφ, ZeroMemClass.coe_zero, zero_apply]
  | succ n =>
    obtain ⟨ψ, rfl⟩ := (mem_cyclicCoboundaries_succ_iff _ _ _).1 hφ
    have hodd : ¬Even n := by simpa [Nat.even_add_one] using hn
    rw [coe_cyclicHochschildCoboundary_apply,
      hochschildCoboundary_apply_const_of_isIdempotentElem _ he]
    simp only [hodd, ↓reduceIte]
    -- Cyclicity in odd degree gives `v = -v` for the value `v = ψ(e, …, e)`, so `2 • v = 0`.
    have h := apply_const_eq_neg_of_mem_cyclicCochains ψ.property (Nat.not_even_iff_odd.1 hodd) e
    apply (isUnit_of_invertible (2 : R)).smul_eq_zero.mp
    simpa only [two_smul] using eq_neg_iff_add_eq_zero.mp h

end Coboundary

variable {R A M : Type*} [Field R] [CharZero R] [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M]

namespace cyclicCohomology

/-- The even pairing $`\langle[e], [\varphi]\rangle = (m!)^{-1} \varphi(e, \ldots, e)` of an
idempotent {lean}`e` with cyclic cohomology classes of degree $`2m`. -/
def evenPairing (e : A) (he : IsIdempotentElem e) (m : ℕ) :
    cyclicCohomology R A M (2 * m) →ₗ[R] M :=
  desc (2 * m)
    ((m ! : R)⁻¹ •
      { toFun φ := ((φ : cyclicCochains R A M (2 * m)) :
          MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ A) M) fun _ ↦ e
        map_add' _ _ := rfl
        map_smul' _ _ := rfl })
    fun _ hφ ↦ by
      let := invertibleOfNonzero (two_ne_zero (α := R))
      simp [apply_const_eq_zero_of_mem_cyclicCoboundaries (even_two_mul m) hφ he]

/-- The even pairing of an idempotent {lean}`e` with the class of a cyclic cocycle {lean}`φ` is
$`(m!)^{-1} \varphi(e, \ldots, e)`. -/
@[simp]
theorem evenPairing_mk (e : A) (he : IsIdempotentElem e) (m : ℕ)
    (φ : cyclicCocycles R A M (2 * m)) :
    evenPairing e he m (mk R A M (2 * m) φ) =
      (m ! : R)⁻¹ • ((φ : cyclicCochains R A M (2 * m)) :
        MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ A) M) fun _ ↦ e := by
  simp [evenPairing]

/-- The even pairing of the zero idempotent vanishes. -/
@[simp]
theorem evenPairing_zero (m : ℕ) :
    evenPairing (R := R) (M := M) (0 : A) IsIdempotentElem.zero m = 0 := by
  ext φ
  simp only [LinearMap.coe_comp, Function.comp_apply, evenPairing_mk, LinearMap.zero_apply]
  rw [MultilinearMap.map_coord_zero _ 0 rfl, smul_zero]

/-- *Connes' even pairing* of an idempotent matrix {lean}`e` with cyclic cohomology: on the class of
a cyclic cocycle {lean}`φ` of degree $`2m`, it is
$`(m!)^{-1} (\varphi \# \operatorname{Tr})(e, \ldots, e)`. -/
theorem evenPairing_matrixExtension_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Matrix ι ι A) (he : IsIdempotentElem e) (m : ℕ) (φ : cyclicCocycles R A M (2 * m)) :
    evenPairing e he m (matrixExtension M ι (2 * m) (mk R A M (2 * m) φ)) =
      (m ! : R)⁻¹ • matrixCochainExtension ι (2 * m)
        ((φ : cyclicCochains R A M (2 * m)) :
          MultilinearMap (RingHom.id R) (fun _ : Fin (2 * m + 1) ↦ A) M) fun _ ↦ e := by
  rw [matrixExtension_mk, evenPairing_mk, coe_matrixCyclicCochainExtension_apply]

/-- *Additivity of the even pairing on direct sums*: the even pairing of the block-diagonal
idempotent matrix $`e \oplus f` is the sum of the even pairings of {lean}`e` and {lean}`f`. -/
theorem evenPairing_fromBlocks_matrixExtension {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {e : Matrix ι ι A} {f : Matrix κ κ A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (m : ℕ) (c : cyclicCohomology R A M (2 * m)) :
    evenPairing (Matrix.fromBlocks e 0 0 f) (he.fromBlocks_zero₁₂_zero₂₁ hf) m
        (matrixExtension M (ι ⊕ κ) (2 * m) c) =
      evenPairing e he m (matrixExtension M ι (2 * m) c) +
        evenPairing f hf m (matrixExtension M κ (2 * m) c) := by
  obtain ⟨φ, rfl⟩ := mk_surjective R A M (2 * m) c
  simp only [evenPairing_matrixExtension_mk, matrixCochainExtension_fromBlocks_zero₁₂_zero₂₁,
    smul_add]

end cyclicCohomology

end TauCeti
