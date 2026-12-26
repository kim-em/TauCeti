/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.RingTheory.CyclicCohomology.OddPairing.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The odd pairing of cyclic cohomology with algebraic $`K_1`

Let $`A` be a unital complex algebra and $`M` a complex vector space. Connes' odd pairing
$`\langle[u], [\varphi]\rangle` of an invertible matrix $`u` over $`A` with a class
$`[\varphi] \in HC^{2m+1}(A; M)` is computed through the matrix extension
$`\varphi \# \operatorname{Tr}` ({name}`TauCeti.cyclicCohomology.oddPairing`). This file shows that
it descends to algebraic $`K_1(A) = \operatorname{GL}_{\infty}(A) / E_{\infty}(A)`:

* relabelling the rows and columns of $`u` does not change the pairing
  ({name}`Equiv.oddPairing_reindexGL`), and neither does the stabilization $`u \mapsto u \oplus 1`,
  so the pairings of the groups $`\operatorname{GL}_n(A)` assemble into a homomorphism on
  $`\operatorname{GL}_{\infty}(A)`;
* the pairing is multiplicative and takes values in an abelian group, so this homomorphism
  factors through the abelianization $`K_1(A)` of $`\operatorname{GL}_{\infty}(A)`.

The result is a homomorphism from $`K_1(A)` to the additive group of functionals on
$`HC^{2m+1}(A; M)`, written multiplicatively as for {name}`TauCeti.cyclicCohomology.oddPairingHom`.

## Main definitions

* {forward}`TauCeti.AlgebraicK1.oddPairing`: Connes' odd pairing of algebraic $`K_1` with odd cyclic
  cohomology.

## Main results

* {forward}`TauCeti.cyclicCohomology.oddPairing_stabilizeGL`: the odd pairing is invariant under
  stabilization $`\operatorname{GL}_m(A) \to \operatorname{GL}_n(A)`.
* {forward}`TauCeti.AlgebraicK1.oddPairing_mk`: on the class of an invertible matrix, the pairing on
  $`K_1` is the odd pairing of the matrix.
* {forward}`TauCeti.AlgebraicK1.oddPairing_map`: the pairing is natural for algebra homomorphisms.

## References

* A. Connes, _Noncommutative Geometry_, Chapter III, §3, Proposition 3.
* J.-L. Loday, _Cyclic Homology_, §8.3.
-/

public section

noncomputable section

namespace TauCeti

variable {A M : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]

namespace cyclicCohomology

/-- *Stabilization invariance of the odd pairing*: the stabilization $`u \mapsto u \oplus 1` from
{lean}`GL (Fin m) A` to {lean}`GL (Fin n) A` does not change the odd pairing. -/
theorem oddPairing_stabilizeGL {m n : ℕ} (h : m ≤ n) (u : GL (Fin m) A) (k : ℕ)
    (c : cyclicCohomology ℂ A M (2 * k + 1)) :
    oddPairing (stabilizeGL A h u) k (matrixExtension M (Fin n) (2 * k + 1) c) =
      oddPairing u k (matrixExtension M (Fin m) (2 * k + 1) c) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [stabilizeGL_eq_reindexGL_fromBlocksGL, Equiv.oddPairing_reindexGL]
  exact oddPairing_matrixExtension_of_val_eq_fromBlocks_one (by simp) k c

end cyclicCohomology

namespace AlgebraicK1

open cyclicCohomology

variable (A M) in
/-- *Connes' odd pairing of algebraic $`K_1` with cyclic cohomology* in degree $`2m + 1`: the class
of an invertible matrix $`u` is sent to the functional
$`[\varphi] \mapsto \langle[u], [\varphi]\rangle` on $`HC^{2m+1}(A; M)`, computed through the matrix
extension $`\varphi \# \operatorname{Tr}`. It is a homomorphism to the additive group of
functionals, written multiplicatively. -/
def oddPairing (m : ℕ) :
    AlgebraicK1 A →* Multiplicative (cyclicCohomology ℂ A M (2 * m + 1) →ₗ[ℂ] M) :=
  lift (fun n ↦
    { toFun u := .ofAdd
        (cyclicCohomology.oddPairing u m ∘ₗ matrixExtension M (Fin n) (2 * m + 1))
      map_one' := by simp
      map_mul' u v := by simp [LinearMap.add_comp] })
    fun _ _ h u ↦ congrArg Multiplicative.ofAdd
      (LinearMap.ext fun c ↦ oddPairing_stabilizeGL h u m c)

/-- On the class of an invertible matrix {lean}`u`, the odd pairing of algebraic $`K_1` is the odd
pairing of {lean}`u` with the matrix extensions of cyclic cohomology classes. -/
@[simp]
theorem oddPairing_mk (m n : ℕ) (u : GL (Fin n) A) :
    oddPairing A M m (mk A n u) =
      .ofAdd (cyclicCohomology.oddPairing u m ∘ₗ matrixExtension M (Fin n) (2 * m + 1)) :=
  lift_mk ..

/-- *Naturality of the odd pairing on algebraic $`K_1`*: for an algebra homomorphism
{lean}`f : A →ₐ[ℂ] B`, the image of a class {lean}`x` under $`K_1(A) \to K_1(B)` pairs with a class
of {lean}`B` as {lean}`x` pairs with the pullback of the class along {lean}`f`. -/
theorem oddPairing_map {B : Type _} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (m : ℕ)
    (x : AlgebraicK1 A) :
    (oddPairing B M m (map (f : A →+* B) x)).toAdd =
      (oddPairing A M m x).toAdd ∘ₗ (cyclicCohomology.map M (f : A →ₙₐ[ℂ] B) (2 * m + 1)).hom := by
  obtain ⟨n, u, rfl⟩ := exists_mk x
  refine LinearMap.ext fun c ↦ ?_
  simp only [map_mk, oddPairing_mk, toAdd_ofAdd, LinearMap.comp_apply]
  rw [matrixExtension_map, ← cyclicCohomology.oddPairing_map]
  refine congrArg (fun v ↦ cyclicCohomology.oddPairing v m _) (Units.ext ?_)
  simp

end AlgebraicK1

end TauCeti
