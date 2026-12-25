/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.InverseTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverse-transpose duality for minuscule double cosets and Hecke operators of
$`\operatorname{GL}_n`

Let $`R` be a commutative ring with an algebra map to a field $`K`, let
$`K_0 = \operatorname{integralGL}(R, K, \operatorname{Fin}(n))`, and let
$`\eta_j = \operatorname{diag}(\pi^{(j)}, 1^{(n - j)})` ({name}`HeckeRing.GLn.minusculeDiag`) for
$`\pi \in K^x` and $`j : \mathbb{N}`. The inverse-transpose automorphism $`\theta(g) = (g^{-1})^T`
({name}`Matrix.GeneralLinearGroup.inverseTranspose`) preserves $`K_0` and inverts diagonal matrices,
so $`g \mapsto \eta_n \cdot \theta(g)` swaps $`K_0 \eta_j K_0` and $`K_0 \eta_{n - j} K_0`; since
the transpose is $`g \mapsto \theta(g^{-1})`, it preserves $`K_0 \eta_j K_0`
({name}`HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`, in
{module}`TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule`).

Combining this set-level bijection with the general indicator duality
{name}`Representation.heckeOperator_comp_inverseTranspose_indicator` shows that on any
representation $`\rho` of $`\operatorname{GL}_n(K)` and $`K_0`-invariant vector $`v`, the minuscule
double coset operator $`[K_0 \eta_j K_0]` for $`\rho \circ \theta` equals $`\rho(\eta_n^{-1})`
applied to $`[K_0 \eta_{n - j} K_0]` for $`\rho`.

## Main results

* {forward}`HeckeRing.GLn.minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff`: action of
  $`g \mapsto \eta_n \cdot \theta(g)` on minuscule double cosets.
* {forward}`HeckeRing.GLn.doubleCosetOperator_comp_inverseTranspose_minusculeDiag`:
  representation-theoretic duality of minuscule double coset operators under inverse transpose.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), Chapter 3.
* Adapted from grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
  Anthropic PBC): the source's lemma on membership in partial cosets under the inverse transpose and
  the source's partial Hecke duality lemma ($`m = 0`) in
  [src/Lib/LocalGL/Iwahori/HeckeDegrees.lean][HeckeDegrees], generalized to any commutative ring
  $`R`, field $`K`, $`\pi : K^x`, and representation over a commutative semiring $`A`.

[HeckeDegrees]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean
-/

public section

open Matrix DoubleCoset TauCeti
open scoped Pointwise

namespace HeckeRing.GLn

section MatrixDuality

variable {K : Type*} [Field K] {n : ℕ}
variable {R : Type*} [CommRing R] [Algebra R K]

/-- *Duality of minuscule double cosets.* $`g \mapsto \eta_n \cdot \theta(g)` carries
$`K_0 \eta_j K_0` bijectively onto $`K_0 \eta_{n - j} K_0`. -/
theorem minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (π : Kˣ) (j : ℕ)
    (g : GL (Fin n) K) :
    minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g ∈
        doubleCoset (minusculeDiag π n (n - j))
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      g ∈ doubleCoset (minusculeDiag π n j)
        (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  have hsub : n - min j n = n - j := by omega
  rw [← minusculeDiag_min π n j, ← hsub,
    ← DoubleCoset.doubleCoset_eq_of_mem
      (minusculeDiag_self_mul_inv_mem_doubleCoset π (min_le_right j n)),
    ← inverseTranspose_minusculeDiag π n (min j n),
    DoubleCoset.mul_mem_doubleCoset_mul_iff_of_mem_center (minusculeDiag_self_mem_center π n),
    inverseTranspose_mem_doubleCoset_integralGL_iff]

end MatrixDuality

section RepresentationDuality

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- *Duality of minuscule Hecke operators on representations.* On any
$`\operatorname{GL}_n(R)`-invariant vector {lean}`v`, $`[K_0 \eta_j K_0]` for $`\rho \circ \theta`
equals $`\rho(\eta_n^{-1})` applied to $`[K_0 \eta_{n - j} K_0]` for {lean}`ρ`. -/
theorem doubleCosetOperator_comp_inverseTranspose_minusculeDiag
    (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) (j : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    Representation.doubleCosetOperator (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom)
        (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ρ (minusculeDiag π n n)⁻¹
        (ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n (n - j)) v) := by
  rw [Representation.doubleCosetOperator_def, Representation.doubleCosetOperator_def]
  exact ρ.heckeOperator_comp_inverseTranspose_indicator
    (fun _ _ hk ↦ DoubleCoset.mul_mem_doubleCoset_iff_right hk) (minusculeDiag π n n)⁻¹
    (fun g ↦ by
      rw [inv_inv]
      exact minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (R := R) π j g) hv

end RepresentationDuality

end HeckeRing.GLn
