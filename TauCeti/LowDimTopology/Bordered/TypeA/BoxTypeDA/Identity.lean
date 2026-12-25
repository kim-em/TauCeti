/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
import scripts.DocRoles

set_option doc.verso true

/-!
# The block matrix of the identity type $`\mathit{DA}` bimodule

The operations of a box product with a type $`\mathit{DA}` bimodule $`P` are read off its block
matrix ({name}`TauCeti.TypeDAStructure.blockMatrix`), whose entry from $`x` to $`x'` is the
coefficient matrix of the block of inputs between $`x` and $`x'`. For the identity bimodule $`[I]`
({name}`TauCeti.TypeDAStructure.identity`), whose single operation is
$`\delta^1_2(s, a) = \sum_{t} \iota(s) \cdot a \cdot \iota(t) \otimes t`, the block matrix only has
the entries $`\iota(s) \cdot a_{x+1} \cdot \iota(t)` from $`x` to $`x + 1`
({forward}`TauCeti.TypeDAStructure.identity_blockMatrix_apply`): it vanishes off the superdiagonal
({forward}`TauCeti.TypeDAStructure.identity_blockMatrix_apply_eq_zero`), and its block from $`x` to
$`x + 1` is $`\delta^1_2(a_{x+1})`
({forward}`TauCeti.TypeDAStructure.identity_blockMatrix_castSucc_succ`).

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.
-/

public section

open Finset

namespace TauCeti.TypeDAStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {S : Type*} [Fintype S] [CharP R 2]
  {d : A →ₗ[R] A} {ι : S → A}

/-- The entries of the block matrix ({name}`TauCeti.TypeDAStructure.blockMatrix`) of the identity
bimodule: only a block of a single input $`a_{x+1}` carries a nonzero matrix, with entry
$`\iota(s) \cdot a_{x+1} \cdot \iota(t)` from {lean}`s` to {lean}`t`. -/
theorem identity_blockMatrix_apply (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) {n : ℕ} (a : Fin n → A)
    (x x' : Fin (n + 1)) (s t : S) :
    (identity ι hd hι hιι hsum).blockMatrix a x x' s t =
      if h : (x' : ℕ) = x + 1 then ι s * a ⟨x, by omega⟩ * ι t else 0 := by
  rw [blockMatrix_apply]
  split_ifs with hle h h
  · rw [(identity ι hd hι hιι hsum).coeff_congr (show (x' : ℕ) - x = 1 by omega)
      (a := fun _ => a ⟨x, by omega⟩) fun l => congrArg a (Fin.ext (by
        have := l.isLt
        dsimp only
        omega)), identity_coeff_one_apply]
  · rw [identity_coeff_eq_zero hd hι hιι hsum (by omega), zero_apply, Matrix.zero_apply]
  · omega
  · rw [Matrix.zero_apply]

/-- The block matrix of the identity bimodule vanishes off the superdiagonal: its only operation
$`\delta^1_2` takes one input. -/
theorem identity_blockMatrix_apply_eq_zero (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) {n : ℕ} (a : Fin n → A)
    {x x' : Fin (n + 1)} (h : (x' : ℕ) ≠ x + 1) :
    (identity ι hd hι hιι hsum).blockMatrix a x x' = 0 :=
  Matrix.ext fun s t => by simp [identity_blockMatrix_apply, h]

/-- The entry of the block matrix of the identity bimodule from {lean}`x` to $`x + 1` is
$`\delta^1_2(a_{x+1})`. -/
theorem identity_blockMatrix_castSucc_succ (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) {n : ℕ} (a : Fin n → A) (x : Fin n) :
    (identity ι hd hι hιι hsum).blockMatrix a x.castSucc x.succ =
      (identity ι hd hι hιι hsum).coeff 1 fun _ => a x :=
  Matrix.ext fun s t => by simp [identity_blockMatrix_apply]

end TauCeti.TypeDAStructure
