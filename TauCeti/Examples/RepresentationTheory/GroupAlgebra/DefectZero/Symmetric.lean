/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LittleWedderburn
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Symmetric
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Algebra
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.DefectZero.Simple
import scripts.DocRoles

set_option doc.verso true

/-!
# The defect-zero block of $`\mathbb{F}_2[S_3]` is $`M_2(\mathbb{F}_2)`

The Check of the defect-zero criterion on {forward_lean}`S₃ = Equiv.Perm (Fin 3)` over
$`\mathbb{F}_2`, which splits $`S_3`: the block $`\rho + \rho^2` of $`\mathbb{F}_2[S_3]` ($`\rho` a
$`3`-cycle), of defect group $`1`, has block algebra isomorphic to $`M_2(\mathbb{F}_2)`, of
dimension $`4`.

The argument: a block of defect group $`1` has block algebra $`M_n(D)` for a finite-dimensional
division algebra $`D` over $`\mathbb{F}_2`
({name}`TauCeti.IsBlockIdempotent.exists_algEquiv_matrix_divisionRing_of_isDefectGroup_bot`), and
$`D` is finite, hence commutative ({name}`littleWedderburn`). The block algebra of $`\rho + \rho^2`
is not commutative, since $`\rho` and the transposition $`s = (0\ 1)` act there without commuting,
so $`n \ge 2`; and it has dimension at most $`4`, since $`\mathbb{F}_2[S_3]` has dimension $`6` and
the block algebra of the other block $`1 + \rho + \rho^2` contains the independent elements
$`1 + \rho + \rho^2` and $`(1 + \rho + \rho^2) s`. So $`n^2 \dim D \le 4` forces $`n = 2` and
$`D = \mathbb{F}_2`.
-/

public section

namespace TauCeti.DefectZeroSymmetricExamples

open _root_.MonoidAlgebra Module GroupAlgebraBlockExamples Examples.BlockDefectSymmetric
  PrincipalBlockDefectExamples

/-- The blocks $`1 + \rho + \rho^2` and $`\rho + \rho^2` of $`\mathbb{F}_2[S_3]`. -/
noncomputable abbrev blocksS₃ : Fin 2 → Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) S₃) :=
  ![blockOneS₃, blockTwoS₃]

/-- The blocks $`1 + \rho + \rho^2` and $`\rho + \rho^2` of $`\mathbb{F}_2[S_3]` form a complete
orthogonal family. -/
theorem completeOrthogonalIdempotents_blocksS₃ : CompleteOrthogonalIdempotents blocksS₃ :=
  CompleteOrthogonalIdempotents.pair_iff.2
    ⟨isBlockIdempotent_blockOneS₃.isIdempotentElem, eq_sub_of_add_eq' blockOneS₃_add_blockTwoS₃⟩

/-- Each member of {name}`blocksS₃` is a block idempotent. -/
theorem isBlockIdempotent_blocksS₃ (i : Fin 2) : IsBlockIdempotent (blocksS₃ i) := by
  fin_cases i
  exacts [isBlockIdempotent_blockOneS₃, isBlockIdempotent_blockTwoS₃]

/-- The block algebra of $`1 + \rho + \rho^2` contains two linearly independent elements, its
identity $`1 + \rho + \rho^2` and $`(1 + \rho + \rho^2) s (1 + \rho + \rho^2)`. -/
theorem two_le_finrank_blockAlgebra_blockOneS₃ :
    2 ≤ finrank (ZMod 2) isBlockIdempotent_blockOneS₃.BlockAlgebra := by
  set hb := isBlockIdempotent_blockOneS₃
  have hli : LinearIndependent (ZMod 2)
      ![(1 : hb.BlockAlgebra), hb.isIdempotentElem_val.compress (of (ZMod 2) S₃ s)] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h := congrArg Subtype.val hab
    simp only [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_smul,
      IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero,
      IsIdempotentElem.val_compress, coe_blockOneS₃] at h
    have h1 := congrArg (fun x ↦ x.coeff 1) h
    have hs := congrArg (fun x ↦ x.coeff s) h
    simp only [add_mul, mul_add, one_mul, mul_one, of_apply, single_mul_single, one_def] at h1 hs
    -- The coefficient of `(1 + ρ + ρ²) s (1 + ρ + ρ²)` at `s` is `3 = 1`.
    have key : ∀ u : ZMod 2, u + u + u = 0 → u = 0 := by decide
    exact ⟨by simpa +decide [Finsupp.single_apply] using h1,
      key b (by simpa +decide [Finsupp.single_apply] using hs)⟩
  simpa using hli.fintype_card_le_finrank

/-- The block algebra of $`\rho + \rho^2` has dimension at most $`4`: $`\mathbb{F}_2[S_3]` has
dimension $`6`, and the block algebra of $`1 + \rho + \rho^2` has dimension at least $`2`. -/
theorem finrank_blockAlgebra_blockTwoS₃_le :
    finrank (ZMod 2) isBlockIdempotent_blockTwoS₃.BlockAlgebra ≤ 4 := by
  have h6 : finrank (ZMod 2) (MonoidAlgebra (ZMod 2) S₃) = 6 := by
    rw [(coeffLinearEquiv (ZMod 2)).finrank_eq, finrank_finsupp_self, Fintype.card_perm,
      Fintype.card_fin]
    rfl
  rw [(algEquivPiBlockAlgebra completeOrthogonalIdempotents_blocksS₃
    isBlockIdempotent_blocksS₃).toLinearEquiv.finrank_eq, finrank_pi_fintype,
    Fin.sum_univ_two] at h6
  have h0 := two_le_finrank_blockAlgebra_blockOneS₃
  -- `blocksS₃ i` is the `i`-th block definitionally, so the block algebras coincide; the
  -- dependent type of the block algebra blocks rewriting with that equation, hence `change`.
  change finrank (ZMod 2) isBlockIdempotent_blockOneS₃.BlockAlgebra +
    finrank (ZMod 2) isBlockIdempotent_blockTwoS₃.BlockAlgebra = 6 at h6
  omega

/-- The block algebra of $`\rho + \rho^2` is not commutative: {name}`ρ` and {name}`s` act there
without commuting, since $`(\rho + \rho^2) \rho s` has coefficient $`1` at $`\rho^2 s` and
$`(\rho + \rho^2) s \rho` has coefficient $`0`. -/
theorem not_commute_blockAlgebra_blockTwoS₃ :
    ¬ ∀ x y : isBlockIdempotent_blockTwoS₃.BlockAlgebra, x * y = y * x := by
  set hb := isBlockIdempotent_blockTwoS₃
  intro h
  have h' := congrArg (fun x ↦ (Subtype.val x).coeff (ρ ^ 2 * s))
    (h (hb.isIdempotentElem_val.compress (of (ZMod 2) S₃ ρ))
      (hb.isIdempotentElem_val.compress (of (ZMod 2) S₃ s)))
  simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress, coe_blockTwoS₃,
    add_mul, mul_add, of_apply, single_mul_single] at h'
  simp +decide [Finsupp.single_apply] at h'

/-- *Check.* The defect-zero block $`\rho + \rho^2` of $`\mathbb{F}_2[S_3]` is a matrix algebra over
$`\mathbb{F}_2`: its block algebra is isomorphic to $`M_2(\mathbb{F}_2)`. -/
theorem nonempty_algEquiv_matrix_blockAlgebra_blockTwoS₃ :
    Nonempty (isBlockIdempotent_blockTwoS₃.BlockAlgebra ≃ₐ[ZMod 2]
      Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ :=
    isBlockIdempotent_blockTwoS₃.exists_algEquiv_matrix_divisionRing_of_isDefectGroup_bot
      isDefectGroup_blockTwoS₃_bot
  have : Finite D := Module.finite_of_finite (ZMod 2)
  let : Field D := littleWedderburn D
  have hdim := e.toLinearEquiv.finrank_eq
  rw [finrank_matrix, Fintype.card_fin] at hdim
  have hD : 0 < finrank (ZMod 2) D := finrank_pos
  have hle := finrank_blockAlgebra_blockTwoS₃_le
  -- `n ≠ 1`: otherwise the block algebra would be commutative.
  have hn1 : n ≠ 1 := by
    rintro rfl
    refine not_commute_blockAlgebra_blockTwoS₃ fun x y ↦ e.injective ?_
    rw [map_mul, map_mul]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain rfl : n = 2 := by
    rcases n with _ | _ | _ | n
    · exact absurd rfl hn0
    · exact absurd rfl hn1
    · rfl
    · nlinarith
  have hD1 : finrank (ZMod 2) D = 1 := by omega
  have eD : D ≃ₐ[ZMod 2] ZMod 2 :=
    (Subalgebra.topEquiv.symm.trans
      (Subalgebra.equivOfEq _ _ (Subalgebra.bot_eq_top_of_finrank_eq_one hD1).symm)).trans
      (Algebra.botEquiv (ZMod 2) D)
  exact ⟨e.trans eD.mapMatrix⟩

/-- *Check.* The block algebra of the defect-zero block $`\rho + \rho^2` of $`\mathbb{F}_2[S_3]` has
dimension $`4`. -/
theorem finrank_blockAlgebra_blockTwoS₃ :
    finrank (ZMod 2) isBlockIdempotent_blockTwoS₃.BlockAlgebra = 4 := by
  obtain ⟨e⟩ := nonempty_algEquiv_matrix_blockAlgebra_blockTwoS₃
  rw [e.toLinearEquiv.finrank_eq, finrank_matrix, Fintype.card_fin, finrank_self]

end TauCeti.DefectZeroSymmetricExamples
