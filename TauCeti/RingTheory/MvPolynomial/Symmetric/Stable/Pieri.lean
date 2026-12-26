/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import scripts.DocRoles

set_option doc.verso true

/-!
# The Pieri rules in the symmetric functions and their $`\omega`-duality

In the ring $`\Lambda_R` of symmetric functions, multiplying a Schur function by $`h_r` adds
horizontal strips and multiplying it by $`e_r` adds vertical strips:

$`h_r \cdot s_{\nu} = \sum_{\mu} s_{\mu}` and $`e_r \cdot s_{\nu} = \sum_{\mu} s_{\mu}`,

the first sum running over the partitions $`\mu` of $`|\nu| + r` whose Young diagram is interlaced
by that of $`\nu` (the skew shape $`\mu / \nu` is a horizontal strip,
{name}`YoungDiagram.InterlacedBy`), the second over those for which $`\mu / \nu` is a vertical strip
({name}`YoungDiagram.IsVerticalStrip`). Both identities descend from the Pieri rules in finitely
many variables ({name}`TauCeti.hsymm_mul_schurPoly` and {name}`TauCeti.esymm_mul_schurPoly`), so
they hold over any commutative semiring, both in homogeneous degree $`n + r`
({forward}`TauCeti.stableSymmetricMul_stableSchur_stableHsymm` and
{forward}`TauCeti.stableSymmetricMul_stableSchur_stableEsymm`) and in $`\Lambda_R`
({forward}`TauCeti.SymmetricFunction.of_stableHsymm_mul_of_stableSchur` and
{forward}`TauCeti.SymmetricFunction.of_stableEsymm_mul_of_stableSchur`).

Over a commutative ring, the involution $`\omega` exchanges the two rules. It sends $`h_r` to $`e_r`
and $`s_{\mu}` to $`s_{\mu^t}` ({name}`TauCeti.SymmetricFunction.omega_of_stableSchur`), and a skew
shape is a vertical strip exactly when its transpose is a horizontal strip
({name}`YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose`). Thus $`\omega` sends the
horizontal-strip sum over $`\nu` to the vertical-strip sum over $`\nu^t` and conversely
({forward}`TauCeti.stableOmega_sum_interlacedBy`,
{forward}`TauCeti.stableOmega_sum_isVerticalStrip`,
{forward}`TauCeti.SymmetricFunction.omega_sum_interlacedBy`, and
{forward}`TauCeti.SymmetricFunction.omega_sum_isVerticalStrip`).

## Main results

* {forward}`TauCeti.stableSymmetricMul_stableSchur_stableHsymm`,
  {forward}`TauCeti.SymmetricFunction.of_stableHsymm_mul_of_stableSchur`: *the Pieri rule*
  $`h_r \cdot s_\nu = \sum s_\mu` over horizontal strips.
* {forward}`TauCeti.stableSymmetricMul_stableHsymm_stableSchur`: the Pieri rule with $`h_r` as the
  first factor, as a sum over the partitions of $`r + n`.
* {forward}`TauCeti.stableSymmetricMul_stableSchur_stableEsymm`,
  {forward}`TauCeti.SymmetricFunction.of_stableEsymm_mul_of_stableSchur`: *the dual Pieri rule*
  $`e_r \cdot s_\nu = \sum s_\mu` over vertical strips.
* {forward}`TauCeti.stableOmega_sum_interlacedBy`,
  {forward}`TauCeti.stableOmega_sum_isVerticalStrip`,
  {forward}`TauCeti.SymmetricFunction.omega_sum_interlacedBy`,
  {forward}`TauCeti.SymmetricFunction.omega_sum_isVerticalStrip`: $`\omega` exchanges
  horizontal-strip and vertical-strip sums of Schur functions along partition conjugation.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, (5.16) and (5.17).
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Theorem 7.15.7.
-/

public section

namespace TauCeti

open Finset MvPolynomial DirectSum YoungDiagram

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

open scoped Classical in
/-- *The Pieri rule for Schur functions* in degree $`n + r`: multiplying the Schur function
$`s_{\nu}` of a partition {lean}`ν` of {lean}`n` by the complete homogeneous symmetric function
$`h_r` gives the sum of the Schur functions $`s_{\mu}` over the partitions $`\mu` of $`n + r` whose
Young diagram contains that of {lean}`ν` with a horizontal strip as complement. -/
theorem stableSymmetricMul_stableSchur_stableHsymm (ν : n.Partition) (r : ℕ) :
    stableSymmetricMul R n r (stableSchur R ν) (stableHsymm R r) =
      ∑ μ : (n + r).Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
        stableSchur R μ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableSchur,
    coe_stableSymmetricProj_stableHsymm, mul_comm, map_sum, Submodule.coe_sum]
  simp only [coe_stableSymmetricProj_stableSchur]
  -- The finite rule is stated with the classical decidable equality on the alphabet, so the two
  -- `hsymm (Fin d)` differ only in that instance.
  convert hsymm_mul_schurPoly (σ := Fin d) (R := R) ν r

open scoped Classical in
/-- *The Pieri rule for Schur functions* with the complete homogeneous factor first, in degree
$`r + n`: $`h_r \cdot s_{\nu}` is the sum of the Schur functions $`s_{\mu}` over the partitions
$`\mu` of $`r + n` whose Young diagram contains that of {lean}`ν` with a horizontal strip as
complement. -/
theorem stableSymmetricMul_stableHsymm_stableSchur (r : ℕ) (ν : n.Partition) :
    stableSymmetricMul R r n (stableHsymm R r) (stableSchur R ν) =
      ∑ μ : (r + n).Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
        stableSchur R μ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableSchur,
    coe_stableSymmetricProj_stableHsymm, map_sum, Submodule.coe_sum]
  simp only [coe_stableSymmetricProj_stableSchur, schurPoly_eq_rename]
  -- A Schur polynomial depends only on the Young diagram of its partition, so the finite rule,
  -- a sum over the partitions of `n + r`, is also the sum over the partitions of `r + n`.
  have hsum {a b : ℕ} (hab : a = b) (f : YoungDiagram → MvPolynomial (Fin d) R) :
      ∑ μ : a.Partition with (ofPartition μ).InterlacedBy (ofPartition ν), f (ofPartition μ) =
        ∑ μ : b.Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
          f (ofPartition μ) := by
    subst hab
    rfl
  rw [← hsum (add_comm n r) fun D =>
    rename (Fintype.equivFin (Fin d)).symm (diagramSchurPoly (Fintype.card (Fin d)) R D)]
  have h := hsymm_mul_schurPoly (σ := Fin d) (R := R) ν r
  simp only [schurPoly_eq_rename] at h
  -- As above, the two `hsymm (Fin d)` differ only in the decidable equality instance.
  convert h

open scoped Classical in
/-- *The dual Pieri rule for Schur functions* in degree $`n + r`: multiplying the Schur function
$`s_{\nu}` of a partition {lean}`ν` of {lean}`n` by the elementary symmetric function $`e_r` gives
the sum of the Schur functions $`s_{\mu}` over the partitions $`\mu` of $`n + r` whose Young diagram
contains that of {lean}`ν` with a vertical strip as complement. -/
theorem stableSymmetricMul_stableSchur_stableEsymm (ν : n.Partition) (r : ℕ) :
    stableSymmetricMul R n r (stableSchur R ν) (stableEsymm R r) =
      ∑ μ : (n + r).Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        stableSchur R μ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableSchur,
    coe_stableSymmetricProj_stableEsymm, mul_comm, esymm_mul_schurPoly, map_sum, Submodule.coe_sum]
  simp only [coe_stableSymmetricProj_stableSchur]

namespace SymmetricFunction

open scoped Classical in
/-- *The Pieri rule* in the symmetric functions: for a partition {lean}`ν` of {lean}`n` and every
{lean}`r`, $`h_r \cdot s_{\nu} = \sum_{\mu} s_{\mu}`, the sum running over the partitions $`\mu` of
$`n + r` whose Young diagram contains that of {lean}`ν` with a horizontal strip as complement. -/
theorem of_stableHsymm_mul_of_stableSchur (ν : n.Partition) (r : ℕ) :
    DirectSum.of _ r (stableHsymm R r) * DirectSum.of _ n (stableSchur R ν) =
      ∑ μ : (n + r).Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
        (DirectSum.of _ (n + r) (stableSchur R μ) : SymmetricFunction R) := by
  rw [mul_comm, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    stableSymmetricMul_stableSchur_stableHsymm, map_sum]

open scoped Classical in
/-- *The dual Pieri rule* in the symmetric functions: for a partition {lean}`ν` of {lean}`n` and
every {lean}`r`, $`e_r \cdot s_{\nu} = \sum_{\mu} s_{\mu}`, the sum running over the partitions
$`\mu` of $`n + r` whose Young diagram contains that of {lean}`ν` with a vertical strip as
complement. -/
theorem of_stableEsymm_mul_of_stableSchur (ν : n.Partition) (r : ℕ) :
    DirectSum.of _ r (stableEsymm R r) * DirectSum.of _ n (stableSchur R ν) =
      ∑ μ : (n + r).Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        (DirectSum.of _ (n + r) (stableSchur R μ) : SymmetricFunction R) := by
  rw [mul_comm, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    stableSymmetricMul_stableSchur_stableEsymm, map_sum]

end SymmetricFunction

end CommSemiring

/-! ### $`\omega`-duality between horizontal-strip and vertical-strip sums -/

section CommRing

variable {R : Type*} [CommRing R] {n m : ℕ}

open scoped Classical in
/-- *The degreewise involution {name}`stableOmega` carries a horizontal-strip sum of Schur functions
to the vertical-strip sum over the conjugate shape.* -/
theorem stableOmega_sum_interlacedBy (ν : n.Partition) :
    stableOmega R m
      (∑ μ : m.Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
        stableSchur R μ) =
    ∑ μ : m.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν.conjugate),
      stableSchur R μ := by
  let e : m.Partition ≃ m.Partition :=
    Function.Involutive.toPerm _root_.Nat.Partition.conjugate
      _root_.Nat.Partition.conjugate_conjugate
  have he (μ : m.Partition) : e μ = μ.conjugate :=
    congrFun (Function.Involutive.coe_toPerm _) μ
  rw [map_sum]
  refine Finset.sum_equiv e (fun μ => ?_) (fun μ _ => by simp [he])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, he,
    YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.transpose_transpose]

open scoped Classical in
/-- *The degreewise involution {name}`stableOmega` carries a vertical-strip sum of Schur functions
to the horizontal-strip sum over the conjugate shape.* -/
theorem stableOmega_sum_isVerticalStrip (ν : n.Partition) :
    stableOmega R m
      (∑ μ : m.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        stableSchur R μ) =
    ∑ μ : m.Partition with (ofPartition μ).InterlacedBy (ofPartition ν.conjugate),
      stableSchur R μ := by
  rw [← (stableOmega R m).eq_symm_apply, stableOmega_symm, stableOmega_sum_interlacedBy,
    _root_.Nat.Partition.conjugate_conjugate]

namespace SymmetricFunction

open scoped Classical in
/-- *In $`\Lambda_R`, the involution $`\omega` carries a horizontal-strip sum of Schur functions to
the vertical-strip sum over the conjugate shape.* -/
theorem omega_sum_interlacedBy (ν : n.Partition) :
    omega R
      (∑ μ : m.Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
        DirectSum.of _ m (stableSchur R μ)) =
    ∑ μ : m.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν.conjugate),
      DirectSum.of _ m (stableSchur R μ) := by
  simp_rw [← DirectSum.lof_eq_of R]
  rw [← map_sum, DirectSum.lof_eq_of, omega_of, stableOmega_sum_interlacedBy,
    ← DirectSum.lof_eq_of R, map_sum]

open scoped Classical in
/-- *In $`\Lambda_R`, the involution $`\omega` carries a vertical-strip sum of Schur functions to
the horizontal-strip sum over the conjugate shape.* -/
theorem omega_sum_isVerticalStrip (ν : n.Partition) :
    omega R
      (∑ μ : m.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        DirectSum.of _ m (stableSchur R μ)) =
    ∑ μ : m.Partition with (ofPartition μ).InterlacedBy (ofPartition ν.conjugate),
      DirectSum.of _ m (stableSchur R μ) := by
  rw [← (omega R).eq_symm_apply, omega_symm, omega_sum_interlacedBy,
    _root_.Nat.Partition.conjugate_conjugate]

end SymmetricFunction

end CommRing

end TauCeti
