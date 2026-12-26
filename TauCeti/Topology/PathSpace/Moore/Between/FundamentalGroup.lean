/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Between.Append
public import TauCeti.Topology.PathSpace.Moore.Comparison.FundamentalGroup
public import TauCeti.Topology.PathSpace.Moore.Comparison.Homotopic
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating Moore loops by a Moore path

For a Moore path $`\delta` from $`a` to $`b` and a Moore loop $`\lambda` at $`b`, the loop
$`\delta \star \lambda \star \delta^{-1}` at $`a` is obtained by letting $`\lambda` act on $`\delta`
from the right and then appending the reversal of $`\delta`: it is the inverse (symm) of
{name (full := TauCeti.MoorePathBetween.loopAppendHomotopyEquiv)}`MoorePathBetween.loopAppendHomotopyEquiv`
at $`\delta`, applied to {name (full := MulOpposite.op)}`op` $`\lambda` acting on $`\delta`, i.e.
$`\operatorname{op}(\lambda) \cdot \delta`. This is the conjugation by $`\delta` that carries loops
at $`b` to loops at $`a`, the change of basepoint of the fundamental group along $`\delta`. On
classes it is the inverse of Mathlib's change of basepoint
{name}`FundamentalGroup.fundamentalGroupMulEquivOfPath` along the reparametrization
$`\operatorname{toPath}(\delta)` of $`\delta` to the unit interval: changing the basepoint of the
class of $`\delta \star \lambda \star \delta^{-1}` along $`\operatorname{toPath}(\delta)` gives the
class of $`\lambda`
({forward (full := TauCeti.MoorePathBetween.fundamentalGroupMulEquivOfPath_fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul)}`fundamentalGroupMulEquivOfPath_fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul`
in the namespace {name}`TauCeti.MoorePathBetween`).

When $`\delta` is itself a loop at $`a`, read as a Moore path from $`a` to itself, its class in the
fundamental group is that of its image under the inverse of
{name}`TauCeti.MoorePathBetween.loopHomeomorph` at $`a`, and the class of
$`\delta \star \lambda \star \delta^{-1}` is the conjugate of the class of $`\lambda` by the class
of $`\delta`
({forward}`TauCeti.MoorePathBetween.fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul`), in
the multiplicative convention of {name}`TauCeti.MooreLoopSpace.fundamentalGroupHom`. So when that
class is central, for instance when the fundamental group is commutative, conjugating by $`\delta`
does not change the class of a loop.

## Main results

* {forward (full := TauCeti.MoorePathBetween.fundamentalGroupMulEquivOfPath_fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul)}`fundamentalGroupMulEquivOfPath_fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul`:
  for a Moore path $`\delta` from $`a` to $`b`, changing the basepoint of the class of
  $`\delta \star \lambda \star \delta^{-1}` along $`\operatorname{toPath}(\delta)` gives the class
  of $`\lambda`.
* {forward}`TauCeti.MoorePathBetween.fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul`: the
  class of $`\delta \star \lambda \star \delta^{-1}` is the conjugate of the class of $`\lambda` by
  the class of $`\delta`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.1, Proposition 1.5
  (the change-of-basepoint isomorphism $`\beta_h`).
-/

public section

open MulOpposite

namespace TauCeti.MoorePathBetween

variable {X : Type*} [TopologicalSpace X] {a b : X}

/-- *Conjugating by a Moore path is Mathlib's change of basepoint.* For a Moore path {lean}`δ` from
{lean}`a` to {lean}`b` and a Moore loop $`\lambda` at {lean}`b`, changing the basepoint of the class
of the loop $`\delta \star \lambda \star \delta^{-1}` at {lean}`a` along the reparametrization
{lean}`δ.toPath` of {lean}`δ`, by {name}`FundamentalGroup.fundamentalGroupMulEquivOfPath`, gives the
class of $`\lambda`. -/
theorem fundamentalGroupMulEquivOfPath_fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul
    (δ : MoorePathBetween X a b) (l : MooreLoopSpace X b) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath
        (MooreLoopSpace.fundamentalGroupHom a ((loopAppendHomotopyEquiv δ).symm (op l • δ))) =
      MooreLoopSpace.fundamentalGroupHom b l := by
  set L := (loopAppendHomotopyEquiv δ).symm (op l • δ)
  have hL : loopHomeomorph a L = (rightAct δ l).trans δ.symm := ext (by simp [L])
  -- Reparametrization commutes with concatenation and reversal up to homotopy.
  have h : L.toPath.Homotopic ((δ.toPath.trans l.toPath).trans δ.toPath.symm) := by
    rw [← toPath_loopHomeomorph, hL, ← toPath_symm]
    exact (homotopic_toPath_trans _ _).trans
      ((homotopic_toPath_rightAct δ l).hcomp (Path.Homotopic.refl _))
  rw [← MulEquiv.eq_symm_apply, MooreLoopSpace.fundamentalGroupHom_apply,
    MooreLoopSpace.fundamentalGroupHom_apply, map_inv, inv_inj,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply, Path.Homotopic.Quotient.eq.2 h]
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]

/-- *The class of $`\delta \star \lambda \star \delta^{-1}` is the conjugate of the class of
$`\lambda`* by the class of {lean}`δ`, for Moore loops {lean}`δ` and $`\lambda` at {lean}`a`, with
{lean}`δ` read as a Moore path from {lean}`a` to itself. -/
theorem fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul (δ : MoorePathBetween X a a)
    (l : MooreLoopSpace X a) :
    MooreLoopSpace.fundamentalGroupHom a ((loopAppendHomotopyEquiv δ).symm (op l • δ)) =
      MooreLoopSpace.fundamentalGroupHom a ((loopHomeomorph a).symm δ) *
        MooreLoopSpace.fundamentalGroupHom a l *
          (MooreLoopSpace.fundamentalGroupHom a ((loopHomeomorph a).symm δ))⁻¹ := by
  set g := MooreLoopSpace.fundamentalGroupHom a
  set D := (loopHomeomorph a).symm δ
  -- The loop `δ⁻¹`, obtained by appending the reversal of `δ` to the unit.
  set E := (loopAppendHomotopyEquiv δ).symm (loopHomeomorph a 1)
  have hDE : g D * g E = 1 := by
    -- `δ ⋆ δ⁻¹` is joined to the unit by retracting the suffix `δ⁻¹`.
    obtain ⟨H⟩ := (loopAppendHomotopyEquiv δ).left_inv
    have h : D * E = (loopAppendHomotopyEquiv δ).symm (loopAppendHomotopyEquiv δ 1) :=
      MooreLoopSpace.ext (by simp [D, E])
    rw [← map_mul, h, ← map_one g]
    exact MooreLoopSpace.fundamentalGroupHom_eq_iff_joined.mpr ⟨H.evalAt 1⟩
  have h : (loopAppendHomotopyEquiv δ).symm (op l • δ) = D * l * E :=
    MooreLoopSpace.ext (by simp [D, E, MoorePath.trans_assoc])
  rw [h, map_mul, map_mul, eq_inv_of_mul_eq_one_right hDE]

end TauCeti.MoorePathBetween
