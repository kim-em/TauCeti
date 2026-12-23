/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Descent
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Homeomorph.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Coarse quotients of conjugate Fuchsian groups

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`, $`g \in \operatorname{PSL}(2, \mathbb{R})`, and
let $`\Gamma' = g \Gamma g^{-1}`, written $`\operatorname{toConjAct}(g) \bullet \Gamma = \Gamma'`
(via {name}`ConjAct.toConjAct`). The biholomorphism $`z \mapsto g \cdot z` of the upper half-plane
carries $`\Gamma`-orbits onto $`\Gamma'`-orbits, so it descends to a homeomorphism
{forward}`Subgroup.quotientConjHomeomorph` of the coarse quotients
$`\Gamma \backslash \mathbb{H} \simeq_{t} \Gamma' \backslash \mathbb{H}`, sending the orbit of $`z`
to the orbit of $`g \cdot z`. For properly discontinuous (equivalently, discrete) groups it is
holomorphic, including at elliptic orbits, by holomorphic descent through the orbit projection
({name}`Subgroup.mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk`). Its inverse is
the same construction for $`g^{-1}` ({forward}`Subgroup.quotientConjHomeomorph_symm`), so it is
holomorphic in both directions. The construction is functorial: $`g = 1` gives the identity
({forward}`Subgroup.quotientConjHomeomorph_one`), and conjugating by $`g` and then by $`g'` is
conjugating by $`g' \cdot g` ({forward}`Subgroup.quotientConjHomeomorph_trans`).

The conjugate is passed as a subgroup $`\Gamma'` together with the equation
$`\operatorname{toConjAct}(g) \bullet \Gamma = \Gamma'` (via {name}`ConjAct.toConjAct`), so that the
inverse is again of this form and an element of the normalizer of $`\Gamma` acts on
$`\Gamma \backslash \mathbb{H}` itself.

## Main declarations

* {forward}`Subgroup.quotientConjHomeomorph`: the homeomorphism
  $`\Gamma \backslash \mathbb{H} \simeq_{t} \Gamma' \backslash \mathbb{H}`, with
  {forward}`Subgroup.quotientConjHomeomorph_mk`, {forward}`Subgroup.quotientConjHomeomorph_symm`,
  {forward}`Subgroup.quotientConjHomeomorph_one` and
  {forward}`Subgroup.quotientConjHomeomorph_trans`.
* {forward}`Subgroup.mdifferentiable_quotientConjHomeomorph` and
  {forward}`Subgroup.mdifferentiable_quotientConjHomeomorph_symm`: it and its inverse are
  holomorphic.

## References

* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §2.2.
-/

public noncomputable section

open MulAction UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Pointwise

namespace Subgroup

variable {Γ Γ' : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}

/-- *The coarse quotients of conjugate groups are homeomorphic.* If $`\Gamma' = g \Gamma g^{-1}`,
the translation $`z \mapsto g \cdot z` of the upper half-plane descends to a homeomorphism
$`\Gamma \backslash \mathbb{H} \simeq_{t} \Gamma' \backslash \mathbb{H}` sending the orbit of $`z`
to the orbit of $`g \cdot z`. -/
def quotientConjHomeomorph (h : ConjAct.toConjAct g • Γ = Γ') :
    orbitRel.Quotient Γ ℍ ≃ₜ orbitRel.Quotient Γ' ℍ :=
  Homeomorph.Quotient.congr (Homeomorph.smul g) fun z w ↦
    (TauCeti.MulAction.orbitRel_smul_smul_iff_of_conjAct_smul_eq h z w).symm

@[simp]
theorem quotientConjHomeomorph_mk (h : ConjAct.toConjAct g • Γ = Γ') (z : ℍ) :
    quotientConjHomeomorph h (Quotient.mk _ z) = Quotient.mk _ (g • z) :=
  (rfl)

/-- The inverse of the homeomorphism of coarse quotients induced by {lean}`g` is the one induced by
$`g^{-1}`. -/
@[simp]
theorem quotientConjHomeomorph_symm (h : ConjAct.toConjAct g • Γ = Γ') :
    (quotientConjHomeomorph h).symm =
      quotientConjHomeomorph (by rw [← h, map_inv, inv_smul_smul] :
        ConjAct.toConjAct g⁻¹ • Γ' = Γ) :=
  Homeomorph.ext fun p ↦ Quotient.inductionOn p fun _ ↦ (rfl)

/-- Conjugation by $`1` induces the identity of the coarse quotient. -/
@[simp]
theorem quotientConjHomeomorph_one (h : ConjAct.toConjAct (1 : PSL(2, ℝ)) • Γ = Γ) :
    quotientConjHomeomorph h = Homeomorph.refl _ :=
  Homeomorph.ext fun p ↦ Quotient.inductionOn p fun z ↦ by
    rw [quotientConjHomeomorph_mk, one_smul, Homeomorph.refl_apply, id]

/-- Conjugating by {lean}`g` and then by {lean}`g'` induces the same homeomorphism of coarse
quotients as conjugating by $`g' \cdot g`. -/
@[simp]
theorem quotientConjHomeomorph_trans {Γ'' : Subgroup PSL(2, ℝ)} {g' : PSL(2, ℝ)}
    (h : ConjAct.toConjAct g • Γ = Γ') (h' : ConjAct.toConjAct g' • Γ' = Γ'') :
    (quotientConjHomeomorph h).trans (quotientConjHomeomorph h') =
      quotientConjHomeomorph (by rw [map_mul, mul_smul, h, h'] :
        ConjAct.toConjAct (g' * g) • Γ = Γ'') :=
  Homeomorph.ext fun p ↦ Quotient.inductionOn p fun z ↦ by
    rw [Homeomorph.trans_apply, quotientConjHomeomorph_mk, quotientConjHomeomorph_mk,
      quotientConjHomeomorph_mk, mul_smul]

/-- *The homeomorphism of coarse quotients induced by conjugation is holomorphic*, also at the
elliptic orbits: its pullback to the upper half-plane is the orbit projection of {lean}`Γ'` composed
with the biholomorphism $`z \mapsto g \cdot z`. Proper discontinuity of {lean}`Γ'` follows from that
of {lean}`Γ`. -/
theorem mdifferentiable_quotientConjHomeomorph [ProperlyDiscontinuousSMul Γ ℍ]
    (h : ConjAct.toConjAct g • Γ = Γ') :
    letI := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ) h
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (quotientConjHomeomorph h) := fun p ↦ by
  have := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ) h
  induction p using Quotient.inductionOn with | h z => ?_
  refine mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk
    (.of_forall fun w ↦ ?_)
  have hcomp : quotientConjHomeomorph h ∘ Quotient.mk _ = Quotient.mk (orbitRel Γ' ℍ) ∘ (g • ·) :=
    funext (quotientConjHomeomorph_mk h)
  rw [hcomp]
  exact (mdifferentiable_quotientMk Γ' _).comp w
    ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ∞) (M := ℍ) g).mdifferentiable (by simp) w)

/-- *The inverse of the homeomorphism of coarse quotients induced by conjugation is holomorphic*: it
is the homeomorphism induced by $`g^{-1}` ({name}`Subgroup.quotientConjHomeomorph_symm`).
-/
theorem mdifferentiable_quotientConjHomeomorph_symm [ProperlyDiscontinuousSMul Γ ℍ]
    (h : ConjAct.toConjAct g • Γ = Γ') :
    letI := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ) h
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (quotientConjHomeomorph h).symm := by
  have := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ) h
  rw [quotientConjHomeomorph_symm]
  exact mdifferentiable_quotientConjHomeomorph _

end Subgroup
