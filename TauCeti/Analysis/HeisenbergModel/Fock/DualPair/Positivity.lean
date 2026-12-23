/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Highest
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.HeisenbergModel.Fock.HarmonicCoefficient
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of the unitary pair actions at positive definite elements

For signs $`\varepsilon` on rows $`R` and $`\varepsilon'` on columns $`C`, the determinant-twisted
actions $`\pi(h) = \operatorname{pairWeil}(\varepsilon, \varepsilon', \gamma, \gamma', (h, 1))` of
$`U(\varepsilon)` and
$`\pi'(g) = \operatorname{pairWeil}(\varepsilon, \varepsilon', \gamma, \gamma', (1, g))` of
$`U(\varepsilon')` act on the Fock space of $`R \times C` matrices ({name}`TauCeti.Fock.pairWeil`).
At a positive definite $`h \in U(\varepsilon)` the determinant twist is trivial and $`x \mapsto h x`
is block diagonal for the columns, so the positivity of harmonic matrix coefficients
({name}`TauCeti.Fock.innerSL_polyVector_weilRep_polyVector_pos`) gives
$`\langle v_P, \pi(h) v_P\rangle > 0` for every $`P \ne 0` killed by
$`\partial_{(r,c)} \partial_{(r',c)}` whenever $`\varepsilon r \ne \varepsilon r'`, that is,
termwise harmonic for the rows ({name}`TauCeti.IsRowTermwiseHarmonic`). The same holds for $`\pi'`,
with rows and columns exchanged ({name}`TauCeti.IsColTermwiseHarmonic`).

## Main results

* {forward}`TauCeti.Fock.innerSL_polyVector_pairWeil_left_pos`: positivity for the row action
  $`\pi`.
* {forward}`TauCeti.Fock.innerSL_polyVector_pairWeil_right_pos`: positivity for the column action
  $`\pi'`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
[src/Lib/Weil/Fock/OscillatorPair.lean][OscillatorPair] (the source's positivity lemma for the
determinant-twisted Fock inner product and the inner-product positivity fields of the source's
determinant-twisted oscillator pair).

## References

* M. Kashiwara, M. Vergne, _On the Segal–Shale–Weil representations and harmonic polynomials_,
  Invent. Math. 44 (1978), 1–47.

[OscillatorPair]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Fock/OscillatorPair.lean
-/

public section

open Matrix MvPolynomial
open scoped Kronecker ComplexOrder

namespace TauCeti.Fock

open ReproducingModel

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ}

/-- Let $`h \in U(\varepsilon)` be positive definite and let $`P \ne 0` be a polynomial in the
entries of $`R \times C` matrices that is termwise harmonic for the rows:
$`\partial_{(r,c)} \partial_{(r',c)} P = 0` whenever $`\varepsilon r \ne \varepsilon r'`. Then the
coefficient $`\langle v_P, \pi(h) v_P\rangle` of the row action
$`\pi(h) = \operatorname{pairWeil}(\varepsilon, \varepsilon', \gamma, \gamma', (h, 1))` is a
positive real number. -/
theorem innerSL_polyVector_pairWeil_left_pos (γ γ' : ℤ) {h : unitaryGroup ε}
    (hh : ((h : GL R ℂ) : Matrix R R ℂ).PosDef) {P : MvPolynomial (R × C) ℂ} (hP_ne : P ≠ 0)
    (hP : IsRowTermwiseHarmonic ε P) :
    0 < innerSL (polyVector _ P) (pairWeil ε ε' γ γ' (h, 1) (polyVector _ P)) := by
  have h_char : (pairCharacter ε ε' γ γ' (h, 1) : ℂ) = 1 := by
    simp [pairCharacter_apply, det_eq_one_of_mem_unitaryGroupOf_of_posDef isUnit_signMatrix
      h.property hh]
  rw [pairWeil_apply, h_char, one_smul]
  -- The matrix of `x ↦ h x` is `h ⊗ 1`, block diagonal for the columns.
  refine innerSL_polyVector_weilRep_polyVector_pos _ (d := Prod.snd) ?_ (fun i j hij ↦ ?_) hP_ne
    fun i j hij h_sign ↦ ?_
  · simpa using hh.kronecker PosDef.one
  · simp [Ne.symm hij]
  · obtain ⟨r, c⟩ := i
    obtain ⟨r', c'⟩ := j
    obtain rfl : c = c' := hij
    exact isRowTermwiseHarmonic_iff.1 hP r r' (fun h ↦ h_sign (by simp [h])) c

/-- Let $`g \in U(\varepsilon')` be positive definite and let $`P \ne 0` be a polynomial in the
entries of $`R \times C` matrices that is termwise harmonic for the columns:
$`\partial_{(r,c)} \partial_{(r,c')} P = 0` whenever $`\varepsilon' c \ne \varepsilon' c'`. Then the
coefficient $`\langle v_P, \pi'(g) v_P\rangle` of the column action
$`\pi'(g) = \operatorname{pairWeil}(\varepsilon, \varepsilon', \gamma, \gamma', (1, g))` is a
positive real number. -/
theorem innerSL_polyVector_pairWeil_right_pos (γ γ' : ℤ) {g : unitaryGroup ε'}
    (hg : ((g : GL C ℂ) : Matrix C C ℂ).PosDef) {P : MvPolynomial (R × C) ℂ} (hP_ne : P ≠ 0)
    (hP : IsColTermwiseHarmonic ε' P) :
    0 < innerSL (polyVector _ P) (pairWeil ε ε' γ γ' (1, g) (polyVector _ P)) := by
  have h_char : (pairCharacter ε ε' γ γ' (1, g) : ℂ) = 1 := by
    simp [pairCharacter_apply, det_eq_one_of_mem_unitaryGroupOf_of_posDef isUnit_signMatrix
      g.property hg]
  rw [pairWeil_apply, h_char, one_smul]
  -- The matrix of `x ↦ x g⁻¹` is `1 ⊗ (g⁻¹)ᵀ`, block diagonal for the rows.
  refine innerSL_polyVector_weilRep_polyVector_pos _ (d := Prod.fst) ?_ (fun i j hij ↦ ?_) hP_ne
    fun i j hij h_sign ↦ ?_
  · simpa using PosDef.one.kronecker hg.inv.transpose
  · simp [hij]
  · obtain ⟨r, c⟩ := i
    obtain ⟨r', c'⟩ := j
    obtain rfl : r = r' := hij
    exact isColTermwiseHarmonic_iff.1 hP c c' (fun h ↦ h_sign (by simp [h])) r

end TauCeti.Fock
