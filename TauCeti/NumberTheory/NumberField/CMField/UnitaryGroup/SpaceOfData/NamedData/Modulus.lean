/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Residue
import scripts.DocRoles

set_option doc.verso true

/-!
# Data modulo an ideal

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`W`, $`\mathfrak{m}` a conjugation-free
modulus ({name}`TauCeti.GlobalNumberFields.Modulus.IsConjFree`) with support $`A` and residues
$`R_{\mathfrak{m}} = \hat{O} / \mathfrak{m} \hat{O}`, and $`\varepsilon` signs on a finite type
$`\iota`. A function $`\Psi` on $`R_{\mathfrak{m}}^{\iota}` lifts to a Schwartz–Bruhat function
$`\operatorname{lift}(\Psi)` above $`A` ({name}`TauCeti.integralBoxResidueLift`), which names an
operator $`\operatorname{lift}(\Psi) \cdot` on the space of data, linearly in $`\Psi`
({name}`TauCeti.WeilData.integralBoxResidueLiftRange`). For a vector $`v` of the Fock space of the
real coordinates, the *datum modulo $`\mathfrak{m}`* is
$`v \otimes (\operatorname{lift}(\Psi) \cdot \operatorname{vac})`, the real insertion
({name}`TauCeti.WeilData.realIntegrated`) of $`v` into $`\operatorname{lift}(\Psi)` applied to the
vacuum. It is complex bilinear in $`(\Psi, v)`, since the lift, the naming of operators and the real
insertion are linear.

## Main definitions

* {forward}`TauCeti.WeilData.modDatum`: the datum
  $`v \otimes (\operatorname{lift}(\Psi) \cdot \operatorname{vac})` modulo $`\mathfrak{m}`.

## Main results

* {forward}`TauCeti.WeilData.modDatum_def`: the datum modulo $`\mathfrak{m}` unfolded, and
  {forward}`TauCeti.WeilData.modDatum_eq_realIntegrated`: it is named by the lift of $`\Psi`.
* {forward}`TauCeti.WeilData.modDatum_add_left`, {forward}`TauCeti.WeilData.modDatum_smul_left`,
  {forward}`TauCeti.WeilData.modDatum_add_right`, {forward}`TauCeti.WeilData.modDatum_smul_right`:
  the datum modulo $`\mathfrak{m}` is complex bilinear in $`(\Psi, v)`.
* {forward}`TauCeti.WeilData.modDatum_zero_left`, {forward}`TauCeti.WeilData.modDatum_zero_right`:
  the datum modulo $`\mathfrak{m}` vanishes when $`\Psi` or $`v` does.

## Attribution

{forward}`TauCeti.WeilData.modDatum` is ported from [New.modDatum][Defs-280] in
[src/Lib/Weil/DualPair/Defs.lean][Defs] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the residues are taken in
$`\mathcal{O}_E / \mathfrak{m}` through a chosen reduction
$`\hat{O} \to \mathcal{O}_E / \mathfrak{m}`; here they are $`\hat{O} / \mathfrak{m} \hat{O}`, as in
{name}`TauCeti.integralBoxResidueLift`.

[Defs]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/Defs.lean
[Defs-280]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/Defs.lean#L280
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} [DecidableEq (InfinitePlace E)]
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- The *datum modulo {lean}`𝔪`* $`v \otimes (\operatorname{lift}(\Psi) \cdot \operatorname{vac})`
of a function {lean}`Ψ` of residues modulo $`\mathfrak{m} \hat{O}` and a vector {lean}`v` of the
Fock space of the real coordinates, for a conjugation-free modulus {lean}`𝔪` and signs {lean}`ε`:
the real insertion of {lean}`v` into the datum named by the lift of {lean}`Ψ` above the support of
{lean}`𝔪`, applied to the vacuum. -/
def modDatum (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) : W.spaceOfData ε :=
  W.realIntegrated ε v
    (W.schrodingerOp ε h𝔪.indicatorOne_support_mul_star_eq_zero
      (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
        𝔪.finitePart_ne_bot Ψ)
      (W.dataVacuum ε))

/-- The datum modulo {lean}`𝔪` is the real insertion of {lean}`v` into the lift of {lean}`Ψ` applied
to the vacuum, by definition. -/
theorem modDatum_def (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ v = W.realIntegrated ε v
      (W.schrodingerOp ε h𝔪.indicatorOne_support_mul_star_eq_zero
        (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
          𝔪.finitePart_ne_bot Ψ)
        (W.dataVacuum ε)) :=
  (rfl)

/-- The datum modulo {lean}`𝔪` is the real insertion of {lean}`v` into the datum named by the lift
of {lean}`Ψ`, a Schwartz–Bruhat function above the support of {lean}`𝔪`. -/
theorem modDatum_eq_realIntegrated
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ v = W.realIntegrated ε v
      (W.schrodingerOp ε h𝔪.indicatorOne_support_mul_star_eq_zero
        ⟨integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ,
          W.mem_range_schrodingerCombination h𝔪.indicatorOne_support_mul_star_eq_zero
            (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ)⟩
        (W.dataVacuum ε)) := by
  rw [modDatum_def]
  congr 3
  exact Subtype.ext (W.coe_integralBoxResidueLiftRange _ 𝔪.finitePart_ne_bot Ψ)

/-- The datum modulo {lean}`𝔪` is additive in the function of residues. -/
theorem modDatum_add_left (Ψ Ψ' : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 (Ψ + Ψ') v = W.modDatum h𝔪 Ψ v + W.modDatum h𝔪 Ψ' v := by
  -- `Ψ ↦ lift Ψ` is linear, and so are the naming of operators and the real insertion.
  simp only [modDatum_def, map_add, _root_.add_apply]

/-- The datum modulo {lean}`𝔪` is homogeneous in the function of residues. -/
theorem modDatum_smul_left (c : ℂ)
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 (c • Ψ) v = c • W.modDatum h𝔪 Ψ v := by
  -- `Ψ ↦ lift Ψ` is linear, and so are the naming of operators and the real insertion.
  simp only [modDatum_def, map_smul, _root_.smul_apply]

/-- The datum modulo {lean}`𝔪` is additive in the Fock vector. -/
theorem modDatum_add_right (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v v' : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ (v + v') = W.modDatum h𝔪 Ψ v + W.modDatum h𝔪 Ψ v' := by
  rw [modDatum_def, modDatum_def, modDatum_def, map_add, _root_.add_apply]

/-- The datum modulo {lean}`𝔪` is homogeneous in the Fock vector. -/
theorem modDatum_smul_right (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (c : ℂ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ (c • v) = c • W.modDatum h𝔪 Ψ v := by
  rw [modDatum_def, modDatum_def, map_smul, smul_apply]

/-- The datum modulo {lean}`𝔪` of the zero function of residues is zero. -/
@[simp]
theorem modDatum_zero_left (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 (0 : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) v =
      0 := by
  simpa using W.modDatum_smul_left h𝔪 0 0 v

/-- The datum modulo {lean}`𝔪` of the zero Fock vector is zero. -/
@[simp]
theorem modDatum_zero_right
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    W.modDatum (ε := ε) h𝔪 Ψ 0 = 0 := by
  simpa using W.modDatum_smul_right (ε := ε) h𝔪 Ψ 0 0

end TauCeti.WeilData
