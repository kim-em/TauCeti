/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Rational
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weil representation of a pair at rational points

Let $`\omega_{a,b}` be the Weil representation of $`G(s) \times G(s')` on the space of data of
$`\operatorname{Hom}(S, T)` ({name}`TauCeti.WeilData.pairWeilRep`), for hermitian spaces $`S`, $`T`
with adelic frames and automorphic characters $`a`, $`b` of $`U(1)`. Determinants of rational points
are principal ideles, so the character $`a(\det \gamma') b(\det \gamma)^{-1}` of the pair is trivial
at rational points $`\gamma \in \Gamma_S`, $`\gamma' \in \Gamma_T`, and
$`\omega_{a,b}(\gamma, \gamma')` is the Weil operator of $`x \mapsto \gamma' x \gamma^{-1}`. The
theta kernels of the pair use this in
{module -checked}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic`.

## Main results

* {forward}`TauCeti.WeilData.pairCharacter_eq_one_of_mem_rationalPoints`: the character of the pair
  is trivial on rational points.
* {forward}`TauCeti.WeilData.pairWeilRep_of_mem_rationalPoints`: $`\omega_{a,b}(\gamma, \gamma')` is
  the Weil operator of $`x \mapsto \gamma' x \gamma^{-1}`.
* {forward}`TauCeti.WeilData.pairWeilRep_mul_of_mem_rationalPoints`:
  $`\omega_{a,b}(\gamma g, \gamma' h)` is the Weil operator of $`x \mapsto \gamma' x \gamma^{-1}`
  after $`\omega_{a,b}(g, h)`.

## Attribution

Ported from the source's lemma on the Weil action of the pair for elements of the group Gamma in
[src/Lib/Weil/DualPair/WeilAction.lean][WeilAction] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean).

[WeilAction]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/WeilAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open NumberField TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The *character of the pair is trivial on rational points*:
$`a(\det \gamma') b(\det \gamma)^{-1} = 1` for $`\gamma \in \Gamma_S` and $`\gamma' \in \Gamma_T`.
-/
theorem pairCharacter_eq_one_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints) :
    pairCharacter s s' a b (γ, γ') = 1 := by
  rw [pairCharacter_apply,
    mem_normOneAutomorphicCharacters_iff.1 a.property _
      (adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints hγ'),
    mem_normOneAutomorphicCharacters_iff.1 b.property _
      (adelicUnitaryGroup.det_mem_principalSubgroup_of_mem_rationalPoints hγ), inv_one, mul_one]

/-- For rational points $`\gamma \in \Gamma_S` and $`\gamma' \in \Gamma_T`,
$`\omega_{a,b}(\gamma, \gamma')` is the Weil operator of $`x \mapsto \gamma' x \gamma^{-1}`. -/
theorem pairWeilRep_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (γ, γ') f =
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (γ, γ')) f := by
  rw [pairWeilRep_apply, pairCharacter_eq_one_of_mem_rationalPoints a b hγ hγ', Units.val_one,
    one_smul]

/-- For rational points $`\gamma \in \Gamma_S` and $`\gamma' \in \Gamma_T`,
$`\omega_{a,b}(\gamma g, \gamma' h)` is the Weil operator of $`x \mapsto \gamma' x \gamma^{-1}`
after $`\omega_{a,b}(g, h)`. -/
theorem pairWeilRep_mul_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ (γ * g, γ' * h) f =
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (γ, γ'))
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [← Prod.mk_mul_mk, map_mul, mul_apply_eq_comp,
    pairWeilRep_of_mem_rationalPoints W a b h₄ h₇ hγ hγ']

end WeilData

end TauCeti
