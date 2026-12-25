/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RationalInvariance
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Rational
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational points and the theta kernel of a pair

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`W`, containing a primitive fourth and
a primitive seventh root of unity, $`S`, $`T` hermitian spaces with adelic frames of signs $`s`,
$`s'`, $`a`, $`b` automorphic characters of $`U(1)`, and $`\omega_{a,b}` the Weil representation of
$`G(s) \times G(s')` on the space of data of $`\operatorname{Hom}(S, T)`
({name}`TauCeti.WeilData.pairWeilRep`). Let $`\theta` be a bounded form on the space of data
invariant under the rational vectors of $`\operatorname{Hom}(S, T)`, for instance a theta functional
of $`\operatorname{Hom}(S, T)`.

For rational points $`\gamma \in \Gamma_S` and $`\gamma' \in \Gamma_T`,
$`\omega_{a,b}(\gamma, \gamma')` is the Weil operator of $`x \mapsto \gamma' x \gamma^{-1}`
({name}`TauCeti.WeilData.pairWeilRep_of_mem_rationalPoints`), and $`x \mapsto \gamma' x \gamma^{-1}`
is a rational point of $`\operatorname{Hom}(S, T)`. As $`\theta` is invariant under the rational
points of $`\operatorname{Hom}(S, T)`
({name}`TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_of_mem_rationalPoints`), this
gives

* $`\theta(\omega_{a,b}(\gamma g, \gamma' h) f) = \theta(\omega_{a,b}(g, h) f)`, so
  $`(\omega_{a,b}, \theta)` is a theta kernel of $`S` and $`T`
  ({name}`TauCeti.FramedHermitianSpace.ThetaKernel`);
* rational points act on the function $`x \mapsto \theta(\varrho(x) f)` attached to $`f` by
  substitution:
  $`\theta(\varrho(x) \omega_{a,b}(\gamma, \gamma') f) = \theta(\varrho(\gamma'^{-1} x \gamma) f)`.

## Main definitions

* {forward}`TauCeti.WeilData.pairThetaKernel`: the theta kernel $`(\omega_{a,b}, \theta)` of $`S`
  and $`T`.

## Main results

* {forward}`TauCeti.WeilData.apply_pairWeilRep_mul_of_mem_rationalPoints`:
  $`\theta(\omega_{a,b}(\gamma g, \gamma' h) f) = \theta(\omega_{a,b}(g, h) f)`.
* {forward}`TauCeti.WeilData.apply_dataHeisenbergRep_pairWeilRep_of_mem_rationalPoints`:
  $`\theta(\varrho(x) \omega_{a,b}(\gamma, \gamma') f) = \theta(\varrho(\gamma'^{-1} x \gamma) f)`.
* {forward}`TauCeti.WeilData.pairThetaKernel_omega`,
  {forward}`TauCeti.WeilData.pairThetaKernel_theta`: the representation and the form of
  {forward (full := TauCeti.WeilData.pairThetaKernel)}`pairThetaKernel`.

## Attribution

Ported from the source's theta-kernel definition New.pairThetaKer in
[src/Lib/Weil/DualPair/WeilAction.lean][WeilAction] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There $`\theta` is the theta functional of
$`\operatorname{Hom}(S, T)`; here it is any bounded form invariant under the rational vectors.

[WeilAction]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/WeilAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

variable {a b h₄ h₇} {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)

include hθ in
/-- *Rational points fix the theta kernel*: for a bounded form {lean}`θ` invariant under the
rational vectors of $`\operatorname{Hom}(S, T)` and rational points $`\gamma \in \Gamma_S`,
$`\gamma' \in \Gamma_T`,
$`\theta(\omega_{a,b}(\gamma g, \gamma' h) f) = \theta(\omega_{a,b}(g, h) f)`. -/
theorem apply_pairWeilRep_mul_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    θ (W.pairWeilRep s s' a b h₄ h₇ (γ * g, γ' * h) f) =
      θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  rw [pairWeilRep_mul_of_mem_rationalPoints W a b h₄ h₇ hγ hγ',
    hθ.apply_dataWeilRep_of_mem_rationalPoints W h₄ h₇
      (FramedHermitianSpace.onHom_mem_rationalPoints_hom S T hγ hγ')]

include hθ in
/-- *Rational points act by substitution*: for a bounded form {lean}`θ` invariant under the rational
vectors of $`\operatorname{Hom}(S, T)` and rational points $`\gamma \in \Gamma_S`,
$`\gamma' \in \Gamma_T`, the function $`x \mapsto \theta(\varrho(x) f)` attached to a datum
{lean}`f` satisfies
$`\theta(\varrho(x) \omega_{a,b}(\gamma, \gamma') f) = \theta(\varrho(\gamma'^{-1} x \gamma) f)`,
where $`\gamma'^{-1} x \gamma` is the action of $`(\gamma, \gamma')^{-1}` on
$`\operatorname{Hom}(S, T)`. -/
theorem apply_dataHeisenbergRep_pairWeilRep_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    {γ' : adelicUnitaryGroup E s'} (hγ : γ ∈ S.rationalPoints) (hγ' : γ' ∈ T.rationalPoints)
    (x : (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) (f : W.spaceOfData (pairSigns s' s)) :
    θ (W.dataHeisenbergRep (pairSigns s' s) x (W.pairWeilRep s s' a b h₄ h₇ (γ, γ') f)) =
      θ (W.dataHeisenbergRep (pairSigns s' s)
        ((adelicUnitaryGroup.onHom E s s' (γ, γ'))⁻¹ • x) f) := by
  rw [pairWeilRep_of_mem_rationalPoints W a b h₄ h₇ hγ hγ',
    hθ.apply_dataHeisenbergRep_dataWeilRep_of_mem_rationalPoints W h₄ h₇
      (FramedHermitianSpace.onHom_mem_rationalPoints_hom S T hγ hγ')]

variable (a b h₄ h₇)

/-- The *theta kernel of the pair* $`(\omega_{a,b}, \theta)` of {lean}`S` and {lean}`T`, for a
bounded form {lean}`θ` on the space of data invariant under the rational vectors of
$`\operatorname{Hom}(S, T)`, for instance a theta functional of $`\operatorname{Hom}(S, T)`. -/
def pairThetaKernel : FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns s' s)) where
  ω := W.pairWeilRep s s' a b h₄ h₇
  θ := θ
  theta_rationalPoints_mul _ hγ _ hγ' g h f :=
    W.apply_pairWeilRep_mul_of_mem_rationalPoints hθ hγ hγ' g h f

/-- The representation of the theta kernel of the pair is $`\omega_{a,b}`. -/
@[simp]
theorem pairThetaKernel_omega : (W.pairThetaKernel a b h₄ h₇ hθ).ω = W.pairWeilRep s s' a b h₄ h₇ :=
  (rfl)

/-- The linear form of the theta kernel of the pair is {lean}`θ`. -/
@[simp]
theorem pairThetaKernel_theta : (W.pairThetaKernel a b h₄ h₇ hθ).θ = θ :=
  (rfl)

end WeilData

end TauCeti
