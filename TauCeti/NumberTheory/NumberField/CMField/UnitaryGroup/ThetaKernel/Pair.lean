/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta kernel of a pair of unitary groups, and kernels modulo an ideal

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`W`, containing a primitive fourth and
a primitive seventh root of unity, $`s`, $`s'` sign vectors on $`n`, $`n'`, $`a`, $`b` automorphic
characters of $`U(1)`, and $`\omega_{a,b}` the Weil representation of $`G(s) \times G(s')` on the
space of data of the signs $`(i, j) \mapsto s'_i s_j` ({name}`TauCeti.WeilData.pairWeilRep`). For a
linear form $`\theta` on the space of data, the *theta kernel* is
$`\theta_{a,b}(f; g, h) = \theta(\omega_{a,b}(g, h) f)`.

The linear form $`\theta` is a parameter. In use it is a theta functional of the space of maps
$`\operatorname{Hom}(S, T)` ({name}`TauCeti.FramedHermitianSpace.hom`), that is, a form satisfying
{name (scope := "TauCeti.Analysis.HeisenbergModel.ThetaFunctional")}`TauCeti.ReproducingModel.IsThetaFunctional`
for the rational vectors of $`\operatorname{Hom}(S, T)` and a measure $`\nu`; that hypothesis
determines $`\theta` up to a scalar of modulus one, and none of the laws proved here depends on it.
The space of data and $`\omega` depend only on the signs, so $`S` and $`T` enter only through
$`\theta`.

For a conjugation-free modulus $`\mathfrak{m}`
({name}`TauCeti.GlobalNumberFields.Modulus.IsConjFree`), a function $`\Psi` of residues modulo
$`\mathfrak{m} \hat{O}` on $`n' \times n` and a polynomial $`P` in the real coordinates, the *kernel
modulo $`\mathfrak{m}`* is
$`\theta_{a,b}(v_P \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}); g, h)`, the theta
kernel of the datum modulo $`\mathfrak{m}` ({name}`TauCeti.WeilData.modDatum`) of $`\Psi` and the
Fock vector $`v_P` of $`P`. The theta kernel is complex linear in the datum, so the kernel modulo
$`\mathfrak{m}` is complex bilinear in $`(\Psi, P)`.

## Main definitions

* {forward}`TauCeti.WeilData.pairTheta`: the theta kernel $`\theta_{a,b}(f; g, h)`.
* {forward}`TauCeti.WeilData.modKernel`: the kernel modulo $`\mathfrak{m}` of the pair.

## Main results

* {forward}`TauCeti.WeilData.pairTheta_mul`, {forward}`TauCeti.WeilData.continuous_pairTheta`:
  $`\theta_{a,b}(f; p q) = \theta_{a,b}(\omega_{a,b}(q) f; p)`, and the kernel is jointly continuous
  in the datum and the point.
* {forward}`TauCeti.WeilData.pairTheta_zero`, {forward}`TauCeti.WeilData.pairTheta_add`,
  {forward}`TauCeti.WeilData.pairTheta_smul`: the theta kernel is complex linear in the datum.
* {forward}`TauCeti.WeilData.modKernel_mul`, {forward}`TauCeti.WeilData.continuous_modKernel`: the
  same laws for the kernel modulo $`\mathfrak{m}`.
* {forward}`TauCeti.WeilData.modKernel_zero_left`, {forward}`TauCeti.WeilData.modKernel_add_left`,
  {forward}`TauCeti.WeilData.modKernel_smul_left`, {forward}`TauCeti.WeilData.modKernel_zero_right`,
  {forward}`TauCeti.WeilData.modKernel_add_right`, {forward}`TauCeti.WeilData.modKernel_smul_right`:
  the kernel modulo $`\mathfrak{m}` is complex bilinear in $`(\Psi, P)`.
* {forward}`TauCeti.WeilData.pairTheta_twist`, {forward}`TauCeti.WeilData.modKernel_twist`: twisting
  the characters $`a`, $`b` by $`\mu`, $`\mu'` multiplies the kernels by
  $`\mu(\det h) \mu'(\det g)^{-1}`.

## Attribution

Ported from the source's definition of the theta kernel and the source's definition of the kernel
modulo $`\mathfrak{m}` in
[src/Lib/Weil/DualPair/Defs.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/DualPair/Defs.lean),
and from the source's translation law of the theta kernel and the source's continuity lemma for the
theta kernel in
[src/Lib/Weil/DualPair/WeilAction.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/DualPair/WeilAction.lean),
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There $`\theta` is the theta functional of
$`\operatorname{Hom}(S, T)` fixed by the space; here it is a parameter. The datum modulo
$`\mathfrak{m}` is ported in
{module}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus`.
{forward (full := TauCeti.WeilData.pairTheta_twist)}`pairTheta_twist` and
{forward (full := TauCeti.WeilData.modKernel_twist)}`modKernel_twist` are adapted from the source's
twisting lemma for the theta kernel and the source's twisting lemma for the kernel modulo
$`\mathfrak{m}` in
[grh/src/Lib/Weil/DualPair/KernelLaws.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/KernelLaws.lean)
of grh-lean (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC).

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The *theta kernel* $`\theta_{a,b}(f; g, h) = \theta(\omega_{a,b}(g, h) f)` of a datum {lean}`f`
and a linear form {lean}`θ`. In use {lean}`θ` is a theta functional of the space of maps
$`\operatorname{Hom}(S, T)` (see the module docstring); its normalisation is not needed here. -/
def pairTheta (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') : ℂ :=
  θ (W.pairWeilRep s s' a b h₄ h₇ p f)

variable (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- The theta kernel is {lean}`θ` of the translated datum,
$`\theta_{a,b}(f; p) = \theta(\omega_{a,b}(p) f)`, by definition. -/
theorem pairTheta_apply (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ f p = θ (W.pairWeilRep s s' a b h₄ h₇ p f) :=
  (rfl)

/-- The theta kernel of the zero datum is zero. -/
@[simp]
theorem pairTheta_zero (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ 0 p = 0 := by
  rw [pairTheta_apply, map_zero, map_zero]

/-- The theta kernel is additive in the datum. -/
theorem pairTheta_add (f f' : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ (f + f') p =
      W.pairTheta a b h₄ h₇ θ f p + W.pairTheta a b h₄ h₇ θ f' p := by
  rw [pairTheta_apply, pairTheta_apply, pairTheta_apply, map_add, map_add]

/-- The theta kernel is homogeneous in the datum. -/
theorem pairTheta_smul (c : ℂ) (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ (c • f) p = c * W.pairTheta a b h₄ h₇ θ f p := by
  rw [pairTheta_apply, pairTheta_apply, map_smul, map_smul, smul_eq_mul]

/-- *Translation law of the theta kernel*:
$`\theta_{a,b}(f; p q) = \theta_{a,b}(\omega_{a,b}(q) f; p)`. -/
theorem pairTheta_mul (f : W.spaceOfData (pairSigns s' s))
    (p q : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ f (p * q) =
      W.pairTheta a b h₄ h₇ θ (W.pairWeilRep s s' a b h₄ h₇ q f) p := by
  rw [pairTheta_apply, pairTheta_apply, map_mul, mul_apply_eq_comp]

/-- *Twisting the characters*:
$`\theta_{a \mu, b \mu'}(f; g, h) = \mu(\det h) \mu'(\det g)^{-1} \theta_{a,b}(f; g, h)` for
automorphic characters {lean}`μ`, $`\mu'` of $`U(1)`. -/
theorem pairTheta_twist (μ μ' : normOneAutomorphicCharacters E)
    (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta (a * μ) (b * μ') h₄ h₇ θ f p =
      (pairCharacter s s' μ μ' p : ℂ) * W.pairTheta a b h₄ h₇ θ f p := by
  rw [pairTheta_apply, pairTheta_apply, pairWeilRep_twist, map_smul, smul_eq_mul]

/-- *The theta kernel is jointly continuous* in the datum and the point. -/
@[fun_prop]
theorem continuous_pairTheta :
    Continuous fun q : W.spaceOfData (pairSigns s' s) ×
        (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ↦ W.pairTheta a b h₄ h₇ θ q.1 q.2 :=
  θ.continuous.comp ((W.pairWeilRep s s' a b h₄ h₇).continuous_action.comp continuous_swap)

variable [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- The *kernel modulo {lean}`𝔪`*
$`\theta_{a,b}(v_P \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}); g, h)` of a function
{lean}`Ψ` of residues modulo $`\mathfrak{m} \hat{O}` and a polynomial {lean}`P` in the real
coordinates, $`v_P` being the Fock vector of {lean}`P`. -/
def modKernel (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') : ℂ :=
  W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P)) p

variable (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
  (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)

/-- The kernel modulo {lean}`𝔪` is the theta kernel of the datum modulo {lean}`𝔪` of {lean}`Ψ` and
$`v_P`, by definition. -/
theorem modKernel_apply (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p =
      W.pairTheta a b h₄ h₇ θ (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P)) p :=
  (rfl)

/-- *Translation law of the kernel modulo {lean}`𝔪`*:
$`\theta_{a,b}(v_P \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac}); p q) = \theta_{a,b}(\omega_{a,b}(q) (v_P \otimes (\operatorname{lift} \Psi \cdot \operatorname{vac})); p)`.
-/
theorem modKernel_mul (p q : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (p * q) =
      W.pairTheta a b h₄ h₇ θ
        (W.pairWeilRep s s' a b h₄ h₇ q
          (W.modDatum (ε := pairSigns s' s) h𝔪 Ψ (Fock.polyVector _ P))) p :=
  W.pairTheta_mul a b h₄ h₇ θ _ p q

/-- The kernel modulo {lean}`𝔪` is additive in the function of residues. -/
theorem modKernel_add_left
    (Ψ' : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (Ψ + Ψ') P p =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p + W.modKernel a b h₄ h₇ θ h𝔪 Ψ' P p := by
  rw [modKernel_apply, modKernel_apply, modKernel_apply, modDatum_add_left, pairTheta_add]

/-- The kernel modulo {lean}`𝔪` is homogeneous in the function of residues. -/
theorem modKernel_smul_left (c : ℂ) (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 (c • Ψ) P p = c * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p := by
  rw [modKernel_apply, modKernel_apply, modDatum_smul_left, pairTheta_smul]

/-- The kernel modulo {lean}`𝔪` is additive in the polynomial. -/
theorem modKernel_add_right (P' : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ (P + P') p =
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p + W.modKernel a b h₄ h₇ θ h𝔪 Ψ P' p := by
  rw [modKernel_apply, modKernel_apply, modKernel_apply, map_add, modDatum_add_right,
    pairTheta_add]

/-- The kernel modulo {lean}`𝔪` is homogeneous in the polynomial. -/
theorem modKernel_smul_right (c : ℂ) (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ (c • P) p = c * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p := by
  rw [modKernel_apply, modKernel_apply, map_smul, modDatum_smul_right, pairTheta_smul]

/-- The kernel modulo {lean}`𝔪` of the zero function of residues is zero. -/
@[simp]
theorem modKernel_zero_left (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 0 P p = 0 := by
  rw [modKernel_apply, modDatum_zero_left, pairTheta_zero]

/-- The kernel modulo {lean}`𝔪` of the zero polynomial is zero. -/
@[simp]
theorem modKernel_zero_right (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ h𝔪 Ψ 0 p = 0 := by
  rw [modKernel_apply, map_zero, modDatum_zero_right, pairTheta_zero]

/-- *Twisting the characters of the kernel modulo {lean}`𝔪`*:
$`\theta^{\mathfrak{m}}_{a \mu, b \mu'}[\Psi, P](g, h) = \mu(\det h) \mu'(\det g)^{-1} \theta^{\mathfrak{m}}_{a,b}[\Psi, P](g, h)`
for automorphic characters {lean}`μ`, $`\mu'` of $`U(1)`. -/
theorem modKernel_twist (μ μ' : normOneAutomorphicCharacters E)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel (a * μ) (b * μ') h₄ h₇ θ h𝔪 Ψ P p =
      (pairCharacter s s' μ μ' p : ℂ) * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P p := by
  rw [modKernel_apply, modKernel_apply, pairTheta_twist]

/-- *The kernel modulo {lean}`𝔪` is continuous* on $`G(s) \times G(s')`. -/
@[fun_prop]
theorem continuous_modKernel : Continuous (W.modKernel a b h₄ h₇ θ h𝔪 Ψ P) :=
  (W.continuous_pairTheta a b h₄ h₇ θ).comp (continuous_const.prodMk continuous_id)

end WeilData

end TauCeti
