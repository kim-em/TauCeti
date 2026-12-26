/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Adams
public import TauCeti.RingTheory.LambdaRing.Gamma.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The zeroth γ-graded quotient of an augmentation

Let $`\varepsilon : R \to H` be a morphism of pre-λ structures, thought of as an augmentation, and
let $`F^n` be the γ-filtration of its kernel ({name}`TauCeti.PreLambdaStructure.gammaFiltration`).
The kernel of a morphism is a λ-ideal, so $`F^1 = \ker \varepsilon`
({name}`TauCeti.PreLambdaStructure.gammaFiltration_one`). When $`\varepsilon` is surjective, the
zeroth γ-graded quotient $`gr^0 = F^0 / F^1 = R / F^1` is therefore $`H`, and a section $`\sigma` of
$`\varepsilon`, for instance a λ-section, gives the inverse $`h \mapsto \sigma(h) \bmod F^1`.

The Adams operations act on $`gr^0` through $`H`, since
$`\varepsilon(\psi^k(x)) = \psi^k(\varepsilon(x))`. When $`\psi^k` is the identity of $`H`, as it is
for the binomial structure and $`k \ge 1`, this says that $`\psi^k x \equiv x` modulo $`F^1`:
$`\psi^k` acts on $`gr^0` with weight zero.

## Main definitions

* {forward}`TauCeti.PreLambdaHom.quotientGammaFiltrationOneEquiv`: for a surjective morphism
  $`\varepsilon : R \to H`, the ring isomorphism $`R / F^1 \simeq_{+*} H` induced by $`\varepsilon`.

## Main results

* {forward}`TauCeti.PreLambdaHom.quotientGammaFiltrationOneEquiv_symm_apply`: a section $`\sigma` of
  $`\varepsilon` gives the inverse isomorphism, $`h \mapsto \sigma(h) \bmod F^1`.
* {forward}`TauCeti.PreLambdaHom.adams_sub_mem_gammaFiltration_one`: if $`\psi^k` is the identity of
  $`H`, then $`\psi^k x - x \in F^1` for every $`x`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, §4, the
  γ-filtration of an augmented λ-ring.
-/

public section

namespace TauCeti

namespace PreLambdaHom

variable {R H : Type*} [CommRing R] [CommRing H] {Λ : PreLambdaStructure R}
  {Λ' : PreLambdaStructure H} (ε : PreLambdaHom Λ Λ')

/-- *The zeroth γ-graded quotient of an augmentation.* For a surjective morphism of pre-λ structures
$`\varepsilon : R \to H`, the quotient $`gr^0 = R / F^1` by the first step of the γ-filtration of
$`\ker \varepsilon` is {lean}`H`, since $`F^1 = \ker \varepsilon`. -/
noncomputable def quotientGammaFiltrationOneEquiv (hε : Function.Surjective ε) :
    R ⧸ Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) 1 ≃+* H :=
  (Ideal.quotEquivOfEq (Λ.gammaFiltration_one ε.isLambdaIdeal_ker)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (ε : R →+* H)) (by simpa using hε))

@[simp]
theorem quotientGammaFiltrationOneEquiv_mk (hε : Function.Surjective ε) (x : R) :
    ε.quotientGammaFiltrationOneEquiv hε (Ideal.Quotient.mk _ x) = ε x := by
  simp [quotientGammaFiltrationOneEquiv]

/-- A section {lean}`σ` of {lean}`ε`, for instance a λ-section, gives the inverse of
{name}`TauCeti.PreLambdaHom.quotientGammaFiltrationOneEquiv`: $`h \mapsto \sigma(h) \bmod F^1`. -/
theorem quotientGammaFiltrationOneEquiv_symm_apply (hε : Function.Surjective ε) {σ : H → R}
    (hσ : Function.RightInverse σ ε) (h : H) :
    (ε.quotientGammaFiltrationOneEquiv hε).symm h = Ideal.Quotient.mk _ (σ h) :=
  (RingEquiv.symm_apply_eq _).2 (by rw [quotientGammaFiltrationOneEquiv_mk, hσ h])

/-- *$`\psi^k` acts on $`gr^0` with weight zero.* If the Adams operation $`\psi^k` is the identity
of {lean}`H`, as it is for the binomial structure and $`k \ge 1`, then $`\psi^k x \equiv x` modulo
$`F^1`. -/
theorem adams_sub_mem_gammaFiltration_one {k : ℕ} (hψ : ∀ h, Λ'.adams k h = h) (x : R) :
    Λ.adams k x - x ∈ Λ.gammaFiltration (RingHom.ker (ε : R →+* H)) 1 := by
  rw [Λ.gammaFiltration_one ε.isLambdaIdeal_ker, RingHom.mem_ker, RingHom.coe_coe, map_sub,
    ε.map_adams, hψ, sub_self]

end PreLambdaHom

end TauCeti
