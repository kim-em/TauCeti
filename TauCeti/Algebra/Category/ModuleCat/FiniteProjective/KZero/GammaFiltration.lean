/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Lambda
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.LocallyConstantRank
public import TauCeti.RingTheory.LambdaRing.Gamma.ZerothQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The γ-filtration of projective $`K_0`

Let $`R` be a commutative ring, $`K_0(R)` the split Grothendieck ring of finitely generated
projective $`R`-modules with its exterior pre-λ structure, and $`H(R)` the ring of locally constant
integer functions on $`\operatorname{Spec} R` with the pointwise binomial structure. The rank
$`K_0(R) \to H(R)` is a morphism of pre-λ structures
({name}`TauCeti.FiniteProjectiveModules.rankLambdaHom`), the rank augmentation, and the rank section
is a λ-section of it ({name}`TauCeti.FiniteProjectiveModules.rankSectionLambdaHom`). Its kernel is
reduced $`K_0`, which is therefore a λ-ideal. This file is about the γ-filtration $`F^n` of reduced
$`K_0`:

* $`F^1` is reduced $`K_0`, so the zeroth γ-graded quotient $`gr^0 = K_0(R) / F^1` is $`H(R)`, by
  the isomorphism induced by the rank, whose inverse is induced by the rank section;
* $`\psi^k`, $`k \ge 1`, acts on $`gr^0` as the identity, because it is the identity of the
  pointwise binomial structure;
* if $`R` is semilocal, for instance a field or a local ring, then reduced $`K_0` vanishes, and with
  it every $`F^n` with $`n \ge 1`.

## Main definitions

* {forward}`TauCeti.FiniteProjectiveModules.quotientGammaFiltrationOneEquiv`: the ring isomorphism
  $`\operatorname{gr}^0 = K_0(R) / F^1 \simeq_{+*} H(R)` induced by the rank.

## Main results

* {forward}`TauCeti.FiniteProjectiveModules.isLambdaIdeal_reducedK0`: reduced $`K_0` is a λ-ideal.
* {forward}`TauCeti.FiniteProjectiveModules.gammaFiltration_reducedK0_one`: $`F^1` is reduced
  $`K_0`.
* {forward}`TauCeti.FiniteProjectiveModules.adams_sub_mem_reducedK0`: $`\psi^k x - x` has rank zero
  for $`k \ge 1`.
* {forward}`TauCeti.FiniteProjectiveModules.gammaFiltration_reducedK0_eq_bot`: for a semilocal ring,
  $`F^n = 0` for every $`n \ge 1`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, §2 (the rank
  and reduced $`K_0`) and §4 (the γ-filtration of an augmented λ-ring).
-/

public section

universe u

namespace TauCeti.FiniteProjectiveModules

variable (R : Type u) [CommRing R]

/-- Reduced $`K_0` is the kernel of the rank augmentation. -/
@[simp]
theorem ker_rankLambdaHom :
    RingHom.ker (rankLambdaHom R : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+*
      LocallyConstant (PrimeSpectrum R) ℤ) = reducedK0 R :=
  Ideal.ext fun _ ↦ by
    rw [RingHom.mem_ker, RingHom.coe_coe, coe_rankLambdaHom, mem_reducedK0_iff]

/-- Reduced $`K_0` is a λ-ideal of the exterior structure. -/
theorem isLambdaIdeal_reducedK0 : (exteriorLambda R).IsLambdaIdeal (reducedK0 R) :=
  ker_rankLambdaHom R ▸ (rankLambdaHom R).isLambdaIdeal_ker

/-- *The first step of the γ-filtration of projective $`K_0` is reduced $`K_0`.* -/
@[simp]
theorem gammaFiltration_reducedK0_one :
    (exteriorLambda R).gammaFiltration (reducedK0 R) 1 = reducedK0 R :=
  (exteriorLambda R).gammaFiltration_one (isLambdaIdeal_reducedK0 R)

/-- *$`gr^0 = H(R)`.* The rank induces a ring isomorphism from the zeroth γ-graded quotient
$`K_0(R) / F^1` of projective $`K_0` to the locally constant integer functions on
$`\operatorname{Spec} R`. -/
noncomputable def quotientGammaFiltrationOneEquiv :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ⧸
        (exteriorLambda R).gammaFiltration (reducedK0 R) 1 ≃+*
      LocallyConstant (PrimeSpectrum R) ℤ :=
  (Ideal.quotEquivOfEq (by rw [ker_rankLambdaHom])).trans
    ((rankLambdaHom R).quotientGammaFiltrationOneEquiv (by simpa using rank_surjective R))

@[simp]
theorem quotientGammaFiltrationOneEquiv_mk
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    quotientGammaFiltrationOneEquiv R (Ideal.Quotient.mk _ x) = rank R x := by
  simp [quotientGammaFiltrationOneEquiv]

/-- The inverse of $`gr^0 \simeq H(R)` is induced by the rank section. -/
@[simp]
theorem quotientGammaFiltrationOneEquiv_symm_apply (f : LocallyConstant (PrimeSpectrum R) ℤ) :
    (quotientGammaFiltrationOneEquiv R).symm f = Ideal.Quotient.mk _ (rankSection R f) :=
  (RingEquiv.symm_apply_eq _).2 (by simp)

/-- *$`\psi^k` acts on $`gr^0` as the identity.* For $`k \ge 1`, $`\psi^k x - x` has rank zero,
because $`\psi^k` is the identity of the pointwise binomial structure. -/
theorem adams_sub_mem_reducedK0 {k : ℕ} (hk : k ≠ 0)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    (exteriorLambda R).adams k x - x ∈ reducedK0 R := by
  simpa using (rankLambdaHom R).adams_sub_mem_gammaFiltration_one
    (PreLambdaStructure.binomial_locallyConstant_adams_apply hk) x

/-- *The positive γ-filtration of a semilocal ring vanishes.* If {lean}`R` has finitely many maximal
ideals, then reduced $`K_0` vanishes, and with it every $`F^n \subseteq F^1` with $`n \ge 1`. -/
theorem gammaFiltration_reducedK0_eq_bot [Finite (MaximalSpectrum R)] {n : ℕ} (hn : n ≠ 0) :
    (exteriorLambda R).gammaFiltration (reducedK0 R) n = ⊥ :=
  eq_bot_iff.2 (((exteriorLambda R).gammaFiltration_le_self (isLambdaIdeal_reducedK0 R) hn).trans
    (reducedK0_eq_bot_of_finite_maximalSpectrum R).le)

end TauCeti.FiniteProjectiveModules
