/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Formally étale sections of $`\theta : B_{dR}^+ \to R[1/p]`

For a $`p`-adically complete commutative ring $`R` in which $`p` is not a unit, we establish the
lifting and equivariance properties of $`\operatorname{fontaineThetaBDeRhamPlus}(R, p)`, a ring
homomorphism from $`\operatorname{BDeRhamPlus}(R, p)` to $`R[1/p]` for formally étale and formally
unramified $`A`-algebras $`K`:

* {forward}`TauCeti.bDeRhamPlusEval`, {forward}`TauCeti.bDeRhamPlusEval_apply`: evaluation from
  $`\operatorname{BDeRhamPlus}(R, p)` to $`\operatorname{fontaineThickening}(R, p, n)` as an
  $`A`-algebra homomorphism.
* {forward}`TauCeti.bDeRhamPlusMap_apply_eq_of_formallyUnramified`: naturality (hence Galois
  equivariance) of lifts from formally unramified $`A`-algebras along
  {name (full := TauCeti.bDeRhamPlusMap)}`bDeRhamPlusMap`.
* {forward}`TauCeti.bDeRhamPlusLift`, {forward}`TauCeti.fontaineThetaBDeRhamPlus_bDeRhamPlusLift`,
  {forward}`TauCeti.eq_bDeRhamPlusLift`, {forward}`TauCeti.existsUnique_lift_bDeRhamPlus`: the
  unique section of $`\operatorname{fontaineThetaBDeRhamPlus}(R, p)` from a formally étale
  $`A`-algebra $`K` into $`\operatorname{BDeRhamPlus}(R, p)`.

## Provenance

Adapted from the source's lemma on $`\theta` applied to algebra-map images in the $`p`-adic
algebraic closure and [New.Period.BdR.smul\_algebraMap\_padicAlgCl][DeRhamPeriods-358] in
[src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean][DeRhamPeriods] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized to Mathlib's native {name}`BDeRhamPlus`.

[DeRhamPeriods]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean
[DeRhamPeriods-358]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean#L358
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal WittVector

namespace TauCeti

variable {A R : Type*} [CommRing A] [CommRing R] (p : ℕ)
  [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Algebra A (Localization.Away (p : WittVector p (PreTilt R p)))]
  [Algebra A (BDeRhamPlus R p)]
  [IsScalarTower A (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)]

/-- Evaluation from {lean}`BDeRhamPlus R p` to the {lean}`n`-th infinitesimal Fontaine thickening as
an {lean}`A`-algebra homomorphism. -/
noncomputable def bDeRhamPlusEval (n : ℕ) : BDeRhamPlus R p →ₐ[A] fontaineThickening R p n :=
  { (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n).toRingHom with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
          (BDeRhamPlus R p),
        IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
          (fontaineThickening R p n)]
      exact (AdicCompletion.evalₐ _ n).commutes _ }

@[simp]
theorem bDeRhamPlusEval_apply (n : ℕ) (x : BDeRhamPlus R p) :
    bDeRhamPlusEval (A := A) p n x =
      AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x := by
  unfold bDeRhamPlusEval; rfl

variable {K : Type*} [CommRing K] [Algebra A K]

/-- Functoriality (and Galois equivariance) of lifts from a formally unramified {lean}`A`-algebra
{lean}`K` into {name}`BDeRhamPlus`. -/
theorem bDeRhamPlusMap_apply_eq_of_formallyUnramified {S : Type*} [CommRing S]
    [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S] [Algebra.FormallyUnramified A K]
    [Algebra A (Localization.Away (p : WittVector p (PreTilt S p)))] [Algebra A (BDeRhamPlus S p)]
    [IsScalarTower A (Localization.Away (p : WittVector p (PreTilt S p))) (BDeRhamPlus S p)]
    (f : R →+* S)
    (hfA : ∀ a : A, Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f))
      (algebraMap A (Localization.Away (p : WittVector p (PreTilt R p))) a) =
        algebraMap A (Localization.Away (p : WittVector p (PreTilt S p))) a)
    (ρR : K →ₐ[A] BDeRhamPlus R p) (ρS : K →ₐ[A] BDeRhamPlus S p)
    (hproj : ∀ z : K, Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p (ρR z)) =
      fontaineThetaBDeRhamPlus S p (ρS z)) (z : K) :
    bDeRhamPlusMap p f (ρR z) = ρS z := by
  apply AdicCompletion.ext_evalₐ; intro n; rw [evalₐ_bDeRhamPlusMap]
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have hres := fontaineThickeningMap_apply_eq_of_formallyUnramified p (n + 1) (Nat.succ_ne_zero n)
      f (fun a ↦ by
        rw [IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
            (fontaineThickening R p (n + 1)), IsScalarTower.algebraMap_apply A
            (Localization.Away (p : WittVector p (PreTilt S p))) (fontaineThickening S p (n + 1)),
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, fontaineThickeningMap_mk,
          hfA])
      ((bDeRhamPlusEval (A := A) p (n + 1)).comp ρR)
      ((bDeRhamPlusEval (A := A) p (n + 1)).comp ρS)
      (fun w ↦ by
        simpa only [AlgHom.comp_apply, bDeRhamPlusEval_apply, fontaineThickeningProj_evalₐ] using
          hproj w) z
    simpa only [AlgHom.comp_apply, bDeRhamPlusEval_apply] using hres

/-- When $`\theta[1/p]` is surjective and compatible with {lean}`A`, every {lean}`A`-algebra map
from a formally étale {lean}`A`-algebra {lean}`K` into $`R[1/p]` lifts uniquely along
{lean}`fontaineThetaBDeRhamPlus R p`. -/
theorem existsUnique_lift_bDeRhamPlus [Algebra.FormallyEtale A K]
    [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) :
    ∃! ρ : K →ₐ[A] BDeRhamPlus R p, ∀ z : K, fontaineThetaBDeRhamPlus R p (ρ z) = s z := by
  let huniq (n : ℕ) (hn : n ≠ 0) := existsUnique_lift_fontaineThickening p n hn hsurj (fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A (Localization.Away (p : WittVector p (PreTilt R p)))
      (fontaineThickening R p n), Ideal.Quotient.algebraMap_eq, fontaineThickeningProj_mk, hcomp]) s
  let liftN : (n : ℕ) → K →ₐ[A] fontaineThickening R p n
    | 0 => (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.zero_le 1))).comp
        (huniq 1 one_ne_zero).choose
    | n + 1 => (huniq (n + 1) (Nat.succ_ne_zero n)).choose
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (RingHom.ker (fontaineThetaInvertP R p)) hle).comp
        (liftN n).toRingHom = (liftN m).toRingHom := fun {m n} hle ↦ by
    cases m with
    | zero => exact RingHom.ext fun _ ↦ Subsingleton.elim _ _
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        exact congrArg AlgHom.toRingHom ((huniq (m + 1) (Nat.succ_ne_zero m)).choose_spec.right
          ((Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hle)).comp (liftN (n + 1))) fun z ↦ by
            obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (liftN (n + 1) z)
            have hproj := (huniq (n + 1) (Nat.succ_ne_zero n)).choose_spec.left z
            rw [← hy, fontaineThickeningProj_mk] at hproj
            simpa only [AlgHom.comp_apply, ← hy, Ideal.Quotient.factorₐ_apply,
              Ideal.Quotient.factor_mk, fontaineThickeningProj_mk] using hproj)
  let ρHom : K →+* BDeRhamPlus R p :=
    AdicCompletion.liftRingHom _ (fun n ↦ (liftN n).toRingHom) hcompat
  have hρev (n : ℕ) (z : K) : AdicCompletion.evalₐ _ n (ρHom z) = liftN n z :=
    AdicCompletion.evalₐ_liftRingHom _ _ hcompat n z
  have hcomm : ∀ a : A, ρHom (algebraMap A K a) = algebraMap A (BDeRhamPlus R p) a := fun a ↦
    AdicCompletion.ext_evalₐ fun n ↦ by
      rw [hρev, AlgHom.commutes, ← bDeRhamPlusEval_apply (A := A) p n]
      exact ((bDeRhamPlusEval (A := A) p n).commutes a).symm
  let ρ : K →ₐ[A] BDeRhamPlus R p := { ρHom with commutes' := hcomm }
  have hρ : ∀ z : K, fontaineThetaBDeRhamPlus R p (ρ z) = s z := fun z ↦ by
    rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero]
    exact (congrArg _ (hρev 1 z)).trans ((huniq 1 one_ne_zero).choose_spec.left z)
  exact ⟨ρ, hρ, fun ρ' hρ' ↦ AlgHom.ext fun z ↦ by
    simpa using bDeRhamPlusMap_apply_eq_of_formallyUnramified p (RingHom.id R)
      (fun _ ↦ by simp) ρ' ρ (fun w ↦ by simp [hρ' w, hρ w]) z⟩

/-- The unique {lean}`A`-algebra lift {lean}`K →ₐ[A] BDeRhamPlus R p` of
{lean}`(s : K →ₐ[A] Localization.Away (p : R))` along {lean}`fontaineThetaBDeRhamPlus R p` for a
formally étale {lean}`A`-algebra {lean}`K`. -/
noncomputable def bDeRhamPlusLift [Algebra.FormallyEtale A K]
    [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) : K →ₐ[A] BDeRhamPlus R p :=
  (existsUnique_lift_bDeRhamPlus p hsurj hcomp s).choose

/-- {name}`bDeRhamPlusLift` is a section of {lean}`fontaineThetaBDeRhamPlus R p` over {lean}`s`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusLift [Algebra.FormallyEtale A K]
    [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) (z : K) :
    fontaineThetaBDeRhamPlus R p (bDeRhamPlusLift p hsurj hcomp s z) = s z :=
  (existsUnique_lift_bDeRhamPlus p hsurj hcomp s).choose_spec.left z

/-- Any {lean}`A`-algebra map {lean}`K →ₐ[A] BDeRhamPlus R p` lifting {lean}`s` along
{lean}`fontaineThetaBDeRhamPlus R p` equals {name}`bDeRhamPlusLift`. -/
theorem eq_bDeRhamPlusLift [Algebra.FormallyEtale A K] [Algebra A (Localization.Away (p : R))]
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThetaInvertP R p (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) (ρ : K →ₐ[A] BDeRhamPlus R p)
    (hρ : ∀ z : K, fontaineThetaBDeRhamPlus R p (ρ z) = s z) :
    ρ = bDeRhamPlusLift p hsurj hcomp s :=
  (existsUnique_lift_bDeRhamPlus p hsurj hcomp s).choose_spec.right ρ hρ

end TauCeti
