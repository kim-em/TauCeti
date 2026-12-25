/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational Hecke-to-Dirichlet L-function dictionary

Over $`\mathbb{Q}`, attaching
$`\operatorname{toDirichletCharacter}(\eta) : \operatorname{DirichletCharacter}(\mathbb{C}, N)`
({forward_lean (ns := TauCeti.LFunctions)}`N = Ideal.absNorm (𝔪 : GlobalNumberFields.Modulus ℚ).finitePart`)
to a ray class character
$`\eta : \operatorname{RayClassCharacter}(\mathfrak{m})` identifies their continued $`L`-functions
and meromorphic orders:

* On $`\mathbb{C}`, $`\operatorname{heckeLFunctionC}(\eta)` is the meromorphic normal form of
  $`\operatorname{LFunction}(\operatorname{toDirichletCharacter}(\eta))`. Its punctured germ at
  every $`s : \mathbb{C}` is that of
  $`\operatorname{LFunction}(\operatorname{toDirichletCharacter}(\eta))`; for $`\eta \ne 1` the two
  functions are equal on the whole plane, while for $`\eta = 1` they agree at every $`s \ne 1` (at
  the pole $`s = 1`, {forward}`TauCeti.LFunctions.heckeLFunctionC` takes its normal-form value $`0`
  whereas {name (full := DirichletCharacter.LFunction)}`LFunction` is an unnormalized Hurwitz
  combination). Punctured-germ agreement transports {name}`meromorphicOrderAt` everywhere without
  excluding $`1` (and transports divisors and zero counts via the general lemmas
  {name (scope := "TauCeti.Analysis.Meromorphic.Divisor")}`MeromorphicOn.divisor_congr_nhdsNE`,
  {name (scope := "TauCeti.Analysis.Meromorphic.Counting.Basic")}`TauCeti.divisorCount_congr_nhdsNE`
  and
  {name (scope := "TauCeti.Analysis.Meromorphic.Counting.Basic")}`TauCeti.zeroCount_congr_nhdsNE`).
* At $`(N)\cdot\infty`, the {attr}`@[simp]` rewrite
  {forward (full := TauCeti.LFunctions.LFunction_toDirichletCharacter_ratDirichletEquiv_symm)}`LFunction_toDirichletCharacter_ratDirichletEquiv_symm`
  identifies
  $`\operatorname{LFunction}(\operatorname{toDirichletCharacter}(\operatorname{ratDirichletEquiv}(N)^{-1}(\chi)))`
  with $`\operatorname{LFunction}(\chi)`.

## Main results

* {forward}`TauCeti.LFunctions.heckeLFunctionC_eventuallyEq_LFunction`,
  {forward}`TauCeti.LFunctions.heckeLFunctionC_eq_LFunction`, and
  {forward}`TauCeti.LFunctions.analyticAt_heckeLFunctionC_rat_iff`: comparison of
  {forward}`TauCeti.LFunctions.heckeLFunctionC` over $`\mathbb{Q}` with
  {name}`DirichletCharacter.LFunction` and its analyticity characterization.
* {forward}`TauCeti.LFunctions.LFunction_toDirichletCharacter_ratDirichletEquiv_symm`,
  {forward}`TauCeti.LFunctions.heckeLFunctionC_ratDirichletEquiv_symm_eventuallyEq`, and
  {forward}`TauCeti.LFunctions.heckeLFunctionC_ratDirichletEquiv_symm`: identifications with
  {name}`DirichletCharacter.LFunction` at $`(N)\cdot\infty`.
* {forward}`TauCeti.LFunctions.meromorphicOrderAt_heckeLFunctionC_eq_LFunction`: order transport at
  every point.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §1 and Chapter VII, §6.
* H. Davenport, _Multiplicative Number Theory_, 3rd ed., Chapters 4–5 and 12.
-/

public section
noncomputable section

open DirichletCharacter Filter NumberField Set
open scoped NumberField Topology

namespace TauCeti.LFunctions

open GlobalNumberFields

/-! ### Presented Hecke L-functions over $`\mathbb{Q}` and {name}`DirichletCharacter.LFunction` -/

section HeckeLFunction

variable {𝔪 : Modulus ℚ}

/-- *Over $`\mathbb{Q}`, the presented Hecke L-function of {lean}`η` is the meromorphic normal form
of {lean}`η.toDirichletCharacter.LFunction`.* -/
theorem heckeLFunctionC_eq_toMeromorphicNFOn_LFunction (η : RayClassCharacter 𝔪) :
    heckeLFunctionC η = toMeromorphicNFOn η.toDirichletCharacter.LFunction univ := by
  rw [heckeLFunctionC_def]
  exact meromorphicContinuation_eq_toMeromorphicNFOn
    η.toDirichletCharacter.meromorphic_LFunction
    (fun _ hs ↦ η.toDirichletCharacter.analyticAt_LFunction
      (.inl (by rintro rfl; simp at hs)))
    fun s hs ↦ (η.toDirichletCharacter.LFunction_eq_LSeries hs).trans
      (η.LSeries_toUnitaryIdealWeight_eq s).symm

/-- *At every complex point {lean}`s`, {lean}`heckeLFunctionC η` has the same punctured germ as
{lean}`η.toDirichletCharacter.LFunction`.* -/
theorem heckeLFunctionC_eventuallyEq_LFunction (η : RayClassCharacter 𝔪) (s : ℂ) :
    heckeLFunctionC η =ᶠ[𝓝[≠] s] η.toDirichletCharacter.LFunction := by
  rw [heckeLFunctionC_eq_toMeromorphicNFOn_LFunction]
  exact η.toDirichletCharacter.meromorphic_LFunction.meromorphicOn
    |>.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)

/-- *Away from the pole at $`1` of the trivial character, {lean}`heckeLFunctionC η` agrees pointwise
with {lean}`η.toDirichletCharacter.LFunction`.* -/
theorem heckeLFunctionC_eq_LFunction (η : RayClassCharacter 𝔪) {s : ℂ} (hs : s ≠ 1 ∨ η ≠ 1) :
    heckeLFunctionC η s = η.toDirichletCharacter.LFunction s := by
  have hs' : s ≠ 1 ∨ η.toDirichletCharacter ≠ 1 :=
    hs.imp_right (mt (RayClassCharacter.toDirichletCharacter_eq_one_iff η).mp)
  rw [heckeLFunctionC_eq_toMeromorphicNFOn_LFunction,
    toMeromorphicNFOn_apply_of_analyticAt η.toDirichletCharacter.meromorphic_LFunction
      (η.toDirichletCharacter.analyticAt_LFunction hs')]

/-- *Over $`\mathbb{Q}`, {lean}`heckeLFunctionC η` is analytic at {lean}`s` iff $`s \ne 1` or
$`\eta \ne 1`.* -/
@[simp]
theorem analyticAt_heckeLFunctionC_rat_iff (η : RayClassCharacter 𝔪) (s : ℂ) :
    AnalyticAt ℂ (heckeLFunctionC η) s ↔ s ≠ 1 ∨ η ≠ 1 := by
  have hnf : MeromorphicNFAt (heckeLFunctionC η) s :=
    meromorphicNFOn_heckeLFunctionC η (mem_univ s)
  rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
    meromorphicOrderAt_congr (heckeLFunctionC_eventuallyEq_LFunction η s)]
  constructor
  · intro h
    by_contra! h'
    obtain ⟨rfl, rfl⟩ := h'
    rw [map_one, ← LFunctionTrivChar, meromorphicOrderAt_LFunctionTrivChar_one] at h
    exact absurd h (by decide)
  · intro hs
    have hs' : s ≠ 1 ∨ η.toDirichletCharacter ≠ 1 :=
      hs.imp_right (mt (RayClassCharacter.toDirichletCharacter_eq_one_iff η).mp)
    exact (η.toDirichletCharacter.analyticAt_LFunction hs').meromorphicOrderAt_nonneg

/-- On $`\operatorname{Re} s > 1`, a rational presented Hecke L-function agrees with its defining
{name}`LSeries`. -/
theorem heckeLFunctionC_rat_eq_LSeries (η : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    heckeLFunctionC η s =
      LSeries (normCoeff ℚ η.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  rw [heckeLFunctionC_eq_LFunction η (.inl fun h ↦ by simp [h] at hs),
    η.toDirichletCharacter.LFunction_eq_LSeries hs, η.LSeries_toUnitaryIdealWeight_eq]

/-- Away from $`s = 1`, the presented Hecke L-function of the trivial character of
{lean}`𝔪 : Modulus ℚ` is {lean}`riemannZeta s` times the Euler factors at the prime factors of
{lean}`Ideal.absNorm 𝔪.finitePart`. -/
theorem heckeLFunctionC_one_rat_eq_mul_riemannZeta (𝔪 : Modulus ℚ) {s : ℂ} (hs : s ≠ 1) :
    heckeLFunctionC (1 : RayClassCharacter 𝔪) s =
      (∏ p ∈ (Ideal.absNorm 𝔪.finitePart).primeFactors, (1 - (p : ℂ) ^ (-s))) *
        riemannZeta s := by
  rw [heckeLFunctionC_eq_LFunction 1 (.inl hs), map_one]
  exact LFunctionTrivChar_eq_mul_riemannZeta hs

/-- At $`(N)\cdot\infty`, the Dirichlet $`L`-function attached to
{lean}`(ratDirichletEquiv N _).symm χ` is {lean}`χ.LFunction`. -/
@[simp]
theorem LFunction_toDirichletCharacter_ratDirichletEquiv_symm {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ((ratDirichletEquiv N (NeZero.ne N)).symm χ).toDirichletCharacter.LFunction = χ.LFunction :=
  LFunction_eq_of_changeLevel_eq (absNorm_ratModulus_finitePart N (NeZero.ne N))
    (by rw [RayClassCharacter.changeLevel_toDirichletCharacter_ratModulus,
      MulEquiv.apply_symm_apply])

/-- *At every complex point {lean}`s`, {lean}`heckeLFunctionC ((ratDirichletEquiv N _).symm χ)` has
the same punctured germ as {lean}`χ.LFunction`.* -/
theorem heckeLFunctionC_ratDirichletEquiv_symm_eventuallyEq {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) :
    heckeLFunctionC ((ratDirichletEquiv N (NeZero.ne N)).symm χ) =ᶠ[𝓝[≠] s] χ.LFunction := by
  simpa only [LFunction_toDirichletCharacter_ratDirichletEquiv_symm] using
    heckeLFunctionC_eventuallyEq_LFunction ((ratDirichletEquiv N (NeZero.ne N)).symm χ) s

/-- *Away from the pole at $`1` of the principal character, {name}`heckeLFunctionC` of
{lean}`(ratDirichletEquiv N _).symm χ` agrees pointwise with {lean}`χ.LFunction`.* -/
theorem heckeLFunctionC_ratDirichletEquiv_symm {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1 ∨ χ ≠ 1) :
    heckeLFunctionC ((ratDirichletEquiv N (NeZero.ne N)).symm χ) s = χ.LFunction s := by
  have hs' : s ≠ 1 ∨ (ratDirichletEquiv N (NeZero.ne N)).symm χ ≠ 1 :=
    hs.imp_right fun hχ h ↦ hχ (by simpa using congrArg (ratDirichletEquiv N (NeZero.ne N)) h)
  rw [heckeLFunctionC_eq_LFunction _ hs', LFunction_toDirichletCharacter_ratDirichletEquiv_symm]

end HeckeLFunction

/-! ### Meromorphic order transport -/

section MeromorphicOrder

variable {𝔪 : Modulus ℚ}

/-- Transports {name}`meromorphicOrderAt` from {lean}`heckeLFunctionC η` to
{lean}`η.toDirichletCharacter.LFunction` at every $`s : \mathbb{C}`, including at $`s = 1`, since
the two functions agree as punctured germs. -/
@[simp]
theorem meromorphicOrderAt_heckeLFunctionC_eq_LFunction (η : RayClassCharacter 𝔪) (s : ℂ) :
    meromorphicOrderAt (heckeLFunctionC η) s =
      meromorphicOrderAt η.toDirichletCharacter.LFunction s :=
  meromorphicOrderAt_congr (heckeLFunctionC_eventuallyEq_LFunction η s)

end MeromorphicOrder

end TauCeti.LFunctions
