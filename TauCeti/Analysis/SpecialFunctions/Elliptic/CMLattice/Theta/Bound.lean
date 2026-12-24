/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Finite
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform bounds for translated theta functions of CM lattices

The translated theta function {forward_lean}`PeriodPair.translatedTheta L t` of a period pair $`L`
and a point $`t \in \mathbb{C}` is the normalised twisted translate of the reduced sigma function
{name (scope := "TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma")}`PeriodPair.reducedSigma`
of $`L` by $`t`. Using its invariance under changes of period basis and lattice translates of $`t`
and its uniform bound over the torsion points of finitely many lattices
({name}`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le_of_finite`, in
{module}`TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic`), this file
shows that at a CM point it depends only on the lattice. For a fixed multiplier order and
$`d \equiv 7 \pmod 8`, only finitely many normalised lattices occur. For squarefree $`d`, one can
instead bound the values on one representative of each homothety class, with no normalisation or
congruence hypothesis.

## Main results

* {forward}`PeriodPair.IsCMPoint.translatedTheta_eq_of_lattice_eq`: for $`d \equiv 7 \pmod 8`, the
  translated theta function at a CM point depends only on the underlying lattice.
* {forward}`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le_of_leftOrder_eq`: for
  $`d \equiv 7 \pmod 8` and multiplier order $`\mathbb{Z}[\omega]`, the norms of the translated
  values at zero are bounded uniformly in the normalised CM lattice and the translation point.
* {forward}`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le`: for squarefree $`d`, the
  same bound holds over all lattices stable under $`\omega` and all $`N`-torsion base points for
  fixed $`N \ne 0`.

## Provenance

{forward}`PeriodPair.IsCMPoint.translatedTheta_eq_of_lattice_eq` and
{forward}`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le` are adapted from
the source's lemma that the theta function depends only on the lattice module and
the source's uniform bound on the norms of twisted translates of the theta function (file
[grh/src/Lib/CM/FiniteLattices.lean][FiniteLattices]) in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). The fixed-order bound without squarefreeness is stated in greater generality here;
the squarefree bound also drops the normalisation of the lattice.

[FiniteLattices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FiniteLattices.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open Complex TauCeti TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields TauCeti.QuadraticOrder
open scoped Real ComplexConjugate

namespace PeriodPair

/-- For $`d \equiv 7 \pmod 8`, the translated theta function at a CM point depends only on the
underlying lattice: the CM point is unique modulo the lattice
({name}`PeriodPair.IsCMPoint.sub_mem_lattice`).
-/
theorem IsCMPoint.translatedTheta_eq_of_lattice_eq {d : ℕ} (hd : d % 8 = 7)
    {L L' : PeriodPair} {t t' : ℂ} (h : L.IsCMPoint d t) (h' : L'.IsCMPoint d t')
    (hL : L.lattice = L'.lattice) : L.translatedTheta t = L'.translatedTheta t' :=
  translatedTheta_eq_of_lattice_eq_of_sub_mem hL (h.sub_mem_lattice hd (h'.of_lattice_eq hL.symm))

/-! ### Uniform archimedean bounds -/

/-- *Uniform bound for CM lattices of a fixed multiplier order.* For $`d \equiv 7 \pmod 8`, the
values $`\|T_u(\operatorname{translatedTheta}(L, t))(0)\|` are bounded uniformly over all normalised
CM lattices $`(L, t, a_1)` whose multiplier order is the quadratic order of discriminant $`-d` and
all $`u \in \mathbb{C}`. -/
theorem exists_norm_twistedTranslate_translatedTheta_le_of_leftOrder_eq {d : ℕ} (hd : d % 8 = 7)
    {hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1} :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ →
      L.lattice.leftOrder = TauCeti.QuadraticOrder.complexOrder (-d)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hD →
      ∀ u : ℂ, ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u
        (L.translatedTheta t) 0‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_twistedTranslate_translatedTheta_le_of_finite
    (finite_lattices_isCMLattice_of_leftOrder_eq hd (hD := hD)) two_ne_zero
  exact ⟨M, fun L t a₁ hL hord u ↦
    hM L t ⟨L, t, a₁, hL, rfl, hord⟩ (by simpa using hL.isNormalizedPointed.two_mul_mem) u⟩

/-- *Uniform bound for CM lattices.* For squarefree {lean}`d`, the values
$`\|T_u(\operatorname{translatedTheta}(L, t))(0)\|` are bounded uniformly over all lattices stable
under $`\omega = (1 + \sqrt{-d}) / 2`, all base points $`t` with
{lean}`∀ (L : PeriodPair) (t : ℂ), (N : ℂ) * t ∈ L.lattice → True` for a fixed $`N \ne 0`, and all
$`u \in \mathbb{C}`. -/
theorem exists_norm_twistedTranslate_translatedTheta_le {d : ℕ} (hs : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t : ℂ),
      (∀ l ∈ L.lattice, cmOmega d * l ∈ L.lattice) → (N : ℂ) * t ∈ L.lattice →
      ∀ u : ℂ, ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u
        (L.translatedTheta t) 0‖ ≤ M := by
  by_cases hd : d % 4 = 3
  · let : NeZero d := ⟨hs.ne_zero⟩
    let hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1 := Or.inr (by omega)
    let C := Pic (numberFieldOrder (-d : ℤ) hD)
    have : Finite C := Finite.of_equiv _ (cmHomothetyClassEquivPic d hD)
    have hreps (i : C) : ∃ L₀ : PeriodPair, L₀.IsInIdealClass i := by
      obtain ⟨L₀, _, _, _, hclass⟩ := exists_isCMLattice_isInIdealClass hd i
      exact ⟨L₀, hclass⟩
    choose L₀ hClass using hreps
    obtain ⟨M, hM⟩ := exists_norm_twistedTranslate_translatedTheta_le_of_finite
      (Set.finite_range fun i : C ↦ (L₀ i).lattice) hN
    refine ⟨M, fun L t hL ht u ↦ ?_⟩
    obtain ⟨i, hi⟩ := L.exists_isInIdealClass hs hL
    obtain ⟨c, hc⟩ := homothetic_def.mp (hi.homothetic (hClass i))
    have ht' : (N : ℂ) * (c * t) ∈ (c • L).lattice := by
      rwa [mul_left_comm, L.mul_mem_lattice_smul_iff]
    have heq := L.twistedTranslate_translatedTheta_smul c t u 0
    simp only [mul_zero] at heq
    rw [← heq]
    exact hM (c • L) (c * t) ⟨i, hc⟩ ht' (c * u)
  · exact ⟨0, fun L _ hL _ _ ↦
      (hd (L.mod_four_eq_three_of_cmOmega_mul_mem hL)).elim⟩

end PeriodPair
