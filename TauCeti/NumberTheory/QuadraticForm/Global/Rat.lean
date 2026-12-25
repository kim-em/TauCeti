/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.QuadraticForm.Global.Signature
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.LinearAlgebra.QuadraticForm.Transport
import TauCeti.NumberTheory.QuadraticForm.Global.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hasse–Minkowski theorem over $`\mathbb{Q}`

Over a general number field $`K`, the Hasse–Minkowski theorem
({name}`QuadraticForm.LocallyEquivalent.equivalent`) compares quadratic forms through their
localizations at the finite places $`v` of $`K`, over the abstract completions $`K_v`, and at the
real places, through the real embeddings. Over $`\mathbb{Q}` both kinds of local data have classical
descriptions. The completion of $`\mathbb{Q}` at the finite place of a prime $`p` is identified with
$`\mathbb{Q}_p` by a $`\mathbb{Q}`-algebra isomorphism
({name}`Rat.HeightOneSpectrum.adicCompletion.padicEquiv`), so the finite-place condition becomes
isometry over every $`\mathbb{Q}_p`. The only real place of $`\mathbb{Q}` is the inclusion
$`\mathbb{Q} \to \mathbb{R}`, which preserves signs, so the indices of a rational form at the real
place are its own positive and negative indices {name}`sigPos` and {name}`sigNeg` over the ordered
field $`\mathbb{Q}`.

This gives the theorem in its classical form: a regular rational quadratic form on a
finite-dimensional space is isometric over $`\mathbb{Q}` to another such form exactly when the two
are isometric over every $`\mathbb{Q}_p` and have the same signature.

## Main results

* {forward}`QuadraticForm.realPositiveIndex_eq_sigPos_rat`,
  {forward}`QuadraticForm.realNegativeIndex_eq_sigNeg_rat`: the indices of a rational form at the
  real place are its positive and negative indices over $`\mathbb{Q}`.
* {forward}`QuadraticForm.equivalent_iff_forall_padic_and_sigPos_eq_and_sigNeg_eq`: *the
  Hasse–Minkowski theorem over $`\mathbb{Q}`*.

## References

* J.-P. Serre, _A Course in Arithmetic_, Springer (1973), Chapter IV, §3.3, Theorem 9.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace QuadraticForm

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The positive index of a rational quadratic form at the real place of $`\mathbb{Q}` is its
positive index over $`\mathbb{Q}`: the real embedding of $`\mathbb{Q}` preserves the signs of the
coefficients of a diagonal form. -/
@[simp]
theorem realPositiveIndex_eq_sigPos_rat [FiniteDimensional ℚ V] (Q : QuadraticForm ℚ V)
    (w : {w : InfinitePlace ℚ // w.IsReal}) : Q.realPositiveIndex w = sigPos Q := by
  obtain ⟨a, ha⟩ := Q.equivalent_weightedSumSquares
  rw [ha.realPositiveIndex_eq, realPositiveIndex_weightedSumSquares, ha.sigPos_eq,
    sigPos_weightedSumSquares]
  simp only [eq_ratCast, Rat.cast_pos]

/-- The negative index of a rational quadratic form at the real place of $`\mathbb{Q}` is its
negative index over $`\mathbb{Q}`. -/
@[simp]
theorem realNegativeIndex_eq_sigNeg_rat [FiniteDimensional ℚ V] (Q : QuadraticForm ℚ V)
    (w : {w : InfinitePlace ℚ // w.IsReal}) : Q.realNegativeIndex w = sigNeg Q := by
  obtain ⟨a, ha⟩ := Q.equivalent_weightedSumSquares
  rw [ha.realNegativeIndex_eq, realNegativeIndex_weightedSumSquares, ha.sigNeg_eq,
    sigNeg_weightedSumSquares]
  simp only [eq_ratCast, Rat.cast_lt_zero]

/-- *The Hasse–Minkowski theorem over $`\mathbb{Q}`* (Serre, IV.3.3, Theorem 9). A regular quadratic
form on a finite-dimensional rational vector space is isometric over $`\mathbb{Q}` to a form on
another finite-dimensional space exactly when the two are isometric over $`\mathbb{Q}_p` for every
prime $`p` and have the same positive and negative indices. -/
theorem equivalent_iff_forall_padic_and_sigPos_eq_and_sigNeg_eq [FiniteDimensional ℚ V]
    [FiniteDimensional ℚ W] {Q : QuadraticForm ℚ V} {R : QuadraticForm ℚ W}
    (hQ : Q.Nondegenerate) :
    Q.Equivalent R ↔
      (∀ (p : ℕ) [Fact p.Prime], (Q.baseChange ℚ_[p]).Equivalent (R.baseChange ℚ_[p])) ∧
        sigPos Q = sigPos R ∧ sigNeg Q = sigNeg R := by
  refine ⟨fun h ↦ ⟨fun p _ ↦ h.baseChange ℚ_[p], h.sigPos_eq, h.sigNeg_eq⟩,
    fun ⟨hp, hpos, hneg⟩ ↦ LocallyEquivalent.equivalent hQ ((locallyEquivalent_iff Q R).2
      ⟨fun v ↦ ?_, fun w ↦ ?_⟩)⟩
  · -- The localization at `v` is the base change to the completion `ℚ_v`, carrying the
    -- `ℚ`-algebra structure of `HeightOneSpectrum.adicCompletion`, which `padicEquiv`
    -- identifies with `ℚ_p` for the prime `p` of `v`.
    let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
    let _ : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ v
    let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
    rw [atFinitePlace_def, atFinitePlace_def,
      equivalent_baseChange_iff_of_ringEquiv e.toRingEquiv fun r ↦ e.commutes r]
    exact hp _
  · -- `R` is regular, since it becomes isometric to the regular form `Q` over `ℚ₂`.
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g⟩ := hp 2
    have hR : R.Nondegenerate := Nondegenerate.of_baseChange (L := ℚ_[2])
      (g.nondegenerate_iff.mp (Nondegenerate.baseChange hQ))
    rw [equivalent_atRealPlace_iff_realSignature_eq hQ hR w, realSignature_eq_iff,
      realSignature_fst, realSignature_snd, realPositiveIndex_eq_sigPos_rat,
      realPositiveIndex_eq_sigPos_rat, realNegativeIndex_eq_sigNeg_rat,
      realNegativeIndex_eq_sigNeg_rat]
    exact ⟨hpos, hneg⟩

end QuadraticForm
