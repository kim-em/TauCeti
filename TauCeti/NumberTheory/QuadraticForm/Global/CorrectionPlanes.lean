/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.FiniteHasse
public import TauCeti.NumberTheory.QuadraticForm.Global.FormInvariants
import TauCeti.NumberTheory.HilbertSymbol.Binary
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol
import scripts.DocRoles

set_option doc.verso true

/-!
# The correction planes $`\langle1, -\beta\rangle` and $`\langle\alpha, -\alpha\beta\rangle`

For units $`\alpha, \beta` of a number field $`K`, the binary forms

```
P = ⟨1, -β⟩,        P' = ⟨α, -αβ⟩ = α P
```

have the same dimension, and their discriminants $`-\beta` and $`-\alpha^2\beta` agree modulo
squares. This file computes how they differ place by place. Their Hasse signs at a finite place $`v`
are

```
s_v(P) = (1, -β)_v = 1,        s_v(P') = (α, -αβ)_v = (α, β)_v,
```

and at every finite place and every real place the two localizations are isometric exactly when the
local Hilbert symbol $`(\alpha, \beta)` is trivial there. In particular, if $`\beta` is positive at
a real place then the two planes are isometric there.

Replacing $`P` by $`P'` therefore preserves dimension and discriminant and changes the local
isometry class exactly at the places where $`(\alpha, \beta) = -1`. This is the substitution in
O'Meara's construction of a global form with prescribed localizations: when $`\alpha` is chosen with
$`(\alpha, \beta)_v = -1` exactly on a finite set $`R` of places, swapping $`P` for $`P'` inside an
orthogonal sum flips the finite Hasse sign exactly at the finite places of $`R`.

## Main results

* {forward}`QuadraticForm.discr_formClass_weightedSumSquares_neg_self_mul`: they have the same
  discriminant.
* {forward}`QuadraticForm.finiteHasse_weightedSumSquares_one_neg`:
  $`s_v(\langle1, -\beta\rangle) = 1`.
* {forward}`QuadraticForm.finiteHasse_weightedSumSquares_neg_self_mul`:
  $`s_v(\langle\alpha, -\alpha\beta\rangle) = (\alpha, \beta)_v`.
* {forward}`QuadraticForm.equivalent_atFinitePlace_binary_one_neg_iff_hilbertSymbol_eq_one`: at a
  finite place $`v`, $`\langle1, -\beta\rangle \cong \langle\alpha, -\alpha\beta\rangle` over $`K_v`
  exactly when $`(\alpha, \beta)_v = 1`.
* {forward}`QuadraticForm.equivalent_atRealPlace_binary_one_neg_iff_hilbertSymbol_eq_one`: the same
  at a real place.
* {forward}`QuadraticForm.equivalent_atRealPlace_binary_one_neg_of_pos`: the two planes are
  isometric at every real place at which $`\beta` is positive.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, Springer (1963), 72:1.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace QuadraticMap TauCeti

namespace QuadraticForm

section Planes

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- The plain discriminant of the norm plane $`\langle1, -\beta\rangle` is the square class of
$`-\beta`. -/
@[simp]
theorem discr_formClass_weightedSumSquares_one_neg (b : Kˣ) :
    RegularFormClass.discr
        (formClass _ (nondegenerate_weightedSumSquares_one_neg b)) = squareClass (-b) := by
  have hc : ![1, -(b : K)] = fun i => ((![1, -b] : Fin 2 → Kˣ) i : K) := by
    ext i
    fin_cases i <;> simp
  have hequiv : (weightedSumSquares K ![1, -(b : K)]).Equivalent
      (presentedForm ⟨2, ![1, -b]⟩) := by
    rw [presentedForm_eq_weightedSumSquares_coe, ← hc]
  rw [discr_formClass _ _ ⟨2, ![1, -b]⟩ hequiv, Fin.prod_univ_two]
  simp

/-- The planes $`\langle\alpha, -\alpha\beta\rangle` and $`\langle1, -\beta\rangle` have the same
discriminant, since $`-\alpha^2\beta` and $`-\beta` differ by a square. -/
theorem discr_formClass_weightedSumSquares_neg_self_mul (a b : Kˣ) :
    RegularFormClass.discr
        (formClass _ (nondegenerate_weightedSumSquares_neg_self_mul a b)) =
      RegularFormClass.discr (formClass _ (nondegenerate_weightedSumSquares_one_neg b)) := by
  have discr_of_eq (c : Fin 2 → K) (w : Fin 2 → Kˣ) (hc : c = fun i => (w i : K))
      (h : (weightedSumSquares K c).Nondegenerate) :
      RegularFormClass.discr (formClass (weightedSumSquares K c) h) =
        squareClass (∏ i, w i) := by
    subst c
    exact discr_formClass_weightedSumSquares w h
  have h₁ := discr_of_eq ![1, -(b : K)] ![(1 : Kˣ), -b]
    (by funext i; fin_cases i <;> simp) (nondegenerate_weightedSumSquares_one_neg b)
  have h₂ := discr_of_eq ![(a : K), -(a * b : K)] ![a, -(a * b)]
    (by funext i; fin_cases i <;> simp) (nondegenerate_weightedSumSquares_neg_self_mul a b)
  rw [h₂, h₁, squareClass_eq_iff_isSquare_mul]
  refine ⟨a * b, Units.ext ?_⟩
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul,
    Units.val_neg, Units.val_one]
  ring

end Planes

variable {K : Type*} [Field K] [NumberField K]

/-- The finite Hasse sign of the norm plane $`\langle1, -\beta\rangle` is trivial at every finite
place. -/
@[simp]
theorem finiteHasse_weightedSumSquares_one_neg (b : Kˣ)
    (h : (weightedSumSquares K ![1, -(b : K)]).Nondegenerate) (v : HeightOneSpectrum (𝓞 K)) :
    finiteHasse (weightedSumSquares K ![1, -(b : K)]) h v = 1 := by
  simpa using finiteHasse_weightedSumSquares_binary 1 (-b) (by simpa using h) v

/-- The finite Hasse sign of the scaled norm plane $`\langle\alpha, -\alpha\beta\rangle` at a finite
place {lean}`v` is the Hilbert symbol $`(\alpha, \beta)_v`. -/
@[simp]
theorem finiteHasse_weightedSumSquares_neg_self_mul (a b : Kˣ)
    (h : (weightedSumSquares K ![(a : K), -(a * b : K)]).Nondegenerate)
    (v : HeightOneSpectrum (𝓞 K)) :
    finiteHasse (weightedSumSquares K ![(a : K), -(a * b : K)]) h v =
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hneg : v.unitAtFinitePlace (-(a * b)) =
      -(v.unitAtFinitePlace a * v.unitAtFinitePlace b) := Units.ext (by simp)
  have := finiteHasse_weightedSumSquares_binary a (-(a * b)) (by simpa using h) v
  rw [hneg, hilbertSymbol_neg_self_mul] at this
  simpa using this

/-- The real Hasse sign of the scaled norm plane $`\langle\alpha, -\alpha\beta\rangle` at a real
place {lean}`w` is the Hilbert symbol $`(\alpha, \beta)_w`. -/
theorem globalInvariants_realHasse_weightedSumSquares_neg_self_mul (a b : Kˣ)
    (h : (weightedSumSquares K ![(a : K), -(a * b : K)]).Nondegenerate)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (globalInvariants (weightedSumSquares K ![(a : K), -(a * b : K)]) h).realHasse w =
      hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) := by
  have hc : ![(a : K), -(a * b : K)] =
      fun i => ((![a, -(a * b)] : Fin 2 → Kˣ) i : K) := by
    ext i
    fin_cases i <;> simp
  have hdiag : (weightedSumSquares K ![(a : K), -(a * b : K)]).Equivalent
      (weightedSumSquares K fun i => ((![a, -(a * b)] : Fin 2 → Kˣ) i : K)) := by
    rw [hc]
  have hhasse := globalInvariants_realHasse_eq_prod_hilbertSymbol _ h hdiag w
  have hneg : unitAtRealPlace w (-(a * b)) =
      -(unitAtRealPlace w a) * unitAtRealPlace w b := Units.ext (by simp)
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simpa only [Fin.prod_univ_two, hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty,
    mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, hneg, hilbertSymbol_real_mul_right,
    hilbertSymbol_neg_self, one_mul] using hhasse

/-- *The correction planes at a finite place.* Over the completion $`K_v`, the planes
$`\langle1, -\beta\rangle` and $`\langle\alpha, -\alpha\beta\rangle` are isometric exactly when the
Hilbert symbol $`(\alpha, \beta)_v` is $`1`. -/
theorem equivalent_atFinitePlace_binary_one_neg_iff_hilbertSymbol_eq_one (a b : Kˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    (atFinitePlace (weightedSumSquares K ![1, -(b : K)]) v).Equivalent
        (atFinitePlace (weightedSumSquares K ![(a : K), -(a * b : K)]) v) ↔
      hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 := by
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  -- Localize both diagonal forms coefficientwise, then apply the criterion over `K_v`.
  have key (x y : K) : (atFinitePlace (weightedSumSquares K ![x, y]) v).Equivalent
      (weightedSumSquares (v.adicCompletion K)
        ![algebraMap K (v.adicCompletion K) x, algebraMap K (v.adicCompletion K) y]) := by
    have hc : (fun i => algebraMap K (v.adicCompletion K) (![x, y] i)) =
        ![algebraMap K (v.adicCompletion K) x, algebraMap K (v.adicCompletion K) y] := by
      ext i; fin_cases i <;> rfl
    rw [← hc]
    exact ⟨atFinitePlaceWeightedSumSquares v _⟩
  have h₁ := key 1 (-b)
  have h₂ := key a (-(a * b))
  rw [← hilbertSymbol_comm, ← equivalent_binary_one_neg_iff_hilbertSymbol_eq_one]
  simp only [map_one, map_neg, map_mul, HeightOneSpectrum.unitAtFinitePlace_apply] at h₁ h₂ ⊢
  exact ⟨fun h => h₁.symm.trans (h.trans h₂), fun h => h₁.trans (h.trans h₂.symm)⟩

omit [NumberField K] in
/-- *The correction planes at a real place.* Over $`\mathbb{R}`, the planes
$`\langle1, -\beta\rangle` and $`\langle\alpha, -\alpha\beta\rangle` are isometric at the real place
{lean}`w` exactly when the real Hilbert symbol $`(\alpha, \beta)_w` is $`1`. -/
theorem equivalent_atRealPlace_binary_one_neg_iff_hilbertSymbol_eq_one (a b : Kˣ)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (atRealPlace (weightedSumSquares K ![1, -(b : K)]) w).Equivalent
        (atRealPlace (weightedSumSquares K ![(a : K), -(a * b : K)]) w) ↔
      hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) = 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  -- Evaluate both diagonal forms at the real embedding, then apply the criterion over `ℝ`.
  have key (x y : K) : (atRealPlace (weightedSumSquares K ![x, y]) w).Equivalent
      (weightedSumSquares ℝ ![embedding_of_isReal w.property x, embedding_of_isReal w.property y])
          := by
    have hc : (fun i => embedding_of_isReal w.property (![x, y] i)) =
        ![embedding_of_isReal w.property x, embedding_of_isReal w.property y] := by
      ext i; fin_cases i <;> rfl
    rw [← hc]
    exact ⟨atRealPlaceWeightedSumSquares w _⟩
  have h₁ := key 1 (-b)
  have h₂ := key a (-(a * b))
  rw [← hilbertSymbol_comm, ← equivalent_binary_one_neg_iff_hilbertSymbol_eq_one]
  simp only [map_one, map_neg, map_mul, unitAtRealPlace_apply] at h₁ h₂ ⊢
  exact ⟨fun h => h₁.symm.trans (h.trans h₂), fun h => h₁.trans (h.trans h₂.symm)⟩

omit [NumberField K] in
/-- At a real place where $`\beta` is positive, the planes $`\langle1, -\beta\rangle` and
$`\langle\alpha, -\alpha\beta\rangle` are isometric: both are hyperbolic there. -/
theorem equivalent_atRealPlace_binary_one_neg_of_pos (a : Kˣ) {b : Kˣ}
    {w : {w : InfinitePlace K // w.IsReal}} (hb : 0 < embedding_of_isReal w.property (b : K)) :
    (atRealPlace (weightedSumSquares K ![1, -(b : K)]) w).Equivalent
      (atRealPlace (weightedSumSquares K ![(a : K), -(a * b : K)]) w) :=
  (equivalent_atRealPlace_binary_one_neg_iff_hilbertSymbol_eq_one a b w).mpr
    ((hilbertSymbol_unitAtRealPlace_eq_one_iff w a b).mpr (.inr hb))

end QuadraticForm
