/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Int.CongrAllPrimes
public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# A quadratic form forced by per-prime matrix congruences

Let $`q` and $`t` be integers, thought of as the size of the base field and the trace of Frobenius.
This file shows that an integer $`D` is _forced_ to equal the binary quadratic form
$`q \cdot r^2 - t \cdot (r \cdot s) + s^2` as soon as, for all but finitely many primes
$`\mathcal{l}`, $`D` is realised modulo $`\mathcal{l}` as the determinant of the pencil
$`r \cdot M - s \cdot 1` of some $`2 \times 2` matrix $`M` over {forward_lean}`ZMod ℓ` with
determinant $`q` and trace $`t`. "All but finitely many" is expressed as an eventuality in $`\ell`
along {name}`Filter.cofinite`; a single omitted characteristic $`p` is discharged by
{forward_lean}`Filter.eventually_cofinite_ne p`.

Nothing about elliptic curves appears here, and none is proved: the matrix data is a *hypothesis*
throughout. The intended instance — where $`D` is the degree of $`r \pi - s` for the $`q`-power
Frobenius $`\pi`, and $`M` is its matrix on the $`\mathcal{l}`-torsion — is what makes the
conclusion the Hasse quadratic form, but supplying that instance is the work of the Weil pairing and
is not done here.

Two forms of the hypothesis are provided, because a Weil pairing supplies determinants rather than
traces: one taking $`\operatorname{trace}(M) = t` directly, and one taking
$`\det(1 - M) = q + 1 - t`, from which the trace is read off.

## Main results

* {forward (full := TauCeti.Matrix.eq_quadratic_form_of_det_trace)}`eq_quadratic_form_of_det_trace`:
  from per-prime data with $`\det` and {tactic}`trace`.
* {forward (full := TauCeti.Matrix.eq_quadratic_form_of_det_det_one_sub)}`eq_quadratic_form_of_det_det_one_sub`:
  the same from $`\det` data alone. When the realised integer is non-negative — as a degree is —
  non-negativity of the form follows by rewriting, the equality
  {forward}`TauCeti.Matrix.eq_quadratic_form_of_det_trace` applied to h, rewritten into hD; that is
  left to consumers rather than exported as a corollary.

## Provenance

Ported from the AINTLIB HasseWeil project (Apache-2.0), revision 513e83879e2f, file
HasseWeil/WeilPairing/Reduction.lean, declarations the source's theorem deriving the degree from
Frobenius-matrix data, its Frobenius determinant congruence lemma and its theorem deriving the
degree from Frobenius determinant data.

Four deviations. The source's per-prime hypotheses exclude a single prime $`p`; here they are
required only for all but finitely many primes. The source's fourth declaration, the non-negativity
of the quadratic form from Frobenius-matrix data, is *not* reproduced: it is a one-line
{name}`Eq.subst` transport of the equality theorem above it that repeats the whole matrix-data
interface to do so, which is why the Main results section above leaves that step to consumers. The
source's conditional version of the $`2 \times 2` pencil determinant lemma takes $`\det(M) = q` and
$`\operatorname{trace}(M) = t` as hypotheses; TauCeti already has the unconditional
{name (full := TauCeti.Matrix.det_smul_sub_smul_one_fin_two)}`Matrix.det_smul_sub_smul_one_fin_two`
(merged as #2328), so that lemma is used and the hypotheses are substituted at the call site.
Likewise the source's {name (full := Matrix.det_one_sub_fin_two)}`det_one_sub_fin_two` is TauCeti's
{name}`Matrix.det_one_sub_fin_two`. The names say what is concluded rather than naming the
elliptic-curve instance, since no curve occurs in any statement.
-/

public section

open Matrix TauCeti.Matrix

namespace TauCeti.Matrix

variable {ℓ : ℕ} {q t D r s : ℤ}

/-- *The per-prime congruence.* If {lean}`M` has determinant {lean}`q`, trace {lean}`t`, and the
pencil $`r \cdot M - s \cdot 1` has determinant {lean}`D`, then {lean}`D` agrees with
$`q \cdot r^2 - t \cdot (r \cdot s) + s^2` modulo {lean}`ℓ`. -/
theorem intCast_eq_quadratic_form_of_det_trace {M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)}
    (hdet : M.det = (q : ZMod ℓ)) (htrace : M.trace = (t : ZMod ℓ))
    (hpencil : ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    (D : ZMod ℓ) = ((q * r ^ 2 - t * (r * s) + s ^ 2 : ℤ) : ZMod ℓ) := by
  rw [← hpencil, det_smul_sub_smul_one_fin_two, hdet, htrace]
  push_cast
  ring

/-- *The per-prime congruence, from determinants alone.* A Weil pairing supplies determinants
rather than traces, so the trace hypothesis is replaced by {lean}`(1 - M).det = q + 1 - t`. -/
theorem intCast_eq_quadratic_form_of_det_det_one_sub {M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)}
    (hdet : M.det = (q : ZMod ℓ)) (hdetOneSub : (1 - M).det = ((q + 1 - t : ℤ) : ZMod ℓ))
    (hpencil : ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    (D : ZMod ℓ) = ((q * r ^ 2 - t * (r * s) + s ^ 2 : ℤ) : ZMod ℓ) := by
  refine intCast_eq_quadratic_form_of_det_trace hdet ?_ hpencil
  -- The trace is read off the two determinants, as `det (1 - M) = 1 - trace M + det M`.
  have h := det_one_sub_fin_two M
  rw [hdetOneSub, hdet] at h
  push_cast at h
  linear_combination h

/-- *The quadratic form is forced.* If for all but finitely many primes $`\mathcal{l}` the integer
{lean}`D` is realised modulo $`\mathcal{l}` as the pencil determinant of a $`2 \times 2` matrix with
determinant {lean}`q` and trace {lean}`t`, then $`D = q \cdot r^2 - t \cdot (r \cdot s) + s^2` as
integers. -/
theorem eq_quadratic_form_of_det_trace
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → ∃ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
      M.det = (q : ZMod ℓ) ∧ M.trace = (t : ZMod ℓ) ∧
        ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    D = q * r ^ 2 - t * (r * s) + s ^ 2 :=
  Int.eq_of_eventually_prime_intCast_eq <| h.mono fun _ hM hℓ ↦
    let ⟨_, hdet, htrace, hpencil⟩ := hM hℓ
    intCast_eq_quadratic_form_of_det_trace hdet htrace hpencil

/-- *The quadratic form is forced, from determinants alone.* -/
theorem eq_quadratic_form_of_det_det_one_sub
    (h : ∀ᶠ ℓ : ℕ in Filter.cofinite, ℓ.Prime → ∃ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ),
      M.det = (q : ZMod ℓ) ∧ (1 - M).det = ((q + 1 - t : ℤ) : ZMod ℓ) ∧
        ((r : ZMod ℓ) • M - (s : ZMod ℓ) • 1).det = (D : ZMod ℓ)) :
    D = q * r ^ 2 - t * (r * s) + s ^ 2 :=
  Int.eq_of_eventually_prime_intCast_eq <| h.mono fun _ hM hℓ ↦
    let ⟨_, hdet, hdetOneSub, hpencil⟩ := hM hℓ
    intCast_eq_quadratic_form_of_det_det_one_sub hdet hdetOneSub hpencil

end TauCeti.Matrix
