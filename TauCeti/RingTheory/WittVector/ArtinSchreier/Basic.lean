/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.WittVector.PadicConstants

import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.RingTheory.WittVector.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar Artin–Schreier–Witt equations

Let $`k` be a perfect ring of characteristic $`p` that is absolutely integrally closed: every monic
polynomial of positive degree over $`k` has a root in $`k`
({name}`TauCeti.IsAbsolutelyIntegrallyClosed`). Examples are algebraically closed fields of
characteristic $`p` and the tilt $`O_C^\flat` of the valuation ring of a complete algebraically
closed nonarchimedean field $`C` in which $`p` is topologically nilpotent
({name (scope := "TauCeti.RingTheory.Perfectoid.UniformTilt.IsAlgClosed")}`PreTilt.instIsAbsolutelyIntegrallyClosed`).
Then every equation $`\varphi(y) - s \cdot y = a` has a solution in $`W(k)` and modulo every power
of $`p`; for $`k = O_C^\flat` and $`s = \xi^n` this solves $`\varphi(c) - \xi^n \cdot c = x` in
$`A_{\inf} = W(O_C^\flat)`. Over a perfect domain the kernel of $`\varphi - 1` at finite level is
the canonical copy of $`\mathbb{Z}/p^n`. These are the scalar equations used in integral Frobenius
descent.

## Provenance

{forward}`WittVector.surjective_map_sub_mul_map` and
{forward}`WittVector.surjective_frobenius_sub_mul` are adapted from the source's Witt-vector lemma
solving $`W(F)(b) - s \cdot W(G)(b) = a` and the source's Artin–Schreier–Witt lemma (file
src/Lib/PadicHodge/PeriodRings/Ainf.lean) in grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic, PBC). The lifting step is the adic surjectivity criterion
{name}`TauCeti.WittVector.surjective_of_surjective_constantCoeff_comp`; the finite-level exact
sequence is developed here using the canonical p-adic constants. The generalisation to absolutely
integrally closed perfect rings follows grh-lean: the polynomial-root step follows the source's
polynomial-root lemma for absolutely integrally closed rings (file
src/Lib/General/Algebra/AbsIntegrallyClosed.lean), taking the root from
{name}`TauCeti.IsAbsolutelyIntegrallyClosed.exists_root`. The application to
$`\varphi(c) - \xi^n \cdot c = x` in $`A_{\inf}` follows the source's lemma solving
$`\varphi(c) - \xi^n \cdot c = x` in $`A_{\inf}` (file src/Lib/PadicHodge/PeriodRings/Ainf.lean).

## References

* P. Scholze and J. Weinstein, _Berkeley lectures on p-adic geometry_ (2020),
  Theorem 12.3.4 and its proof, for the integral Frobenius descent application.
-/

public section

noncomputable section

open scoped Polynomial

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- Over a perfect ring of characteristic {lean}`p`, the map $`b \mapsto W(F)(b) - s \cdot W(G)(b)`
is surjective on $`W(k)` whenever $`x \mapsto F(x) - s_0 \cdot G(x)` is surjective on {lean}`k`,
where $`s_0` is the constant coefficient of {lean}`s`. -/
theorem surjective_map_sub_mul_map (s : WittVector p k) (F G : k →+* k)
    (h : Function.Surjective fun x ↦ F x - constantCoeff s * G x) :
    Function.Surjective fun b : WittVector p k ↦ map F b - s * map G b := by
  refine TauCeti.WittVector.surjective_of_surjective_constantCoeff_comp
    ((map F).toAddMonoidHom - (AddMonoidHom.mulLeft s).comp (map G).toAddMonoidHom) fun y ↦ ?_
  obtain ⟨t, ht⟩ := h y
  refine ⟨teichmuller p t, ?_⟩
  simp only [Function.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp,
    AddMonoidHom.coe_mulLeft, map_sub, map_mul]
  simpa using ht

/-- Every scalar Artin–Schreier–Witt equation $`\varphi(y) - s \cdot y = a` is solvable over a
perfect ring of characteristic {lean}`p` in which every monic polynomial of positive degree has a
root, for instance an algebraically closed field, or the tilt $`O_C^\flat` of the valuation ring of
a complete algebraically closed nonarchimedean field $`C` in which {lean}`p` is topologically
nilpotent. -/
theorem surjective_frobenius_sub_mul [TauCeti.IsAbsolutelyIntegrallyClosed k]
    (s : WittVector p k) :
    Function.Surjective fun y : WittVector p k ↦ frobenius y - s * y := by
  classical
  -- the instance needed by `Polynomial.isMonicOfDegree_X_pow` below
  have := CharP.nontrivial_of_char_ne_one (R := k) (Fact.out : p.Prime).ne_one
  rw [frobenius_eq_map_frobenius]
  apply surjective_map_sub_mul_map s (_root_.frobenius k p) (RingHom.id k)
  intro a
  -- a root of the monic polynomial `X ^ p - s₀ X - a` of degree `p` solves the equation mod `p`
  let P : k[X] := Polynomial.X ^ p - (Polynomial.C (constantCoeff s) * Polynomial.X +
    Polynomial.C a)
  have hP : P.IsMonicOfDegree p :=
    (Polynomial.isMonicOfDegree_X_pow k p).sub
      (Polynomial.natDegree_linear_le.trans_lt (Fact.out : p.Prime).one_lt)
  obtain ⟨x, hx⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_root P hP.monic
    (hP.natDegree_eq ▸ (Fact.out : p.Prime).pos)
  exact ⟨x, by
    simpa [P, Polynomial.IsRoot, frobenius_def, sub_eq_zero, sub_add_eq_sub_sub] using hx⟩

end WittVector

namespace TauCeti.WittVector

open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]

local notation "W" => _root_.WittVector p k

/-- The additive Artin–Schreier–Witt operator $`\varphi - 1` on $`W(k)/p^n`. -/
def artinSchreierMod (n : ℕ) :
    W ⧸ Ideal.span {(p : W) ^ n} →+ W ⧸ Ideal.span {(p : W) ^ n} :=
  (frobeniusMod p k n).toAddMonoidHom - AddMonoidHom.id _

/-- The finite Artin–Schreier–Witt operator is Frobenius minus the identity. -/
@[simp]
theorem artinSchreierMod_apply (n : ℕ) (x : W ⧸ Ideal.span {(p : W) ^ n}) :
    artinSchreierMod (p := p) (k := k) n x = frobeniusMod p k n x - x := (rfl)

variable {p k} [CharP k p] [PerfectRing k p]

/-- In a perfect domain, every Frobenius-fixed class modulo $`p^n` is a finite constant. -/
theorem frobeniusMod_eq_self_iff [IsDomain k] (n : ℕ)
    (x : W ⧸ Ideal.span {(p : W) ^ n}) :
    frobeniusMod p k n x = x ↔ x ∈ Set.range (constantsMod p k n) := by
  constructor
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hx
    have hcoeff : ∀ i < n, (frobenius x).coeff i = x.coeff i := by
      rwa [frobeniusMod_mk, mk_eq_mk_iff_forall_coeff_eq] at hx
    let y : W := mk p (fun i ↦ if i < n then x.coeff i else 0)
    have hy : frobenius y = y := by
      rw [frobenius_eq_self_iff_forall_coeff]
      intro i
      by_cases hi : i < n
      · simpa [y, hi, coeff_frobenius_charP] using hcoeff i hi
      · simp [y, hi, (Fact.out : p.Prime).ne_zero]
    obtain ⟨z, hz⟩ := frobenius_eq_self_iff.mp hy
    refine ⟨PadicInt.toZModPow n z, ?_⟩
    rw [constantsMod_toZModPow, hz, mk_eq_mk_iff_forall_coeff_eq]
    intro i hi
    simp [y, hi]
  · rintro ⟨z, rfl⟩
    exact frobeniusMod_constantsMod p k n z

/-- The finite Artin–Schreier–Witt sequence is exact at $`W(k)/p^n` over a perfect domain. -/
theorem exact_constantsMod_artinSchreierMod [IsDomain k] (n : ℕ) :
    Function.Exact (constantsMod p k n) (artinSchreierMod (p := p) (k := k) n) := by
  intro x
  simpa only [artinSchreierMod_apply, sub_eq_zero] using frobeniusMod_eq_self_iff n x

end TauCeti.WittVector

namespace WittVector

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

/-- Over a perfect ring of characteristic {lean}`p` in which every monic polynomial of positive
degree has a root, every scalar equation remains solvable after reduction modulo any power of
{lean}`p`. -/
theorem surjective_frobeniusMod_sub_mul {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    [TauCeti.IsAbsolutelyIntegrallyClosed k]
    (n : ℕ) (s : _root_.WittVector p k ⧸ Ideal.span {(p : _root_.WittVector p k) ^ n}) :
    Function.Surjective fun y ↦ frobeniusMod p k n y - s * y := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, hy⟩ := _root_.WittVector.surjective_frobenius_sub_mul s a
  exact ⟨Ideal.Quotient.mk _ y, by simp [← map_mul, ← map_sub, hy]⟩

end WittVector

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

/-- Over a perfect ring of characteristic {lean}`p` in which every monic polynomial of positive
degree has a root, the finite Artin–Schreier–Witt operator is surjective. Over an algebraically
closed field this completes $`0 \to \mathbb{Z}/p^n \to W(k)/p^n \to W(k)/p^n \to 0`. -/
theorem artinSchreierMod_surjective {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    [IsAbsolutelyIntegrallyClosed k] (n : ℕ) :
    Function.Surjective (artinSchreierMod (p := p) (k := k) n) := by
  intro a
  obtain ⟨y, hy⟩ := _root_.WittVector.surjective_frobeniusMod_sub_mul (p := p) (k := k) n 1 a
  exact ⟨y, by simpa only [artinSchreierMod_apply, one_mul] using hy⟩

end TauCeti.WittVector
