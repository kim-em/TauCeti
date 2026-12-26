/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.TestRing

import Mathlib.Algebra.MvPolynomial.Rename
import TauCeti.RingTheory.AdicCompletion.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Solution-closed subrings and small-family factorization

When constructing covering test rings or covering families of $`p`-adic cells for a commutative ring
$`B`, the collection of all target rings is too large to form a product directly. A Skolem-style
subring closure cuts down every ring homomorphism $`\varphi` from $`B` to $`V` to a quotient of a
single fixed polynomial ring {name}`MvPolynomial` ({forward}`TauCeti.TestRing.SolutionName` $`B`)
$`B` living in the same universe as $`B`, while preserving divisibility, polynomial roots,
idempotent splitting, and principal adic completeness.

## Main definitions

* {forward}`TauCeti.TestRing.IsSolution`: encodes idempotent splitting ($`o = 0`), principal
  $`a(0)`-adic Cauchy limits ($`o = 1`), and polynomial roots ($`o = n + 2`).
* {forward}`TauCeti.TestRing.SolutionName`: formal Skolem terms over $`B`, living in the same
  universe as $`B`.
* {forward}`TauCeti.TestRing.IsSolutionClosed`: injective ring homomorphisms whose image is closed
  under solvable {forward (full := TauCeti.TestRing.IsSolution)}`IsSolution` equations.

## Main results

* {forward}`TauCeti.TestRing.isSolution_zero_iff`,
  {forward (full := TauCeti.TestRing.isSolution_one_iff)}`isSolution_one_iff`, and
  {forward (full := TauCeti.TestRing.isSolution_add_two_iff)}`isSolution_add_two_iff`:
  {attr}`@[simp]` characterizations of the three equation families of
  {forward (full := TauCeti.TestRing.IsSolution)}`IsSolution`.
* {forward}`TauCeti.TestRing.exists_isSolutionClosed`: every ring homomorphism $`\varphi` from $`B`
  to $`V` extends to a ring homomorphism $`g` from {name}`MvPolynomial`
  ({forward}`TauCeti.TestRing.SolutionName` $`B`) $`B` to $`V` whose composite with
  {name}`MvPolynomial.C` is $`\varphi`, and
  {forward}`TauCeti.TestRing.IsSolutionClosed` of {name}`RingHom.kerLift` of $`g`.
* {forward}`TauCeti.TestRing.IsSolutionClosed.exists_eval_eq_zero`, {name}`map_dvd_iff`, and
  {forward (full := TauCeti.TestRing.IsSolutionClosed.sModEq_map_iff)}`sModEq_map_iff`: reflection
  of polynomial roots, divisibility, and principal-ideal-power congruences along a solution-closed
  homomorphism.
* {forward}`TauCeti.TestRing.IsSolutionClosed.isAbsolutelyIntegrallyClosed`,
  {forward (full := TauCeti.TestRing.IsSolutionClosed.isTestRing)}`isTestRing`,
  {forward (full := TauCeti.TestRing.IsSolutionClosed.preValuationRing)}`preValuationRing`,
  {forward (full := TauCeti.TestRing.IsSolutionClosed.valuationRing)}`valuationRing`, and
  {forward (full := TauCeti.TestRing.IsSolutionClosed.isAdicComplete)}`isAdicComplete`: descent of
  absolute integral closure, {forward_lean (ns := TauCeti.TestRing.IsSolutionClosed)}`IsTestRing`,
  {name}`PreValuationRing`, {name}`ValuationRing`, and principal {name}`IsAdicComplete`.

## References

* Adapted from grh-lean, https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
  PBC), files [src/Lib/Cohomology/Etale/FilteredLimits.lean][FilteredLimits]
  (New.Variety.Envelope.IsSolution,
  {forward (full := TauCeti.TestRing.SolutionName)}`SolutionName`,
  {forward (full := TauCeti.TestRing.IsSolutionClosed)}`IsSolutionClosed`,
  {forward (full := TauCeti.TestRing.exists_isSolutionClosed)}`exists_isSolutionClosed`,
  {forward (full := TauCeti.TestRing.IsSolutionClosed.map_dvd_iff)}`IsSolutionClosed.map_dvd_iff`,
  IsSolutionClosed.isTest) and [src/Lib/PadicComparison/Descent/TestCovers.lean][TestCovers]
  (New.Variety.isCell_of_isSolutionClosed). Generalized to arbitrary universes and to principal
  adic completeness at any element $`a : W`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FilteredLimits]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/FilteredLimits.lean
[TestCovers]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Descent/TestCovers.lean
-/

public section

namespace TauCeti.TestRing

universe u v w

/-- $`\operatorname{IsSolution}(a, x, o)` asserts that $`x : V` solves equation $`o` with
coefficient sequence $`a : \mathbb{N} \to V`:
* $`o = 0`: {lean}`x` is idempotent with {lean}`a 0 ∣ x * a 1` and {lean}`a 1 ∣ (1 - x) * a 0`;
* $`o = 1`: $`a 0^n \mid a (n + 1) - x` for all $`n : \mathbb{N}`;
* $`o = n + 2`: $`\sum_{k \in \operatorname{range}(n)} a(k) x^k = 0`. -/
def IsSolution {V : Type w} [CommRing V] (a : ℕ → V) (x : V) : ℕ → Prop
  | 0 => IsIdempotentElem x ∧ a 0 ∣ x * a 1 ∧ a 1 ∣ (1 - x) * a 0
  | 1 => ∀ n : ℕ, a 0 ^ n ∣ a (n + 1) - x
  | n + 2 => ∑ k ∈ Finset.range n, a k * x ^ k = 0

/-- Characterization of {name}`IsSolution` at index $`0` (idempotent splitting). -/
@[simp]
theorem isSolution_zero_iff {V : Type w} [CommRing V] (a : ℕ → V) (x : V) :
    IsSolution a x 0 ↔ IsIdempotentElem x ∧ a 0 ∣ x * a 1 ∧ a 1 ∣ (1 - x) * a 0 :=
  Iff.rfl

/-- Characterization of {name}`IsSolution` at index $`1` (principal {lean}`a 0`-adic Cauchy limit).
-/
@[simp]
theorem isSolution_one_iff {V : Type w} [CommRing V] (a : ℕ → V) (x : V) :
    IsSolution a x 1 ↔ ∀ n : ℕ, a 0 ^ n ∣ a (n + 1) - x :=
  Iff.rfl

/-- Characterization of {name}`IsSolution` at index $`n + 2` (polynomial root equation). -/
@[simp]
theorem isSolution_add_two_iff {V : Type w} [CommRing V] (a : ℕ → V) (x : V) (n : ℕ) :
    IsSolution a x (n + 2) ↔ ∑ k ∈ Finset.range n, a k * x ^ k = 0 :=
  Iff.rfl

/-- Formal Skolem names for solutions over {lean}`B`: each term records an equation index $`o` and a
sequence of coefficient polynomials over {lean}`B` in finitely many previously named variables.
Crucially {lean}`SolutionName B` stays in the same universe as {lean}`B`. -/
inductive SolutionName (B : Type u) [CommSemiring B] : Type u
  /-- Name for a solution of equation {lean}`o` whose $`k`-th coefficient is $`P(k)` evaluated at
  $`t(k)`. -/
  | op (o : ℕ) (n : ℕ → ℕ) (P : ∀ k : ℕ, MvPolynomial (Fin (n k)) B)
      (t : ∀ k : ℕ, Fin (n k) → SolutionName B)

/-- A ring homomorphism {lean}`g : W →+* V` is _solution-closed_ if it is injective and every
{name}`IsSolution` equation with coefficients in $`g(W)` that has a solution in {lean}`V` already
has a solution in $`g(W)`. -/
structure IsSolutionClosed {W : Type v} {V : Type w} [CommRing W] [CommRing V]
    (g : W →+* V) : Prop where
  /-- The homomorphism {lean}`g` is injective. -/
  injective : Function.Injective g
  /-- Every solvable {name}`IsSolution` equation with coefficients in $`g(W)` has a solution in
  {lean}`W`. -/
  exists_solution (o : ℕ) (a : ℕ → W) :
    (∃ x : V, IsSolution (g ∘ a) x o) → ∃ x : W, IsSolution (g ∘ a) (g x) o

/-- Every ring homomorphism {lean}`φ : B →+* V` extends to a homomorphism $`g` from the polynomial
ring {lean}`MvPolynomial (SolutionName B) B` over {lean}`B` such that {name}`RingHom.kerLift` of
$`g` is solution-closed. -/
theorem exists_isSolutionClosed {B : Type u} {V : Type w} [CommRing B] [CommRing V]
    (φ : B →+* V) :
    ∃ g : MvPolynomial (SolutionName B) B →+* V,
      g.comp MvPolynomial.C = φ ∧ IsSolutionClosed g.kerLift := by
  let val : SolutionName B → V :=
    SolutionName.rec fun o _ P _ v ↦ Classical.epsilon fun x ↦
      IsSolution (fun k ↦ (P k).eval₂ φ (v k)) x o
  refine ⟨MvPolynomial.eval₂Hom φ val, by ext; simp,
    RingHom.kerLift_injective _, fun o ↦ ?_⟩
  refine Ideal.Quotient.mk_surjective.comp_left.forall.mpr fun a h_sol ↦ ?_
  choose n t _ P hP using fun k ↦ (a k).exists_fin_rename
  refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X (.op o n P t)), ?_⟩
  have h_eq : (fun k ↦ (P k).eval₂ φ (val ∘ t k)) = (MvPolynomial.eval₂Hom φ val).kerLift ∘
      (Ideal.Quotient.mk _ ∘ a) := by
    funext k
    simp only [Function.comp_apply, RingHom.kerLift_mk, MvPolynomial.coe_eval₂Hom]
    rw [hP k, MvPolynomial.eval₂_rename]
  have h_sol' : ∃ x : V, IsSolution (fun k ↦ (P k).eval₂ φ (val ∘ t k)) x o := by
    simpa only [h_eq] using h_sol
  -- By the `SolutionName.rec` computation rule, `val (.op o n P t)` is the chosen `epsilon`.
  have hval : val (.op o n P t) =
      Classical.epsilon fun x ↦ IsSolution (fun k ↦ (P k).eval₂ φ (val ∘ t k)) x o := rfl
  simp only [RingHom.kerLift_mk, MvPolynomial.eval₂Hom_X', hval]
  rw [← h_eq]
  exact Classical.epsilon_spec h_sol'

namespace IsSolutionClosed

variable {W : Type v} {V : Type w} [CommRing W] [CommRing V] {g : W →+* V}

/-- If a polynomial over {lean}`W` has a root in {lean}`V`, then it already has a root in {lean}`W`.
-/
theorem exists_eval_eq_zero (h : IsSolutionClosed g) (P : Polynomial W) :
    (∃ x : V, P.eval₂ g x = 0) → ∃ w : W, P.eval w = 0 := by
  rintro ⟨x, hx⟩
  obtain ⟨w, hw⟩ := h.exists_solution (P.natDegree + 1 + 2) P.coeff
    ⟨x, by simpa [Polynomial.eval₂_eq_sum_range] using hx⟩
  rw [isSolution_add_two_iff] at hw
  refine ⟨w, (P.eval_eq_sum_range w).trans (h.injective ?_)⟩
  simpa using hw

/-- A solution-closed ring homomorphism reflects divisibility: {lean}`g x ∣ g y ↔ x ∣ y`. -/
theorem map_dvd_iff (h : IsSolutionClosed g) {x y : W} : g x ∣ g y ↔ x ∣ y := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, map_dvd g⟩
  obtain ⟨z, hz⟩ := h.exists_eval_eq_zero (Polynomial.C x * Polynomial.X - Polynomial.C y)
    ⟨c, by simp [hc]⟩
  exact ⟨z, (sub_eq_zero.mp (by simpa using hz)).symm⟩

/-- Absolute integral closure descends along a solution-closed ring homomorphism. -/
theorem isAbsolutelyIntegrallyClosed (h : IsSolutionClosed g) [IsAbsolutelyIntegrallyClosed V] :
    IsAbsolutelyIntegrallyClosed W where
  exists_root P hP hdeg := by
    obtain _ | _ := subsingleton_or_nontrivial V
    · have : Subsingleton W := h.injective.subsingleton
      exact absurd hdeg (by simp [Polynomial.natDegree_of_subsingleton])
    obtain ⟨x, hx⟩ := IsAbsolutelyIntegrallyClosed.exists_root (P.map g) (hP.map g)
      (by rwa [hP.natDegree_map])
    exact h.exists_eval_eq_zero P ⟨x, by rwa [← Polynomial.eval_map]⟩

/-- The test-ring property ({name}`IsTestRing`) descends along a solution-closed ring homomorphism.
-/
theorem isTestRing (h : IsSolutionClosed g) [IsTestRing V] : IsTestRing W where
  toIsAbsolutelyIntegrallyClosed := h.isAbsolutelyIntegrallyClosed
  toIsReduced := isReduced_of_injective g h.injective
  exists_isIdempotentElem_dvd_mul x y := by
    obtain ⟨e, he⟩ := h.exists_solution 0 (fun k ↦ if k = 0 then x else y)
      (by simpa using IsTestRing.exists_isIdempotentElem_dvd_mul (g x) (g y))
    rw [isSolution_zero_iff] at he
    obtain ⟨he_idem, h_dvd_x, h_dvd_y⟩ := he
    exact ⟨e, h.injective ((map_mul g e e).trans he_idem.eq),
      by simpa [← h.map_dvd_iff] using h_dvd_x,
      by simpa [← h.map_dvd_iff] using h_dvd_y⟩

/-- Total divisibility ({name}`PreValuationRing`) descends along a solution-closed ring
homomorphism. -/
theorem preValuationRing (h : IsSolutionClosed g) [PreValuationRing V] : PreValuationRing W where
  cond' x y := by
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond (g x) (g y)
    · obtain ⟨z, hz⟩ := h.map_dvd_iff.mp ⟨c, hc.symm⟩
      exact ⟨z, Or.inl hz.symm⟩
    · obtain ⟨z, hz⟩ := h.map_dvd_iff.mp ⟨c, hc.symm⟩
      exact ⟨z, Or.inr hz.symm⟩

/-- Being a valuation ring descends along a solution-closed ring homomorphism. -/
theorem valuationRing (h : IsSolutionClosed g) [IsDomain V] [ValuationRing V] :
    haveI : IsDomain W := h.injective.isDomain
    ValuationRing W :=
  have : IsDomain W := h.injective.isDomain
  { toPreValuationRing := h.preValuationRing }

/-- A solution-closed ring homomorphism reflects congruences modulo powers of a principal ideal. -/
theorem sModEq_map_iff (h : IsSolutionClosed g) {a x y : W} {n : ℕ} :
    g x ≡ g y [SMOD (Ideal.span {g a} ^ n • ⊤ : Submodule V V)] ↔
      x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule W W)] := by
  rw [sModEq_span_singleton_pow_iff, sModEq_span_singleton_pow_iff, ← map_pow, ← map_sub,
    h.map_dvd_iff]

/-- Principal adic completeness descends along a solution-closed ring homomorphism: if {lean}`V` is
{lean}`(g a)`-adically complete, then {lean}`W` is {lean}`a`-adically complete. -/
theorem isAdicComplete (h : IsSolutionClosed g) {a : W} [hV : IsAdicComplete (Ideal.span {g a}) V] :
    IsAdicComplete (Ideal.span {a}) W where
  haus' x hx := by
    refine (map_eq_zero_iff g h.injective).mp (hV.haus' (g x) fun n ↦ ?_)
    rw [← map_zero g, h.sModEq_map_iff]
    exact hx n
  prec' f hf := by
    have h_cauchy {m n : ℕ} (hle : m ≤ n) :
        g (f m) ≡ g (f n) [SMOD (Ideal.span {g a} ^ m • ⊤ : Submodule V V)] :=
      h.sModEq_map_iff.mpr (hf hle)
    let seq : ℕ → W := fun n ↦ n.casesOn a f
    have h_lim : ∃ x : V, IsSolution (g ∘ seq) x 1 := by
      simpa [seq, ↓sModEq_span_singleton_pow_iff] using hV.prec' (g ∘ f) h_cauchy
    obtain ⟨x, hx⟩ := h.exists_solution 1 seq h_lim
    rw [isSolution_one_iff] at hx
    refine ⟨x, fun n ↦ h.sModEq_map_iff.mp ?_⟩
    rw [sModEq_span_singleton_pow_iff]
    simpa [seq] using hx n

end IsSolutionClosed

end TauCeti.TestRing
