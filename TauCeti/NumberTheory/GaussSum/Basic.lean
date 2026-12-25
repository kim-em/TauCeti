/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Algebra.CharP.Quotient
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gauss sums over finite fields and finite rings

This file extends Mathlib's theory of Gauss sums $`g(\chi, \psi)` in
{module}`Mathlib.NumberTheory.GaussSum`: writing a Gauss sum as a sum over the units
({forward}`MulChar.gaussSum_eq_sum_units`), pushing it along a ring homomorphism of the coefficients
({forward}`MulChar.gaussSum_ringHomComp`, the counterpart of
{name (scope := "Mathlib.NumberTheory.JacobiSum.Basic")}`jacobiSum_ringHomComp`), and four
properties over finite fields and rings of prime characteristic.

Let $`\chi` be a nontrivial multiplicative character and $`\psi` a primitive additive character,
both with complex values. Mathlib's {name}`gaussSum_mul_gaussSum_eq_card` computes
$`g(\chi, \psi) g(\chi^{-1}, \psi^{-1}) = \#F`, and {name}`star_gaussSum_eq` identifies
$`g(\chi^{-1}, \psi^{-1})` with the complex conjugate of $`g(\chi, \psi)`. Together they give the
classical absolute value $`|g(\chi, \psi)| = \sqrt{\#F}`.

Over a finite commutative ring $`R` that is not a field the same absolute value holds once the
shifted sums $`g(\chi, x \mapsto \psi(b \cdot x))` are $`\chi^{-1} b` times $`g(\chi, \psi)` for
every $`b`, nonunits included. For a unit $`b` this is Mathlib's {name}`gaussSum_mulShift_eq`; for a
nonunit $`b` it says that the shifted sum vanishes, which follows from a unit $`u` with
$`b \cdot (u - 1) = 0` and $`\chi u \ne 1`. Such units exist when $`\chi` is primitive: for
Dirichlet characters, and for the residue characters of Hecke characters of a number field.

Let $`l` be a prime and $`\chi` a character with $`\chi^l = 1`, with values in a domain $`R`.
Raising to the $`l`-th power is additive modulo $`l`, so
$`g(\chi, \psi)^l \equiv g(\chi^l, \psi^l) = g(1, \psi^l) \equiv -1` modulo $`l R` as soon as
$`\psi^l` is nontrivial. This is the congruence behind $`\Phi(P) \equiv -1 (\operatorname{mod}(l))`
for the $`l`-th power $`\Phi(P)` of the Gauss sum of the $`l`-th power residue character.

If instead the coefficients have characteristic $`p`, then raising to the power $`q = p^n` is
additive, so $`g(\chi, \psi)^q = g(\chi^q, \psi^q)`; when $`\chi^q = \chi` and $`q` is invertible in
$`F`, reindexing gives $`g(\chi, \psi)^q = \chi^{-1} (q) g(\chi, \psi)`. Read modulo a prime of
residue characteristic $`p`, this computes the power residue symbol of $`\Phi(P)` at a second prime.

If $`F` has characteristic $`p` and $`\psi` is invariant under the Frobenius $`x \mapsto x^p`, as
every additive character factoring through the trace to $`\mathbb{F}_p` is
({forward}`TauCeti.apply_pow_char_of_trace`), then reindexing the Gauss sum by the Frobenius gives
$`g(\chi^p, \psi) = g(\chi, \psi)`.

## Main results

* {forward}`MulChar.gaussSum_eq_sum_units`: $`g(\chi, \psi) = \sum_{x \in R^x} \chi(x) \psi(x)`, as
  $`\chi` vanishes off the units.
* {forward}`TauCeti.norm_gaussSum_of_mul_gaussSum_inv_eq`: $`\|g(\chi, \psi)\| = \sqrt{n}` when
  $`g(\chi, \psi) g(\chi^{-1}, \psi^{-1}) = n`.
* {forward}`TauCeti.norm_gaussSum`: $`\|g(\chi, \psi)\| = \sqrt{\#F}`.
* {forward}`MulChar.norm_gaussSum_inv`: $`\|g(\chi^{-1}, \psi)\| = \|g(\chi, \psi)\|` for complex
  characters of a finite ring.
* {forward}`TauCeti.gaussSum_ne_zero`: $`g(\chi, \psi) \ne 0` for every $`\chi` when $`\psi` is
  primitive and $`\#F \ne 0` in the coefficients.
* {forward}`TauCeti.sum_prod_eq_prod_gaussSum`, {forward}`TauCeti.sum_prod_neg_eq_prod_gaussSum`: a
  sum over $`A^{\iota}` of products of one-variable factors $`\psi(\pm x_i) \chi_i(x_i)` is a
  product of Gauss sums.
* {forward}`MulChar.gaussSum_mulShift_eq_zero_of_mul_sub_one_eq_zero`: the Gauss sum against a shift
  $`x \mapsto \psi(b \cdot x)` vanishes if $`b \cdot (u - 1) = 0` for a unit $`u` with
  $`\chi u \ne 1`.
* {forward}`MulChar.gaussSum_mulShift_eq_inv_mul_gaussSum`:
  $`g(\chi, x \mapsto \psi(b \cdot x)) = \chi^{-1}(b) \cdot g(\chi, \psi)` for every $`b` when the
  characters take values in an integral domain and $`\chi` is primitive, that is, nontrivial on some
  unit $`1 + c \cdot a` for each $`a \ne 0`.
* {forward}`MulChar.sum_gaussSum_mulShift`: the sum over all shift parameters factors as
  $`\left(\sum_x \chi(x)\right) \cdot \sum_a \psi(a)`.
* {forward}`MulChar.gaussSum_mulShift_eq_ite`: over a finite field the usual shift formula extends
  to zero, with a single exceptional value for the trivial multiplicative character.
* {forward}`TauCeti.gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift` and
  {forward}`TauCeti.norm_gaussSum_of_forall_mulShift`:
  $`g(\chi, \psi) g(\chi^{-1}, \psi^{-1}) = \#R` and $`\|g(\chi, \psi)\| = \sqrt{\#R}` over a finite
  ring, when the shifted sums are proportional to $`\chi^{-1}`.
* {forward}`TauCeti.gaussSum_pow_modEq_neg_one`: $`g(\chi, \psi)^l \equiv -1 \pmod{l}` when
  $`\chi^l = 1` and $`\psi^l \ne 1`.
* {forward}`TauCeti.gaussSum_pow_char_pow`: $`g(\chi, \psi)^q = \chi^{-1} (q) g(\chi, \psi)` when
  the coefficients have characteristic $`p`, $`q = p^n` and $`\chi^q = \chi`.
* {forward}`TauCeti.apply_pow_char_of_trace`: $`\psi (x^p) = \psi x` when $`\psi` factors through
  the trace to $`\mathbb{F}_p`.
* {forward}`MulChar.gaussSum_ringHomComp`: $`g(f \circ \chi, f \circ \psi) = f (g(\chi, \psi))` for
  a ring homomorphism $`f` of the coefficients.
* {forward}`TauCeti.map_gaussSum_of_compAddChar_eq_pow`:
  $`\sigma (g(\chi, \psi)) = \chi'^{-1} (c) g(\chi', \psi)` if a ring endomorphism $`\sigma` of the
  coefficients satisfies $`\sigma \circ \chi = \chi'` and $`\sigma \circ \psi = \psi^c`, and $`c` is
  a unit.
* {forward}`MulChar.gaussSum_pow_eq_sum`:
  $`g(\chi, \psi)^k = \sum_{x : \operatorname{Fin}(k) \to R} \chi\left(\prod_i x_i\right) \psi\left(\sum_i x_i\right)`.
* {forward}`MulChar.gaussSum_pow_char_left`: $`g(\chi^p, \psi) = g(\chi, \psi)` when
  $`\psi (x^p) = \psi x`.

## References

* K. Ireland and M. Rosen, _A Classical Introduction to Modern Number Theory_, Chapter 8, §2,
  Proposition 8.2.2, and Chapter 14, §5.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F]

/-- *The absolute value of a complex Gauss sum from its product with the conjugate sum.* If
$`g(\chi, \psi) g(\chi^{-1}, \psi^{-1}) = n` for characters of a finite ring {lean}`R` with values
in $`\mathbb{C}`, then $`\|g(\chi, \psi)\| = \sqrt{n}`, as $`g(\chi^{-1}, \psi^{-1})` is the complex
conjugate of $`g(\chi, \psi)`. -/
theorem norm_gaussSum_of_mul_gaussSum_inv_eq {R : Type*} [CommRing R] [Fintype R]
    {χ : MulChar R ℂ} {ψ : AddChar R ℂ} {n : ℕ} (h : gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = n) :
    ‖gaussSum χ ψ‖ = √n := by
  rw [← star_gaussSum_eq, ← starRingEnd_apply, Complex.mul_conj'] at h
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact congrArg Real.sqrt (by exact_mod_cast h)

/-- *A complex Gauss sum has absolute value $`\sqrt{\#F}`.* If {lean}`χ` is a nontrivial
multiplicative character and {lean}`ψ` a primitive additive character of a finite field {lean}`F`,
both with values in $`\mathbb{C}`, then $`\|g(\chi, \psi)\| = \sqrt{\#F}`. -/
theorem norm_gaussSum {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = √(Fintype.card F) :=
  norm_gaussSum_of_mul_gaussSum_inv_eq (gaussSum_mul_gaussSum_eq_card hχ hψ)

/-- *Inverting the multiplicative character preserves the absolute value of a complex Gauss sum.*
For characters of a finite ring with values in $`\mathbb{C}`,
$`\|g(\chi^{-1}, \psi)\| = \|g(\chi, \psi)\|`, as
$`g(\chi^{-1}, \psi) = \chi(-1) \cdot \overline{g(\chi, \psi)}` and $`\chi (-1) = \pm1`. Mathlib's
{name (scope := "Mathlib.NumberTheory.LSeries.Nonvanishing")}`DirichletCharacter.norm_gaussSum_inv`
is the case of Dirichlet characters. -/
theorem _root_.MulChar.norm_gaussSum_inv {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R ℂ)
    (ψ : AddChar R ℂ) : ‖gaussSum χ⁻¹ ψ‖ = ‖gaussSum χ ψ‖ := by
  have h : ‖χ (-1)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, neg_one_sq, map_one]) two_ne_zero
  rw [gaussSum_inv_eq_conj, norm_mul, h, one_mul, Complex.norm_conj]

/-- *Gauss sums with a primitive additive character do not vanish.* Over a finite field {lean}`F`,
if {lean}`ψ` is primitive and $`\#F` is nonzero in the domain {lean}`R` of values, then
$`g(\chi, \psi) \ne 0` for every multiplicative character {lean}`χ`, the trivial one included, whose
Gauss sum is $`-1`. Mathlib's {name}`gaussSum_ne_zero_of_nontrivial` is the case of nontrivial
{lean}`χ`. -/
theorem gaussSum_ne_zero {R : Type*} [CommRing R] [IsDomain R] (h : (Fintype.card F : R) ≠ 0)
    (χ : MulChar F R) {ψ : AddChar F R} (hψ : ψ.IsPrimitive) : gaussSum χ ψ ≠ 0 := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · rw [gaussSum_one_left (by simpa using hψ one_ne_zero)]
    exact neg_ne_zero.mpr one_ne_zero
  · exact gaussSum_ne_zero_of_nontrivial h hχ hψ

/-- *A product of Gauss sums as one sum.* Over a finite ring {lean}`A`, the sum over $`A^{\iota}` of
the product of the one-variable factors $`\psi(x_i) \chi_i(x_i)` is the product of the Gauss sums
$`g(\chi_i, \psi)`. -/
theorem sum_prod_eq_prod_gaussSum {A R ι : Type*} [CommRing A] [Fintype A] [CommRing R]
    [Fintype ι] [DecidableEq ι] (ψ : AddChar A R) (χ : ι → MulChar A R) :
    ∑ x : ι → A, ∏ i, ψ (x i) * χ i (x i) = ∏ i, gaussSum (χ i) ψ := by
  rw [← Fintype.prod_sum (fun i z ↦ ψ z * χ i z)]
  simp [gaussSum, mul_comm]

/-- *A product of Gauss sums at $`-x` as one sum.* Over a finite ring {lean}`A`, the sum over
$`A^{\iota}` of the product of the one-variable factors $`\psi(-x_i) \chi_i(x_i)` is the product of
the $`\chi_i(-1) g(\chi_i, \psi)`. -/
theorem sum_prod_neg_eq_prod_gaussSum {A R ι : Type*} [CommRing A] [Fintype A] [CommRing R]
    [Fintype ι] [DecidableEq ι] (ψ : AddChar A R) (χ : ι → MulChar A R) :
    ∑ x : ι → A, ∏ i, ψ (-x i) * χ i (x i) = ∏ i, χ i (-1) * gaussSum (χ i) ψ := by
  rw [← Fintype.prod_sum (fun i z ↦ ψ (-z) * χ i z)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← gaussSum_inv_right, gaussSum]
  simp [AddChar.inv_apply, mul_comm]

/-- *The {lean}`l`-th power of a Gauss sum modulo {lean}`l`.* Let {lean}`l` be a prime, {lean}`χ` a
multiplicative character with $`\chi^l = 1` and {lean}`ψ` an additive character with $`\psi^l \ne 1`
of a finite field {lean}`F`, both with values in a domain {lean}`R`. Then
$`g(\chi, \psi)^l \equiv -1` modulo $`l R`. -/
theorem gaussSum_pow_modEq_neg_one {R : Type*} [CommRing R] [IsDomain R] {l : ℕ} [Fact l.Prime]
    {χ : MulChar F R} (hχ : χ ^ l = 1) {ψ : AddChar F R} (hψ : ψ ^ l ≠ 1) :
    gaussSum χ ψ ^ l ≡ -1 [SMOD Ideal.span {(l : R)}] := by
  by_cases hl : IsUnit (l : R)
  · rw [Ideal.span_singleton_eq_top.mpr hl]
    exact SModEq.top
  have := CharP.quotient R l hl
  -- In `R ⧸ l R`, of characteristic `l`, the `l`-th power of `g(χ, ψ)` is `g(χ ^ l, ψ ^ l)`.
  rw [SModEq.sub_mem, ← Ideal.Quotient.eq, ← gaussSum_one_left hψ, ← hχ, map_pow, gaussSum,
    gaussSum, map_sum, map_sum, sum_pow_char]
  simp only [map_mul, mul_pow, ← map_pow, ← MulChar.pow_apply' χ (Fact.out : l.Prime).ne_zero,
    _root_.pow_apply]

/-- *The Frobenius on a Gauss sum.* Let {lean}`R` have prime characteristic {lean}`p` and let
$`q = p^n` be invertible in the finite ring {lean}`A`. If the multiplicative character {lean}`χ`
satisfies $`\chi^q = \chi`, for instance because its order divides $`q - 1`, then
$`g(\chi, \psi)^q = \chi^{-1} (q) g(\chi, \psi)` for every additive character {lean}`ψ`. For a
quadratic character this is Mathlib's {name}`MulChar.IsQuadratic.gaussSum_frob_iter`. -/
theorem gaussSum_pow_char_pow {A : Type*} [CommRing A] [Fintype A] {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n : ℕ} {χ : MulChar A R} (hχ : χ ^ p ^ n = χ)
    (ψ : AddChar A R) (hq : IsUnit ((p : A) ^ n)) :
    gaussSum χ ψ ^ p ^ n = χ⁻¹ ((p : A) ^ n) * gaussSum χ ψ := by
  have h : gaussSum χ ψ ^ p ^ n = gaussSum χ (ψ ^ p ^ n) := by
    rw [gaussSum, gaussSum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, ← MulChar.pow_apply' χ (pow_ne_zero n (Fact.out : p.Prime).ne_zero), hχ,
      _root_.pow_apply]
  rw [h, AddChar.pow_mulShift, Nat.cast_pow, ← hq.unit_spec, gaussSum_mulShift_eq]

section FiniteRing

variable {R : Type*} [CommRing R] [Fintype R]

/-- *The product of a Gauss sum and its conjugate sum is $`\#R`* whenever the shifted Gauss sums are
proportional to $`\chi^{-1}`. Let {lean}`ψ` be a primitive additive character of the finite ring
{lean}`R`, and suppose that $`g(\chi, x \mapsto \psi(b \cdot x)) = \chi^{-1}(b) \cdot g(\chi, \psi)`
for every $`b \in R`, nonunits included. Then $`g(\chi, \psi) g(\chi^{-1}, \psi^{-1}) = \#R`. Over a
finite field this is Mathlib's {name}`gaussSum_mul_gaussSum_eq_card`; over {forward_lean}`ZMod n`
the hypothesis holds for primitive Dirichlet characters
({name (scope := "Mathlib.NumberTheory.DirichletCharacter.GaussSum")}`DirichletCharacter.gaussSum_mulShift_of_isPrimitive`).
-/
theorem gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift {R' : Type*} [CommRing R']
    [IsDomain R'] {χ : MulChar R R'} {ψ : AddChar R R'}
    (hχ : ∀ b, gaussSum χ (ψ.mulShift b) = χ⁻¹ b * gaussSum χ ψ) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = Fintype.card R := by
  classical
  simp only [gaussSum]
  rw [Finset.mul_sum]
  calc
    ∑ b, gaussSum χ ψ * (χ⁻¹ b * ψ⁻¹ b) = ∑ b, gaussSum χ (ψ.mulShift b) * ψ⁻¹ b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hχ b]
      ring
    _ = ∑ b, ∑ a, χ a * ψ (b * a) * ψ (-b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [gaussSum, AddChar.mulShift_apply, AddChar.inv_apply, Finset.sum_mul]
    _ = ∑ a, χ a * ∑ b, ψ (b * (a - 1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_assoc, ← ψ.map_add_eq_mul]
      congr 2
      ring
    _ = Fintype.card R := by
      simp_rw [AddChar.sum_mulShift _ hψ]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb
        simp [sub_eq_zero, hb]
      · simp

/-- *A complex Gauss sum has absolute value $`\sqrt{\#R}`* whenever the shifted Gauss sums are
proportional to $`\chi^{-1}`: if {lean}`ψ` is a primitive additive character of the finite ring
{lean}`R` and $`g(\chi, x \mapsto \psi(b \cdot x)) = \chi^{-1}(b) \cdot g(\chi, \psi)` for every
$`b \in R`, then $`\|g(\chi, \psi)\| = \sqrt{\#R}`. -/
theorem norm_gaussSum_of_forall_mulShift {χ : MulChar R ℂ} {ψ : AddChar R ℂ}
    (hχ : ∀ b, gaussSum χ (ψ.mulShift b) = χ⁻¹ b * gaussSum χ ψ) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = √(Fintype.card R) :=
  norm_gaussSum_of_mul_gaussSum_inv_eq (gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift hχ hψ)

end FiniteRing

omit [Fintype F] in
/-- An additive character factoring through the trace to $`\mathbb{F}_p` is invariant under the
Frobenius: if $`\psi(x) = g(\operatorname{Tr}(x))` for all {lean}`x`, then {lean}`ψ (x ^ p) = ψ x`.
-/
theorem apply_pow_char_of_trace {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {R : Type*} [Monoid R] {ψ : AddChar F R} {g : ZMod p → R}
    (hψ : ∀ x, ψ x = g (Algebra.trace (ZMod p) F x)) (x : F) :
    ψ (x ^ p) = ψ x := by
  by_cases hF : Finite F
  swap
  · -- an infinite field is not finite over `ZMod p`, so the trace vanishes
    have hb : ¬∃ s : Finset F, Nonempty (Module.Basis s (ZMod p) F) := by
      rintro ⟨s, ⟨b⟩⟩
      have := Module.Finite.of_basis b
      exact hF (Module.finite_of_finite (ZMod p))
    have h0 (y : F) : Algebra.trace (ZMod p) F y = 0 := by
      rw [Algebra.trace_eq_zero_of_not_exists_basis _ hb]
      rfl
    rw [hψ, hψ, h0, h0]
  have h : x ^ p = FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F x := by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  rw [hψ, hψ, h, Algebra.trace_eq_of_algEquiv]

end TauCeti

namespace MulChar

/-- *A Gauss sum over the units.* $`g(\chi, \psi) = \sum_{x \in R^x} \chi(x) \psi(x)`: the terms off
the units vanish because {lean}`χ` does ({name}`MulChar.sum_mul_eq_sum_units`). -/
theorem gaussSum_eq_sum_units {R R' : Type*} [CommRing R] [Fintype R] [Fintype Rˣ] [CommRing R']
    (χ : MulChar R R') (ψ : AddChar R R') : gaussSum χ ψ = ∑ x : Rˣ, χ x * ψ x := by
  rw [gaussSum, sum_mul_eq_sum_units]

/-- Summing a Gauss sum over all shifts of its additive character gives the product of
the two character sums. In particular the result vanishes when the coefficient ring {lean}`S`
is a domain and either character is nontrivial. -/
theorem sum_gaussSum_mulShift {R S : Type*} [CommRing R] [Fintype R] [CommRing S]
    (χ : MulChar R S) (ψ : AddChar R S) :
    ∑ a : R, gaussSum χ (ψ.mulShift a) = (∑ x, χ x) * ∑ a, ψ a := by
  simp only [gaussSum, AddChar.mulShift_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum]
  by_cases hx : IsUnit x
  · rw [(IsUnit.isUnit_iff_mulRight_bijective.mp hx).sum_comp ψ]
  · simp [χ.map_nonunit hx]

/-- Over a domain of coefficients, the sum over all shifts of a nontrivial additive
character vanishes for any multiplicative character. -/
theorem sum_gaussSum_mulShift_eq_zero_of_ne_one_right {R S : Type*} [CommRing R] [Fintype R]
    [CommRing S] [IsDomain S] (χ : MulChar R S) {ψ : AddChar R S} (hψ : ψ ≠ 1) :
    ∑ a : R, gaussSum χ (ψ.mulShift a) = 0 := by
  rw [χ.sum_gaussSum_mulShift, AddChar.sum_eq_zero_of_ne_one hψ, mul_zero]

/-- *A Gauss sum against a degenerate shift vanishes.* Let {lean}`u` be a unit of the finite ring
{lean}`R` and {lean}`b` an element with $`b \cdot (u - 1) = 0`, so that the shifted additive
character $`x \mapsto \psi(b \cdot x)` is invariant under multiplication by {lean}`u`. If
{lean}`χ u ≠ 1`, then the Gauss sum of {lean}`χ` against that shifted character is $`0`. -/
theorem gaussSum_mulShift_eq_zero_of_mul_sub_one_eq_zero {R : Type*} [CommRing R] [Fintype R]
    {R' : Type*} [CommRing R'] [IsDomain R'] (χ : MulChar R R') (ψ : AddChar R R') {b : R}
    {u : Rˣ} (hbu : b * (u - 1) = 0) (hu : χ u ≠ 1) : gaussSum χ (ψ.mulShift b) = 0 := by
  have hb : b * u = b := by linear_combination hbu
  have h := gaussSum_mulShift χ (ψ.mulShift b) u
  rw [AddChar.mulShift_mulShift, hb] at h
  by_contra hne
  exact hu ((mul_eq_right₀ hne).mp h)

/-- *Shifted Gauss sums of a primitive character.* Let {lean}`χ` be a multiplicative character of
the finite ring {lean}`R`, with values in an integral domain {lean}`R'`, that is primitive in the
sense that for every $`a \ne 0` some unit $`1 + c \cdot a` has $`\chi(1 + c \cdot a) \ne 1`, and
{lean}`ψ` an additive character of {lean}`R` with values in {lean}`R'`. Then
$`g(\chi, x \mapsto \psi(b \cdot x)) = \chi^{-1}(b) \cdot g(\chi, \psi)` for every {lean}`b`: for a
unit {lean}`b` this is {name}`gaussSum_mulShift_eq`, and for a nonunit {lean}`b` both sides vanish.
This is the hypothesis of {name}`TauCeti.norm_gaussSum_of_forall_mulShift`; for Dirichlet characters
it is Mathlib's
{name (scope := "Mathlib.NumberTheory.DirichletCharacter.GaussSum")}`DirichletCharacter.gaussSum_mulShift_of_isPrimitive`.
-/
theorem gaussSum_mulShift_eq_inv_mul_gaussSum {R : Type*} [CommRing R] [Fintype R]
    {R' : Type*} [CommRing R'] [IsDomain R'] {χ : MulChar R R'}
    (hχ : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ χ (1 + c * a) ≠ 1)
    (ψ : AddChar R R') (b : R) : gaussSum χ (ψ.mulShift b) = χ⁻¹ b * gaussSum χ ψ := by
  by_cases hb : IsUnit b
  · simpa using gaussSum_mulShift_eq χ ψ hb.unit
  · -- a nonunit of a finite ring is a zero divisor
    obtain ⟨a, hba, ha⟩ : ∃ a : R, b * a = 0 ∧ a ≠ 0 := by
      by_contra! h
      exact hb (isLeftRegular_iff_right_eq_zero_of_mul.mpr h).isUnit_of_finite
    obtain ⟨c, hc, hχc⟩ := hχ a ha
    rw [χ⁻¹.map_nonunit hb, zero_mul]
    refine gaussSum_mulShift_eq_zero_of_mul_sub_one_eq_zero χ ψ (u := hc.unit) ?_ (by simpa)
    rw [hc.unit_spec, add_sub_cancel_left, mul_left_comm, hba, mul_zero]

/-- Pushing a multiplicative and an additive character along a ring homomorphism {lean}`f` of the
coefficients pushes their Gauss sum along {lean}`f`:
$`g(f \circ \chi, f \circ \psi) = f (g(\chi, \psi))`. This is the Gauss-sum counterpart of
{name (scope := "Mathlib.NumberTheory.JacobiSum.Basic")}`jacobiSum_ringHomComp`. -/
theorem gaussSum_ringHomComp {R R' R'' : Type*} [CommRing R] [Fintype R] [CommRing R']
    [CommRing R''] (χ : MulChar R R') (ψ : AddChar R R') (f : R' →+* R'') :
    gaussSum (χ.ringHomComp f) (f.toMonoidHom.compAddChar ψ) = f (gaussSum χ ψ) := by
  simp [gaussSum, MonoidHom.coe_compAddChar]

/-- *The Galois action on a Gauss sum.* If a ring endomorphism {lean}`σ` of the values sends
{lean}`χ` to {lean}`χ'` and {lean}`ψ` to $`\psi^c`, and {lean}`c` is a unit, then
$`\sigma (g(\chi, \psi)) = \chi'^{-1} (c) g(\chi', \psi)`. -/
theorem _root_.TauCeti.map_gaussSum_of_compAddChar_eq_pow {R R' : Type*} [CommRing R] [Fintype R]
    [CommRing R'] {χ χ' : MulChar R R'} {ψ : AddChar R R'} {σ : R' →+* R'} {c : ℕ}
    (hχ : χ.ringHomComp σ = χ') (hψ : σ.toMonoidHom.compAddChar ψ = ψ ^ c)
    (hc : IsUnit (c : R)) : σ (gaussSum χ ψ) = χ'⁻¹ c * gaussSum χ' ψ := by
  rw [← gaussSum_ringHomComp, hχ, hψ, AddChar.pow_mulShift, ← hc.unit_spec,
    gaussSum_mulShift_eq]

/-- The {lean}`k`-th power of a Gauss sum, expanded over {lean}`k`-tuples:
$`g(\chi, \psi)^k = \sum_{x : \operatorname{Fin}(k) \to R} \chi(x_1 \cdots x_k) \psi(x_1 + \cdots + x_k)`.
-/
theorem gaussSum_pow_eq_sum {R R' : Type*} [CommRing R] [Fintype R] [CommRing R']
    (χ : MulChar R R') (ψ : AddChar R R') (k : ℕ) :
    gaussSum χ ψ ^ k = ∑ x : Fin k → R, χ (∏ i, x i) * ψ (∑ i, x i) := by
  rw [gaussSum, Fintype.sum_pow]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  rw [Finset.prod_mul_distrib, map_prod, AddChar.map_sum_eq_prod]

variable {F : Type*} [Field F] [Fintype F]

open scoped Classical in
/-- For a multiplicative shift by {lean}`a` in a finite field, the shifted Gauss sum is the
unshifted sum times {lean}`χ⁻¹ a`, except at $`a = 0` for the trivial character, where it is
{lean}`Nat.card F - 1` cast into {lean}`S`. -/
theorem gaussSum_mulShift_eq_ite {S : Type*} [CommRing S] [NoZeroDivisors S]
    (χ : MulChar F S) (ψ : AddChar F S) (a : F) :
    gaussSum χ (ψ.mulShift a) =
      if a = 0 ∧ χ = 1 then ↑(Nat.card F - 1) else χ⁻¹ a * gaussSum χ ψ := by
  nontriviality S
  have : IsDomain S := NoZeroDivisors.to_isDomain S
  by_cases ha : a = 0
  · subst a
    by_cases hχ : χ = 1
    · simp [hχ, Fintype.card_units]
    · simp [hχ, gaussSum_one_right hχ]
  · simpa [ha] using gaussSum_mulShift_eq χ ψ (Units.mk0 a ha)

/-- *Gauss sums are invariant under the Frobenius.* If {lean}`F` has characteristic {lean}`p` and
the additive character {lean}`ψ` satisfies $`\psi (x^p) = \psi x`, then
$`g(\chi^p, \psi) = g(\chi, \psi)` for every multiplicative character {lean}`χ`. -/
theorem gaussSum_pow_char_left {R : Type*} [CommRing R] {p : ℕ} [CharP F p]
    (χ : MulChar F R) {ψ : AddChar F R} (hψ : ∀ x, ψ (x ^ p) = ψ x) :
    gaussSum (χ ^ p) ψ = gaussSum χ ψ := by
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  conv_rhs => rw [gaussSum, ← (frobeniusEquiv F p).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [frobenius_def, hψ, MulChar.pow_apply' χ (Fact.out : p.Prime).ne_zero]

end MulChar
