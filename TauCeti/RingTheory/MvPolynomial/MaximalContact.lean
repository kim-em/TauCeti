/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Ideal.AffineBlowup.PDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximal contact under coordinate blowup charts

Let $`f` be a polynomial of order at least $`d = k + 1` at a point $`a` whose $`d`-th partial
derivative along a variable $`X_m` does not vanish at $`a`. Bierstone and Milman take
$`z = \partial^k f / \partial X_m^k` as a hypersurface of maximal contact for the marked polynomial
$`(f, d)`: it has order one at $`a` ({name}`MvPolynomial.orderAt_iterate_pderiv_eq_one`), and it
vanishes wherever $`f` has order at least $`d`
({name}`MvPolynomial.eval_iterate_pderiv_eq_zero_of_lt_orderAt`), so adjoining the marked pair
$`(z, 1)` leaves the cosupport of $`(f, d)` unchanged. This file shows that these hypotheses persist
under the charts of a blowup with a coordinate centre, which is how the contact hypersurface follows
the resolution process.

The chart of the pivot variable $`X_p` of the centre $`\{X_i = 0 : i \in s\}` is the substitution
{name}`TauCeti.coordinateBlowupSubst` applied to $`s` and $`p`, which sends $`X_i` to $`X_i X_p` for
$`i \in s` other than $`p` and fixes the remaining variables. The derivative blowup formula
({name}`TauCeti.iterate_pderiv_coordinateBlowupSubst_of_mem`, proved with the other chart derivative
formulas in {module}`TauCeti.RingTheory.Ideal.AffineBlowup.PDeriv`) says that for $`m \in s` other
than $`p`, differentiating along $`X_m` after the substitution is $`X_p` times the substitution of
the derivative. Hence, if the substitution of $`f` is $`X_p^d` times its controlled transform $`f'`,
then $`X_p^{d - j} \, \partial^j f' / \partial X_m^j` is the substitution of
$`\partial^j f / \partial X_m^j` for $`j \le d`
({forward}`TauCeti.pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq`). For $`j = k` this says
that $`X_p \, \partial^k f' / \partial X_m^k` is the substitution of $`z`, so the new contact
hypersurface $`\partial^k f' / \partial X_m^k` is the controlled transform of $`(z, 1)`. For
$`j = d` the $`d`-th derivative of $`f'` at a point of the chart is the $`d`-th derivative of $`f`
at the image point, so the maximal-contact hypotheses hold for $`(f', d)` at every point over $`a`
where $`f'` reaches order $`d`: there $`\partial^k f' / \partial X_m^k` again has order one
({forward}`TauCeti.orderAt_iterate_pderiv_eq_one_of_coordinateBlowupSubst_eq`). If $`m` is outside
the centre and is not the pivot, as for the blowup of an intersection of two boundary hypersurfaces
transverse to $`X_m`, differentiation along $`X_m` commutes with the substitution, and the pure
pullback of $`f`, without division, keeps the hypotheses
({forward}`TauCeti.orderAt_iterate_pderiv_coordinateBlowupSubst_eq_one`).

The chart of $`X_m` itself is different: there differentiation along $`X_m` commutes with the
substitution only modulo the other centre coordinates
({name}`TauCeti.iterate_pderiv_coordinateBlowupSubst_self_sub_mem`). The points of this chart over a
point $`a` of the centre not seen by the other charts are those vanishing on the whole centre, and
the only one over $`a` is $`a` itself. There $`d! \, f'(a) = \frac{\partial^d f}{\partial X_m^d}(a)`
({forward}`TauCeti.factorial_smul_eval_of_coordinateBlowupSubst_self_eq`), so $`f'` does not vanish
and this point leaves the cosupport
({forward}`TauCeti.orderAt_eq_zero_of_coordinateBlowupSubst_self_eq`).

No hypothesis on the characteristic is needed for these statements. Characteristic zero enters
only in finding a variable with nonvanishing $`d`-th derivative: in characteristic two the second
partial derivative of $`X_0^2` vanishes.

## Main results

* {forward}`TauCeti.pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq`: the derivatives of a
  controlled transform.
* {forward}`TauCeti.orderAt_iterate_pderiv_eq_one_of_coordinateBlowupSubst_eq`: persistence of the
  contact hypersurface under controlled transforms, in the charts of the other centre variables.
* {forward}`TauCeti.orderAt_iterate_pderiv_coordinateBlowupSubst_eq_one`: persistence under pure
  pullback by the charts of a centre not involving $`X_m`, with a pivot other than $`X_m`.
* {forward}`TauCeti.factorial_smul_eval_of_coordinateBlowupSubst_self_eq`,
  {forward}`TauCeti.orderAt_eq_zero_of_coordinateBlowupSubst_self_eq`: in the chart of $`X_m`, the
  point over $`a` vanishing on the centre leaves the cosupport.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Proposition 4.12 and
  Remarks 4.13, p. 244, and the proof of Proposition 4.12, pp. 251–252.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*}

section CommSemiring

variable [CommSemiring R] {s : Set σ} {p m : σ}

/-- *Derivatives of a controlled transform.* If the substitution of {lean}`f` is $`X_p^d` times
{lean}`f'`, then for a centre variable $`X_m` other than $`X_p` and $`j \le d`,
$`X_p^{d - j} \, \partial^j f' / \partial X_m^j` is the substitution of
$`\partial^j f / \partial X_m^j`. -/
theorem pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq (hm : m ∈ s) (hmp : m ≠ p)
    {f f' : MvPolynomial σ R} {d : ℕ} (hf : coordinateBlowupSubst s p f = X p ^ d * f') {j : ℕ}
    (hj : j ≤ d) :
    X p ^ (d - j) * (pderiv m)^[j] f' = coordinateBlowupSubst s p ((pderiv m)^[j] f) := by
  refine (isRegular_X_pow (n := p) j).left ?_
  dsimp only
  rw [← iterate_pderiv_coordinateBlowupSubst_of_mem hm hmp, hf,
    (pderiv m).iterate_apply_mul_of_apply_eq_zero (by simp [pderiv_X_of_ne hmp.symm]),
    ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]

/-- *Persistence of maximal contact under controlled transforms.* Let {lean}`f` have nonvanishing
$`(k + 1)`-st partial derivative along a centre variable $`X_m` at {lean}`a`, and let the
substitution for the chart of another centre variable $`X_p` be $`X_p^{k + 1}` times {lean}`f'`.
Then at every point {lean}`b` of the chart over {lean}`a` at which {lean}`f'` has order at least
$`k + 1`, the {lean}`k`-th partial derivative of {lean}`f'` along $`X_m` has order one; by
{name}`TauCeti.pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq` it is the controlled
transform of the contact hypersurface $`\partial^k f / \partial X_m^k`. -/
theorem orderAt_iterate_pderiv_eq_one_of_coordinateBlowupSubst_eq (hm : m ∈ s) (hmp : m ≠ p)
    {f f' : MvPolynomial σ R} {k : ℕ}
    (hf : coordinateBlowupSubst s p f = X p ^ (k + 1) * f') {a b : σ → R}
    (hb : ∀ i, eval b (coordinateBlowupSubst s p (X i)) = a i)
    (ha : eval a ((pderiv m)^[k + 1] f) ≠ 0) (h : ((k + 1 : ℕ) : ℕ∞) ≤ f'.orderAt b) :
    ((pderiv m)^[k] f').orderAt b = 1 := by
  refine orderAt_iterate_pderiv_eq_one h ?_
  have h' := pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq hm hmp hf le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h'
  have hab : (fun i ↦ eval b (coordinateBlowupSubst s p (X i))) = a := funext hb
  rwa [h', eval_coordinateBlowupSubst, hab]

/-- *Persistence of maximal contact under pure pullback.* Let {lean}`f` have nonvanishing
$`(k + 1)`-st partial derivative along $`X_m` at {lean}`a`, and let $`X_m` lie outside the centre
and differ from the pivot. Then at every point {lean}`b` of the chart over {lean}`a` at which the
substitution of {lean}`f` has order at least $`k + 1`, the {lean}`k`-th partial derivative along
$`X_m` of the substitution, which is the substitution of $`\partial^k f / \partial X_m^k`, has order
one. -/
theorem orderAt_iterate_pderiv_coordinateBlowupSubst_eq_one (hm : m ∉ s) (hmp : m ≠ p)
    {f : MvPolynomial σ R} {k : ℕ} {a b : σ → R}
    (hb : ∀ i, eval b (coordinateBlowupSubst s p (X i)) = a i)
    (ha : eval a ((pderiv m)^[k + 1] f) ≠ 0)
    (h : ((k + 1 : ℕ) : ℕ∞) ≤ (coordinateBlowupSubst s p f).orderAt b) :
    ((pderiv m)^[k] (coordinateBlowupSubst s p f)).orderAt b = 1 := by
  refine orderAt_iterate_pderiv_eq_one h ?_
  have hab : (fun i ↦ eval b (coordinateBlowupSubst s p (X i))) = a := funext hb
  rwa [iterate_pderiv_coordinateBlowupSubst_of_notMem hm hmp, eval_coordinateBlowupSubst, hab]

end CommSemiring

section CommRing

variable [CommRing R] {s : Set σ} {m : σ}

/-- *The chart of the contact variable.* If the substitution of {lean}`f` for the chart of a centre
variable $`X_m` is $`X_m^d` times {lean}`f'`, then at a point {lean}`b` vanishing on the centre,
$`d! \, f'(b) = \frac{\partial^d f}{\partial X_m^d}(b)`. Such a point lies over itself. -/
theorem factorial_smul_eval_of_coordinateBlowupSubst_self_eq (hm : m ∈ s)
    {f f' : MvPolynomial σ R} {d : ℕ} (hf : coordinateBlowupSubst s m f = X m ^ d * f')
    {b : σ → R} (hb : ∀ i ∈ s, b i = 0) :
    d.factorial • eval b f' = eval b ((pderiv m)^[d] f) := by
  -- The point `b` is its own image, and it kills the ideal of the other centre variables.
  have hbX (i : σ) : eval b (coordinateBlowupSubst s m (X i)) = b i := by
    obtain rfl | hi := eq_or_ne i m
    · simp
    by_cases his : i ∈ s
    · simp [coordinateBlowupSubst_X_of_mem s m his hi, hb i his]
    · simp [coordinateBlowupSubst_X_of_notMem s m his]
  have hJ : Ideal.span (X '' (s \ {m})) ≤ RingHom.ker (eval b) :=
    Ideal.span_le.mpr fun x ⟨i, hi, hx⟩ ↦ by
      simp [← hx, hb i (Set.mem_sdiff_singleton.mp hi).1]
  have h := RingHom.mem_ker.mp
    (hJ (iterate_pderiv_coordinateBlowupSubst_self_sub_mem hm d f))
  rw [map_sub, sub_eq_zero, hf, eval_iterate_pderiv_X_pow_mul (hb m hm),
    eval_coordinateBlowupSubst] at h
  simpa only [hbX] using h

/-- In the chart of a centre variable $`X_m`, at a point {lean}`b` vanishing on the centre where the
{lean}`d`-th partial derivative of {lean}`f` along $`X_m` does not vanish, the controlled transform
{lean}`f'` has order zero: the point lies outside the cosupport of $`(f', d)` for $`d > 0`. -/
theorem orderAt_eq_zero_of_coordinateBlowupSubst_self_eq (hm : m ∈ s)
    {f f' : MvPolynomial σ R} {d : ℕ} (hf : coordinateBlowupSubst s m f = X m ^ d * f')
    {b : σ → R} (hb : ∀ i ∈ s, b i = 0) (hd : eval b ((pderiv m)^[d] f) ≠ 0) :
    f'.orderAt b = 0 := by
  refine orderAt_eq_zero_iff.mpr fun h ↦ hd ?_
  rw [← factorial_smul_eval_of_coordinateBlowupSubst_self_eq hm hf hb, h, smul_zero]

end CommRing

end TauCeti
