/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.DualPair
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Fischer
import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Highest
import TauCeti.Algebra.MvPolynomial.PDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Polarisations of highest harmonic polynomials on the Fock module

On the Fock module $`\operatorname{MvPolynomial}(I \times I', K)` of the dual pair
$`(U(p, q), U(r, s))` ({module}`TauCeti.Algebra.Lie.GeneralLinear.Oscillator.DualPair`), with signs
$`\varepsilon` on the rows and $`\varepsilon'` on the columns, a compact matrix unit $`E(a, b)` of
the rows, $`\varepsilon a = \varepsilon b`, acts as the difference of two polarisations
({name}`TauCeti.fockRowHom_single_apply_of_eq`, in
{module}`TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Highest`):

$`E(a, b)(P) = \sum_{c \text{ even}} z(a, c)\, \partial P / \partial z(b, c) - \sum_{c \text{ odd}} z(b, c)\, \partial P / \partial z(a, c) + \delta(a, b)\, \nu_0(a)\, P`,

where $`c` runs over the columns for which $`z(a, c)` is even, resp. odd, and $`\nu_0` is the weight
of the vacuum.

Let $`P` be killed by the compact raising operators of the rows for an injective order $`l`, and by
the Laplacians {name}`TauCeti.fockColLower` of the columns. Over $`K = \mathbb{R}` or $`\mathbb{C}`,
the Fischer pairing ({name}`MvPolynomial.fischerRe`) shows that the two polarisations of a raising
operator are orthogonal, so both vanish ({forward}`TauCeti.sum_X_mul_pderiv_eq_zero_of_lt`). On the
diagonal, if $`E(a, a)` acts on $`P` by the weight of the vacuum plus $`k \ge 0`, then $`P` does not
depend on the odd variables of the row $`a` ({forward}`TauCeti.pderiv_eq_zero_of_not_isEvenPair`);
for $`k \le 0` the parities are exchanged ({forward}`TauCeti.pderiv_eq_zero_of_isEvenPair`). This
forces the variables of one row occurring in $`P` to have one parity, the first step towards the
uniqueness of joint harmonics.

## Main results

* {forward}`TauCeti.sum_X_mul_pderiv_eq_sum_X_mul_pderiv_of_fockRowHom_eq_zero`: the two
  polarisations of a compact matrix unit killing $`P` agree.
* {forward}`TauCeti.fischerRe_sum_X_mul_pderiv_eq_sum_fischerRe_pderiv_pderiv`,
  {forward}`TauCeti.sum_fischerRe_pderiv_pderiv_eq_zero`: the Fischer pairing of the two
  polarisations as a sum of pairings of second derivatives, and the vanishing of its sum over a
  block of rows for $`P` killed by the Laplacians of the columns.
* {forward}`TauCeti.fischerRe_sum_X_mul_pderiv_eq_zero`: the two polarisations of a compact matrix
  unit are orthogonal.
* {forward}`TauCeti.sum_X_mul_pderiv_eq_zero_of_lt`: both polarisations of a compact raising
  operator vanish.
* {forward}`TauCeti.pderiv_eq_zero_of_not_isEvenPair`,
  {forward}`TauCeti.pderiv_eq_zero_of_isEvenPair`: the variables of a row have one parity.

## References

* R. Howe, _Transcending classical invariant theory_, J. Amer. Math. Soc. 2 (1989), 535--552.
* Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
  [src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean):
  the source's lemma that the two polarisations are orthogonal, the source's lemma that the
  polarisations of a compact primitive vector vanish and the source's lemma on the diagonal
  polarisations of a compact primitive vector. There the argument uses the Fischer inner product
  over $`\mathbb{C}`; here its real part, over $`\mathbb{R}` or $`\mathbb{C}`.
-/

public section

namespace TauCeti

open MvPolynomial Finset Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {ε : I → Bool} {ε' : I' → Bool}

/-- On the diagonal, if $`E(a, a)` acts on {lean}`P` by $`\nu_0 a + k`, where $`\nu_0` is the weight
of the vacuum, then $`E(P) = E'(P) + k P` for the Euler operators $`E`, $`E'` of the variables
$`z(a, c)` that are even, resp. odd. -/
theorem sum_X_mul_pderiv_eq_sum_X_mul_pderiv_add_smul {K : Type*} [Field K] [NeZero (2 : K)]
    {P : MvPolynomial (I × I') K} {a : I} {k : K}
    (h : fockRowHom K ε ε' (single a a 1) P =
      (((#{c | ε a = ε' c} : K) - #{c | ε a ≠ ε' c}) / 2 + k) • P) :
    ∑ c with ε a = ε' c, X (a, c) * pderiv (a, c) P =
      ∑ d with ε a ≠ ε' d, X (a, d) * pderiv (a, d) P + k • P := by
  rw [fockRowHom_single_apply_of_eq rfl, add_smul, add_comm _ (k • P)] at h
  simp only [↓reduceIte] at h
  rw [← sub_eq_iff_eq_add']
  exact add_right_cancel h

/-- If $`E(a, b)` kills {lean}`P` ({lean}`ε a = ε b`, $`a \ne b`), its two polarisations agree. -/
theorem sum_X_mul_pderiv_eq_sum_X_mul_pderiv_of_fockRowHom_eq_zero {K : Type*} [Field K]
    [NeZero (2 : K)]
    {P : MvPolynomial (I × I') K} {a b : I} (hab : ε a = ε b) (hne : a ≠ b)
    (h : fockRowHom K ε ε' (single a b 1) P = 0) :
    ∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P =
      ∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P := by
  rw [fockRowHom_single_apply_of_eq hab] at h
  simp only [hne, ↓reduceIte, zero_smul, add_zero, sub_eq_zero] at h
  exact h.symm

section RCLike

variable {K : Type*} [RCLike K]

omit [Fintype I] [DecidableEq I] [DecidableEq I'] in
/-- The Fischer pairing of the two polarisations of $`E(a, b)`: for columns $`c` of the sign of
{lean}`a` and $`d` of the other sign, it is the sum of the pairings of
$`\partial^2 P / \partial z(a, c)\, \partial z(a, d)` with
$`\partial^2 P / \partial z(b, c)\, \partial z(b, d)`. -/
theorem fischerRe_sum_X_mul_pderiv_eq_sum_fischerRe_pderiv_pderiv (a b : I)
    (P : MvPolynomial (I × I') K) :
    fischerRe (∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P)
        (∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P) =
      ∑ d with ε a ≠ ε' d, ∑ c with ε a = ε' c,
        fischerRe (pderiv (a, c) (pderiv (a, d) P)) (pderiv (b, c) (pderiv (b, d) P)) := by
  rw [LinearMap.map_sum₂]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [fischerRe_X_mul_left, map_sum, map_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  have hcd : (a, c) ≠ (b, d) := fun h ↦
    (mem_filter.1 hd).2 ((mem_filter.1 hc).2.trans (congrArg ε' (Prod.mk.inj h).2))
  rw [pderiv_X_mul_of_ne hcd, fischerRe_X_mul_right, pderiv_comm (b, d) (b, c)]

omit [DecidableEq I] [DecidableEq I'] in
/-- Summed over the rows $`b` of the sign of {lean}`a`, the pairings of
{name}`fischerRe_sum_X_mul_pderiv_eq_sum_fischerRe_pderiv_pderiv` vanish if {lean}`P` is killed by
the Laplacians of the columns. -/
theorem sum_fischerRe_pderiv_pderiv_eq_zero (a : I) {P : MvPolynomial (I × I') K}
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) :
    ∑ b with ε b = ε a, ∑ d with ε a ≠ ε' d, ∑ c with ε a = ε' c,
      fischerRe (pderiv (a, c) (pderiv (a, d) P)) (pderiv (b, c) (pderiv (b, d) P)) = 0 := by
  rw [sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [sum_comm]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  have hd' : ε a ≠ ε' d := (mem_filter.1 hd).2
  have hc' : ε a = ε' c := (mem_filter.1 hc).2
  have h_col : ∑ b with ε b = ε a, pderiv (b, c) (pderiv (b, d) P) =
      fockColLower K ε ε' d c P := by
    rw [fockColLower_apply]
    refine sum_congr (filter_congr fun b _ ↦ ?_) fun b _ ↦ pderiv_comm _ _ _
    revert hd'
    generalize ε b = x
    generalize ε a = y
    generalize ε' d = z
    cases x <;> cases y <;> cases z <;> simp
  rw [← map_sum, h_col, h_lap d c fun h ↦ hd' (hc'.trans h.symm), map_zero]

variable {α : Type*} [LinearOrder α] {l : I → α} {ν : I → K} {P : MvPolynomial (I × I') K}

/-- *The two polarisations are orthogonal.* Let {lean}`P` be killed by the compact raising operators
of the rows for an injective order {lean}`l` and by the Laplacians of the columns. For rows
{lean}`a`, {lean}`b` of one sign, the two polarisations of $`E(a, b)` applied to {lean}`P` are
orthogonal for the Fischer pairing. -/
theorem fischerRe_sum_X_mul_pderiv_eq_zero (hl : Function.Injective l)
    (hP : ∀ a b, ε a = ε b → l b < l a → fockRowHom K ε ε' (single a b 1) P = 0)
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) {a b : I} (hab : ε a = ε b) :
    fischerRe (∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P)
      (∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P) = 0 := by
  -- Each term of `sum_fischerRe_pderiv_pderiv_eq_zero` is nonnegative.
  have h_lt (a b : I) (hab : ε a = ε b) (hlt : l b < l a) :
      0 ≤ fischerRe (∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P)
        (∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P) := by
    rw [sum_X_mul_pderiv_eq_sum_X_mul_pderiv_of_fockRowHom_eq_zero hab
      (fun h ↦ hlt.ne (congrArg l h).symm) (hP _ _ hab hlt)]
    exact fischerRe_self_nonneg _
  have h_nonneg (b : I) (hb : b ∈ ({b | ε b = ε a} : Finset I)) :
      0 ≤ ∑ d with ε a ≠ ε' d, ∑ c with ε a = ε' c,
        fischerRe (pderiv (a, c) (pderiv (a, d) P)) (pderiv (b, c) (pderiv (b, d) P)) := by
    have hb : ε b = ε a := (mem_filter.1 hb).2
    rcases lt_trichotomy (l b) (l a) with hlt | heq | hlt
    · rw [← fischerRe_sum_X_mul_pderiv_eq_sum_fischerRe_pderiv_pderiv]
      exact h_lt a b hb.symm hlt
    · obtain rfl := hl heq
      exact sum_nonneg fun d _ ↦ sum_nonneg fun c _ ↦ fischerRe_self_nonneg _
    · have := h_lt b a hb hlt
      rw [fischerRe_sum_X_mul_pderiv_eq_sum_fischerRe_pderiv_pderiv] at this
      simp only [hb] at this
      simpa only [fischerRe_comm] using this
  rw [fischerRe_sum_X_mul_pderiv_eq_sum_fischerRe_pderiv_pderiv]
  exact (sum_eq_zero_iff_of_nonneg h_nonneg).1 (sum_fischerRe_pderiv_pderiv_eq_zero a h_lap) b
    (mem_filter.2 ⟨mem_univ b, hab.symm⟩)

/-- *The polarisations of a compact raising operator vanish.* Let {lean}`P` be killed by the compact
raising operators of the rows for an injective order {lean}`l` and by the Laplacians of the columns.
If {lean}`ε a = ε b` and {lean}`l b < l a`, then both polarisations of $`E(a, b)` kill {lean}`P`. -/
theorem sum_X_mul_pderiv_eq_zero_of_lt (hl : Function.Injective l)
    (hP : ∀ a b, ε a = ε b → l b < l a → fockRowHom K ε ε' (single a b 1) P = 0)
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) {a b : I} (hab : ε a = ε b)
    (hlt : l b < l a) :
    ∑ c with ε a = ε' c, X (a, c) * pderiv (b, c) P = 0 ∧
      ∑ d with ε a ≠ ε' d, X (b, d) * pderiv (a, d) P = 0 := by
  have h_eq := sum_X_mul_pderiv_eq_sum_X_mul_pderiv_of_fockRowHom_eq_zero hab
    (fun h ↦ hlt.ne (congrArg l h).symm) (hP _ _ hab hlt)
  have h_zero := fischerRe_sum_X_mul_pderiv_eq_zero hl hP h_lap hab
  rw [h_eq, fischerRe_self_eq_zero] at h_zero
  exact ⟨h_zero, h_eq.trans h_zero⟩

/-- *The odd variables of a row of nonnegative relative weight do not occur.* Let {lean}`P` be a
{lean}`K`-highest vector of the rows for an injective order {lean}`l`, killed by the Laplacians of
the columns. If $`E(a, a)` acts on {lean}`P` by the weight of the vacuum plus $`k \ge 0`, then
{lean}`P` does not depend on the variables $`z(a, c)` with {lean}`ε a ≠ ε' c`. -/
theorem pderiv_eq_zero_of_not_isEvenPair (hl : Function.Injective l)
    (hP : IsKHighest (fockRowHom K ε ε') ε l ν P)
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) {a : I} {k : ℝ} (hk : 0 ≤ k)
    (ha : ν a = ((#{c | ε a = ε' c} : K) - #{c | ε a ≠ ε' c}) / 2 + k) {c : I'}
    (hc : ¬IsEvenPair ε ε' (a, c)) :
    pderiv (a, c) P = 0 := by
  have h := fischerRe_sum_X_mul_pderiv_eq_zero hl
    (fun _ _ ↦ hP.map_single_apply_eq_zero) h_lap (b := a) rfl
  rw [sum_X_mul_pderiv_eq_sum_X_mul_pderiv_add_smul (by rw [hP.map_single_self_apply, ha])] at h
  exact pderiv_eq_zero_of_fischerRe_sum_X_mul_pderiv
    (T := ({c | ε a ≠ ε' c} : Finset I').map ⟨Prod.mk a, Prod.mk_right_injective a⟩) hk
    (by simpa only [sum_map, Function.Embedding.coeFn_mk] using h)
    (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ c, isEvenPair_iff.not.1 hc⟩))

/-- *The even variables of a row of nonpositive relative weight do not occur.* Let {lean}`P` be a
{lean}`K`-highest vector of the rows for an injective order {lean}`l`, killed by the Laplacians of
the columns. If $`E(a, a)` acts on {lean}`P` by the weight of the vacuum plus $`k \le 0`, then
{lean}`P` does not depend on the variables $`z(a, c)` with {lean}`ε a = ε' c`. -/
theorem pderiv_eq_zero_of_isEvenPair (hl : Function.Injective l)
    (hP : IsKHighest (fockRowHom K ε ε') ε l ν P)
    (h_lap : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0) {a : I} {k : ℝ} (hk : k ≤ 0)
    (ha : ν a = ((#{c | ε a = ε' c} : K) - #{c | ε a ≠ ε' c}) / 2 + k) {c : I'}
    (hc : IsEvenPair ε ε' (a, c)) :
    pderiv (a, c) P = 0 := by
  have h := fischerRe_sum_X_mul_pderiv_eq_zero hl
    (fun _ _ ↦ hP.map_single_apply_eq_zero) h_lap (b := a) rfl
  have h_odd : ∑ d with ε a ≠ ε' d, X (a, d) * pderiv (a, d) P =
      ∑ c with ε a = ε' c, X (a, c) * pderiv (a, c) P + ((-k : ℝ) : K) • P := by
    rw [sum_X_mul_pderiv_eq_sum_X_mul_pderiv_add_smul (by rw [hP.map_single_self_apply, ha]),
      RCLike.ofReal_neg, neg_smul, add_neg_cancel_right]
  rw [h_odd, fischerRe_comm] at h
  exact pderiv_eq_zero_of_fischerRe_sum_X_mul_pderiv
    (T := ({c | ε a = ε' c} : Finset I').map ⟨Prod.mk a, Prod.mk_right_injective a⟩)
    (neg_nonneg.2 hk) (by simpa only [sum_map, Function.Embedding.coeFn_mk] using h)
    (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ c, isEvenPair_iff.1 hc⟩))

end RCLike

end TauCeti
