/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import Mathlib.Algebra.Polynomial.FieldDivision
import scripts.DocRoles

set_option doc.verso true

/-!
# Roots of a homogeneous substitution

For a matrix $`M` with rows $`(\alpha, \beta)` and $`(\gamma, \delta)`,
{name}`Polynomial.homogSubst` applied to $`p`, $`n` and $`M` is the polynomial
$`(\gamma X + \delta)^n p((\alpha X + \beta)/(\gamma X + \delta))`, the transform of $`p` by the
Möbius map $`y \mapsto (\alpha y + \beta)/(\gamma y + \delta)`. This file factors it when $`p`
splits, and reads off its roots:

* {forward}`Polynomial.homogSubst_eq_C_mul_pow_mul_prod`: if $`p = c \prod (X - x)` over a domain
  and $`\operatorname{natDegree}(p) \le n`, the substitution is
  $`c (\gamma X + \delta)^{n - \operatorname{natDegree}(p)}` times the product of the affine forms
  $`(\alpha - x \gamma) X + (\beta - x \delta)`, the substitutions of the factors $`X - x`;
* {forward}`Polynomial.roots_homogSubst_natDegree`: if moreover the coefficients are a field and
  $`\alpha \ne x \gamma` for every root $`x` of $`p`, the roots of the substitution in degree
  $`\operatorname{natDegree}(p)` are the images $`(x \delta - \beta)/(\alpha - x \gamma)` of the
  roots of $`p` under the inverse Möbius map, with multiplicity.

With the matrix $`[[b, a], [1, 1]]` the substitution is the transform
$`(1 + y)^n p((a + b y)/(1 + y))` whose sign variations bound the roots of $`p` between $`a` and
$`b` (Basu–Pollack–Roy, Proposition 10.27).
{forward}`Polynomial.roots_map_homogSubst_natDegree_eq_map_div` says that, when $`b` is not a root,
the roots of this transform in a field $`L` over which $`p` splits are the images of the roots of
$`p` in $`L` under $`z \mapsto (z - a)/(b - z)`. This is how the theorem of three circles locates
the roots of the transform.

## References

* S. Basu, R. Pollack, M.-F. Roy, _Algorithms in Real Algebraic Geometry_, 2nd ed., Springer,
  2006, Proposition 10.27, p. 361, and the proof of Theorem 10.44, pp. 371–372.
-/

public section

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If {lean}`p` has as many roots as its degree, $`p = c \prod (X - x)`, then its homogeneous
substitution along {lean}`M` in degree {lean}`n ≥ natDegree p` is
$`c (M_{10} X + M_{11})^{n - \operatorname{natDegree}(p)}` times the product over the roots $`x` of
{lean}`p` of the affine forms $`(M_{00} - x M_{10}) X + (M_{01} - x M_{11})`. -/
theorem homogSubst_eq_C_mul_pow_mul_prod {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    (hroots : p.roots.card = p.natDegree) (M : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst n M = C p.leadingCoeff * (C (M 1 0) * X + C (M 1 1)) ^ (n - p.natDegree) *
      (p.roots.map fun x ↦ C (M 0 0 - x * M 1 0) * X + C (M 0 1 - x * M 1 1)).prod := by
  rw [homogSubst_eq_aeval, homogenize_eq_C_mul_X_pow_mul_prod hn hroots]
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_multiset_prod,
    Multiset.map_map, Function.comp_def, map_sub, algebraMap_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 2
  exact Multiset.map_congr rfl fun x _ ↦ by ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- *Roots of a homogeneous substitution.* If {lean}`p` has as many roots as its degree and
$`M_{00} \ne x M_{10}` at every root $`x` of {lean}`p`, then the roots of the homogeneous
substitution of {lean}`p` along {lean}`M` in degree {lean}`natDegree p` are the images
$`(x M_{11} - M_{01})/(M_{00} - x M_{10})` of the roots $`x` of {lean}`p`, counted with
multiplicity. -/
theorem roots_homogSubst_natDegree {p : K[X]} (hroots : p.roots.card = p.natDegree)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : ∀ x ∈ p.roots, M 0 0 - x * M 1 0 ≠ 0) :
    (p.homogSubst p.natDegree M).roots =
      p.roots.map fun x ↦ (x * M 1 1 - M 0 1) / (M 0 0 - x * M 1 0) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [homogSubst_eq_C_mul_pow_mul_prod le_rfl hroots, Nat.sub_self, pow_zero, mul_one,
    roots_C_mul _ (leadingCoeff_ne_zero.mpr hp), roots_multiset_prod, Multiset.bind_map]
  · refine (Multiset.bind_congr fun x hx ↦ ?_).trans (Multiset.bind_singleton _ _)
    rw [roots_C_mul_X_add_C _ (hM x hx)]
    congr 1
    ring
  · simp only [Multiset.mem_map, not_exists, not_and]
    intro x hx h
    have h1 := degree_linear (b := M 0 1 - x * M 1 1) (hM x hx)
    rw [h, degree_zero] at h1
    exact WithBot.bot_ne_coe h1

/-- *Roots of the interval transform.* Let {lean}`φ : K →+* L` be a homomorphism of fields such that
{lean}`f` has as many roots in {lean}`L` as its degree. If {lean}`b` is not a root of {lean}`f` in
{lean}`L`, the roots in {lean}`L` of the transform $`(1 + y)^n f((a + b y)/(1 + y))`,
$`n = \operatorname{natDegree}(f)`, are the images of the roots of {lean}`f` in {lean}`L` under the
Möbius map $`z \mapsto (z - a)/(b - z)`, counted with multiplicity. -/
theorem roots_map_homogSubst_natDegree_eq_map_div {L : Type*} [Field L] (φ : K →+* L)
    {f : K[X]} (hroots : (f.map φ).roots.card = f.natDegree) {a b : K}
    (hb : φ b ∉ (f.map φ).roots) :
    ((f.homogSubst f.natDegree !![b, a; 1, 1]).map φ).roots =
      (f.map φ).roots.map fun z ↦ (z - φ a) / (φ b - z) := by
  rw [map_homogSubst, ← natDegree_map (p := f) φ,
    roots_homogSubst_natDegree (hroots.trans (natDegree_map φ).symm)]
  · exact Multiset.map_congr rfl fun z _ ↦ by simp
  · intro z hz hz0
    have hzb : φ b = z := by simpa [sub_eq_zero] using hz0
    exact hb (hzb ▸ hz)

end Field

end Polynomial
