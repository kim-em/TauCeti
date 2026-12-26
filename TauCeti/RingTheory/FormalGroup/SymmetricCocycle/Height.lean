/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.NSMul.Basic
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Coboundary
import TauCeti.RingTheory.FormalGroup.Hom.Defect
import TauCeti.RingTheory.FormalGroup.Obstruction
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric 2-cocycles of a formal group law of finite height

Let $`p` be a prime with $`p = 0` in the commutative ring $`R`, and let $`F` be a commutative formal
group law over $`R` whose $`p`-series $`[p]_F(X) = v X^{p^h} + \cdots` has order at least $`p^h` and
a unit coefficient $`v` of $`X^{p^h}`. Over a field of characteristic $`p` this says that $`F` has
height $`h`. Following Lubin and Tate, this file shows that the only obstructions for a symmetric
2-cocycle of $`F` ({name}`FormalGroup.IsSymmetricCocycle`) to be a coboundary
$`g(F(X, Y)) - g(X) - g(Y)` sit in the degrees $`p^i` with $`0 < i < h`.

Let a symmetric 2-cocycle $`\Gamma` vanish below degree $`n \ne 0`; its degree-$`n` part is $`c C_n`
for the Lazard cocycle $`C_n`.

* If $`n` is not a power of $`p`, then $`d_n` is a unit in $`R`, and $`C_n` is the leading term of
  the coboundary of $`d_n^{-1} X^n`.
* If $`n = p^k` with $`k \ge h`, choose $`g_0 = X + \cdots` whose coboundary vanishes below degree
  $`p^h`. Its degree-$`p^h` part is $`-v C_{p^h}`, by the obstruction theory of
  {module}`TauCeti.RingTheory.FormalGroup.Obstruction`. Since $`x \mapsto x^{p^m}` is additive, the
  coboundary of $`g_0^{p^m}` is the $`p^m`-th power of that of $`g_0`
  ({name}`FormalGroup.homDefect_𝔾ₐ_pow_prime_pow`), with leading term $`-v^{p^m} C_{p^{h + m}}`.
* If $`n = p^i` with $`0 < i < h`, no coboundary has a nonzero leading term $`c C_n`: the leading
  term of the coboundary of $`g` in degree $`p^i` is read off the coefficient of $`X^{p^i}` in
  $`g([p]_F(X))`, which vanishes because $`[p]_F` has order $`p^h > p^i`
  ({forward}`FormalGroup.homogeneousComponent_homDefect_𝔾ₐ_eq_zero`).

So in every degree outside $`\{p^i : 0 < i < h\}` the leading term of a symmetric 2-cocycle is the
leading term of a coboundary
({forward}`FormalGroup.IsSymmetricCocycle.exists_succ_le_order_sub_homDefect_𝔾ₐ`).
The corrections in degree $`p^k` have order $`p^{k - h}`, which still tends to infinity, so they
converge: a symmetric 2-cocycle without constant term and without terms of degree at most $`p^i` for
$`0 < i < h` is a coboundary ({forward}`FormalGroup.IsSymmetricCocycle.exists_eq_homDefect_𝔾ₐ`). In
particular every symmetric 2-cocycle without constant term of a law of height one is a
coboundary.

In Lubin–Tate deformation theory, symmetric 2-cocycles modulo coboundaries describe the first-order
deformations of $`F`; these results confine the obstructions to the $`h - 1` degrees $`p^i`,
$`0 < i < h`. Each of these degrees carries exactly one class: if $`\Phi i`, $`0 < i < h`, are
symmetric 2-cocycles vanishing below degree $`p^i` with degree-$`p^i` part $`C_{p^i}`, such as the
cocycles of the derivatives of Lubin and Tate's generic deformation in its parameters, then their
classes form a basis of the symmetric 2-cocycles without constant term modulo coboundaries. They
span ({forward}`FormalGroup.IsSymmetricCocycle.exists_eq_sum_smul_add_homDefect_𝔾ₐ`): degree by
degree, a leading term $`c C_{p^i}` is removed by subtracting $`c \Phi i`, and every other leading
term by a coboundary. They are independent
({forward}`FormalGroup.eq_zero_of_sum_smul_eq_homDefect_𝔾ₐ`): in the first degree $`p^i` with a
nonzero coefficient, a combination of the $`\Phi i` has leading term $`a_i C_{p^i}`, which no
coboundary has.

## Main results

* {forward}`FormalGroup.homogeneousComponent_homDefect_𝔾ₐ_eq_neg_coeff_subst_nsmulSeries`: in
  characteristic $`p`, the degree-$`p^k` part of a coboundary vanishing below degree $`p^k` is
  $`-c C_{p^k}`, for $`c` the coefficient of $`X^{p^k}` in $`g([p]_F(X))`.
* {forward}`FormalGroup.homogeneousComponent_homDefect_𝔾ₐ_eq_zero`: a coboundary vanishing below
  degree $`p^i`, where $`[p]_F` has order greater than $`p^i`, also vanishes in degree $`p^i`.
* {forward}`FormalGroup.IsSymmetricCocycle.exists_succ_le_order_sub_homDefect_𝔾ₐ`: in the nonzero
  degrees outside $`p^i`, $`0 < i < h`, the leading term of a symmetric 2-cocycle is that of a
  coboundary.
* {forward}`FormalGroup.IsSymmetricCocycle.exists_eq_homDefect_𝔾ₐ`: a symmetric 2-cocycle vanishing
  to order greater than $`p^i` for every $`0 < i < h`, and without constant term, is a coboundary.
* {forward}`FormalGroup.IsSymmetricCocycle.exists_eq_sum_smul_add_homDefect_𝔾ₐ` and
  {forward}`FormalGroup.eq_zero_of_sum_smul_eq_homDefect_𝔾ₐ`: for symmetric 2-cocycles $`\Phi i`
  with leading term $`C_{p^i}`, $`0 < i < h`, every symmetric 2-cocycle without constant term is
  uniquely $`\sum a_i \Phi i` modulo coboundaries.

## References

* J. Lubin and J. Tate, _Formal moduli for one-parameter formal Lie groups_, Bull. Soc. Math.
  France 94 (1966), §1–§2.
* M. Lazard, _Sur les groupes de Lie formels à un paramètre_, Bull. Soc. Math. France 83 (1955).
* M. Hazewinkel, _Formal Groups and Applications_, §22.
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {R : Type*} [CommRing R] {F : FormalGroup R} {p h : ℕ}

variable [F.IsComm]

/-- *The degree-$`p^k` part of a coboundary.* Let {lean}`p` be a prime with $`p = 0` in {lean}`R`.
If the coboundary $`g(F(X, Y)) - g(X) - g(Y)` of a power series {lean}`g` vanishes below degree
$`p^k`, its degree-$`p^k` part is $`-c C_{p^k}`, where $`c` is the coefficient of $`X^{p^k}` in
$`g([p]_F(X))`. -/
theorem homogeneousComponent_homDefect_𝔾ₐ_eq_neg_coeff_subst_nsmulSeries (hp : p.Prime)
    (hpR : (p : R) = 0) {g : PowerSeries R} {k : ℕ}
    (hgk : ((p ^ k : ℕ) : ℕ∞) ≤ (F.homDefect 𝔾ₐ g).order) :
    homogeneousComponent (p ^ k) (F.homDefect 𝔾ₐ g) =
      ↑((-PowerSeries.coeff (p ^ k) (PowerSeries.subst (F.nsmulSeries p) g)) •
        TauCeti.lazardCocycle (p ^ k) R) := by
  -- the coboundary has no constant term, so neither has `g`
  have hg : PowerSeries.constantCoeff g = 0 := by
    simpa using one_le_order_iff_constCoeff_eq_zero.mp
      ((Nat.one_le_cast.mpr (Nat.one_le_pow _ _ hp.pos)).trans hgk)
  rw [homogeneousComponent_homDefect_eq_smul_lazardCocycle hg hp hpR hgk,
    nsmulSeries_𝔾ₐ_eq_zero hpR, PowerSeries.subst_zero, zero_sub, map_neg]

/-- *Coboundaries vanish in the degrees $`p^i` below the height.* Let {lean}`p` be a prime and let
$`[p]_F` have order greater than $`p^i`, so that $`p = 0` in {lean}`R`. If the coboundary
$`g(F(X, Y)) - g(X) - g(Y)` of a power series {lean}`g` vanishes below degree $`p^i`, it also
vanishes in degree $`p^i`. In particular no coboundary has leading term $`c C_{p^i}` with
$`c \ne 0`. -/
theorem homogeneousComponent_homDefect_𝔾ₐ_eq_zero (hp : p.Prime) {i : ℕ}
    (hF : ((p ^ i : ℕ) : ℕ∞) < (F.nsmulSeries p).order) {g : PowerSeries R}
    (hgi : ((p ^ i : ℕ) : ℕ∞) ≤ (F.homDefect 𝔾ₐ g).order) :
    homogeneousComponent (p ^ i) (F.homDefect 𝔾ₐ g) = 0 := by
  have hpR : (p : R) = 0 := F.natCast_eq_zero_of_two_le_order_nsmulSeries <| by
    have h1 : ((1 : ℕ) : ℕ∞) ≤ ((p ^ i : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.one_le_pow _ _ hp.pos)
    simpa [one_add_one_eq_two] using Order.add_one_le_of_lt (h1.trans_lt hF)
  have hg : PowerSeries.constantCoeff g = 0 := by
    simpa using one_le_order_iff_constCoeff_eq_zero.mp
      ((Nat.one_le_cast.mpr (Nat.one_le_pow _ _ hp.pos)).trans hgi)
  -- the leading coefficient is minus that of `X^(pⁱ)` in `g([p]_F(X))`, which vanishes
  rw [homogeneousComponent_homDefect_𝔾ₐ_eq_neg_coeff_subst_nsmulSeries hp hpR hgi,
    PowerSeries.coeff_subst_eq_mul (F.constantCoeff_nsmulSeries p) hg hF.le,
    PowerSeries.coeff_of_lt_order _ hF]
  simp

/-- If the coboundary of $`g = X + \cdots` vanishes below degree $`p^h`, then the coboundary of
$`g^{p^m}` vanishes below degree $`p^{h + m}`, with leading term $`-v^{p^m} C_{p^{h + m}}`,
where $`v` is the coefficient of $`X^{p^h}` in $`[p]_F`. -/
private theorem homogeneousComponent_homDefect_𝔾ₐ_pow (hp : p.Prime) (hpR : (p : R) = 0)
    (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order) {g : PowerSeries R}
    (hg₀ : PowerSeries.constantCoeff g = 0) (hg₁ : PowerSeries.coeff 1 g = 1)
    (hgh : ((p ^ h : ℕ) : ℕ∞) ≤ (F.homDefect 𝔾ₐ g).order) (m : ℕ) :
    ((p ^ (h + m) : ℕ) : ℕ∞) ≤ (F.homDefect 𝔾ₐ (g ^ p ^ m)).order ∧
      homogeneousComponent (p ^ (h + m)) (F.homDefect 𝔾ₐ (g ^ p ^ m)) =
        ↑((-PowerSeries.coeff (p ^ h) (F.nsmulSeries p) ^ p ^ m) •
          TauCeti.lazardCocycle (p ^ (h + m)) R) := by
  have hord : ((p ^ (h + m) : ℕ) : ℕ∞) ≤ (F.homDefect 𝔾ₐ (g ^ p ^ m)).order := by
    rw [F.homDefect_𝔾ₐ_pow_prime_pow hp hpR]
    calc ((p ^ (h + m) : ℕ) : ℕ∞) = p ^ m • ((p ^ h : ℕ) : ℕ∞) := by
          rw [nsmul_eq_mul, pow_add]
          push_cast
          ring
      _ ≤ p ^ m • (F.homDefect 𝔾ₐ g).order := nsmul_le_nsmul_right hgh _
      _ ≤ _ := le_order_pow _
  refine ⟨hord, ?_⟩
  -- `y = g([p]_F(X))` vanishes below degree `pʰ`, with coefficient `v` of `X^(pʰ)`
  set y := PowerSeries.subst (F.nsmulSeries p) g
  have hy : PowerSeries.coeff (p ^ h) y = PowerSeries.coeff (p ^ h) (F.nsmulSeries p) := by
    rw [PowerSeries.coeff_subst_eq_mul (F.constantCoeff_nsmulSeries p) hg₀ hF, hg₁]
    simp
  have hyo : ((p ^ h : ℕ) : ℕ∞) ≤ PowerSeries.order y :=
    hF.trans (PowerSeries.le_order_subst_right' (F.constantCoeff_nsmulSeries p) hg₀)
  rw [homogeneousComponent_homDefect_𝔾ₐ_eq_neg_coeff_subst_nsmulSeries hp hpR hord,
    PowerSeries.subst_pow (.of_constantCoeff_zero' (F.constantCoeff_nsmulSeries p)), pow_add,
    PowerSeries.coeff_pow_mul_of_le_order hyo, hy]

/-- *Leading terms of symmetric 2-cocycles outside the degrees $`p^i`, $`0 < i < h`.* Let {lean}`p`
be a prime with $`p = 0` in {lean}`R`, and let $`[p]_F` have order at least $`p^h` and a unit
coefficient of $`X^{p^h}`. If a symmetric 2-cocycle {lean}`Γ` vanishes below degree $`n \ne 0`, and
$`n \ne p^i` for $`0 < i < h`, then {lean}`Γ` agrees up to degree {lean}`n` with the coboundary of
some $`g` without constant term: $`\Gamma - (g(F(X, Y)) - g(X) - g(Y))` vanishes below degree
$`n + 1`. Moreover $`g` vanishes below degree $`n / p^h`, so that these corrections converge. -/
theorem IsSymmetricCocycle.exists_succ_le_order_sub_homDefect_𝔾ₐ (hp : p.Prime)
    (hpR : (p : R) = 0) (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order)
    (hv : IsUnit (PowerSeries.coeff (p ^ h) (F.nsmulSeries p)))
    {Γ : MvPowerSeries (Fin 2) R} (hΓ : F.IsSymmetricCocycle Γ) {n : ℕ} (hn₀ : n ≠ 0)
    (hn : ∀ i, 0 < i → i < h → n ≠ p ^ i) (hΓn : n ≤ Γ.order) :
    ∃ g : PowerSeries R, PowerSeries.constantCoeff g = 0 ∧ ((n / p ^ h : ℕ) : ℕ∞) ≤ g.order ∧
      ((n + 1 : ℕ) : ℕ∞) ≤ (Γ - F.homDefect 𝔾ₐ g).order := by
  obtain ⟨c, hc⟩ := hΓ.exists_homogeneousComponent_eq_smul_lazardCocycle hn₀ hΓn
  -- it suffices that the coboundary of `g` vanishes below degree `n` with degree-`n` part `c C_n`
  have hclose (g : PowerSeries R) (hgn : (n : ℕ∞) ≤ (F.homDefect 𝔾ₐ g).order)
      (hgc : homogeneousComponent n (F.homDefect 𝔾ₐ g) = ↑(c • TauCeti.lazardCocycle n R)) :
      ((n + 1 : ℕ) : ℕ∞) ≤ (Γ - F.homDefect 𝔾ₐ g).order :=
    succ_le_order_of_homogeneousComponent_eq_zero (le_order_sub hΓn hgn)
      (by rw [map_sub, hc, hgc, sub_self])
  by_cases hpow : ∃ k, n = p ^ k
  · obtain ⟨k, rfl⟩ := hpow
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · -- in degree `1` the leading term vanishes, since `C₁ = 0`
      refine ⟨0, map_zero _, by simp, ?_⟩
      rw [homDefect_zero, sub_zero]
      refine succ_le_order_of_homogeneousComponent_eq_zero hΓn ?_
      rw [hc, pow_zero, TauCeti.lazardCocycle_eq_zero_of_lt_two one_lt_two, smul_zero,
        MvPolynomial.coe_zero]
    -- in degree `p^(h + m)` the leading term is a multiple of that of the coboundary of
    -- `g₀ ^ (p ^ m)`, for `g₀ = X + ⋯` whose coboundary vanishes below degree `pʰ`
    have hkh : h ≤ k := by
      by_contra hlt
      exact hn k hk (by omega) rfl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkh
    obtain ⟨g₀, hg₀, hg₁, hgh⟩ := exists_le_order_homDefect_of_le_order_nsmulSeries (G := 𝔾ₐ) hp hF
      (by rw [nsmulSeries_𝔾ₐ_eq_zero hpR, PowerSeries.order_zero]; exact le_top)
    obtain ⟨hord, hcomp⟩ := homogeneousComponent_homDefect_𝔾ₐ_pow hp hpR hF hg₀ hg₁ hgh m
    have hu := hv.pow (p ^ m)
    refine ⟨(-c * ↑hu.unit⁻¹) • g₀ ^ p ^ m, ?_, ?_, hclose _ ?_ ?_⟩
    · simp [hg₀, hp.ne_zero]
    · rw [pow_add, Nat.mul_div_cancel_left _ (pow_pos hp.pos h)]
      exact (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (p ^ m) hg₀).trans
        PowerSeries.le_order_smul
    · rw [homDefect_𝔾ₐ_smul]
      exact hord.trans le_order_smul
    · rw [homDefect_𝔾ₐ_smul, map_smul, hcomp, ← MvPolynomial.coe_smul, smul_smul, neg_mul,
        neg_mul_neg, mul_assoc, hu.val_inv_mul, mul_one]
  · -- `d_n` is prime to `p`, and `C_n` is the leading term of the coboundary of `d_n⁻¹ Xⁿ`
    have hd := TauCeti.isUnit_lazardGcd hp hpR hn₀ hpow
    have hXn : (n : ℕ∞) ≤ ((c * ↑hd.unit⁻¹) • PowerSeries.X ^ n : PowerSeries R).order :=
      PowerSeries.nat_le_order _ _ fun i hi ↦ by simp [PowerSeries.coeff_X_pow, hi.ne]
    refine ⟨(c * ↑hd.unit⁻¹) • PowerSeries.X ^ n, by simp [hn₀], ?_,
      hclose _ (F.le_order_homDefect_𝔾ₐ hXn) ?_⟩
    · exact (Nat.cast_le.mpr (Nat.div_le_self n _)).trans hXn
    · have h := F.homogeneousComponent_homDefect_add_sub (G := 𝔾ₐ) (f := 0) (by simp) hn₀
        (c * ↑hd.unit⁻¹)
      rw [_root_.zero_add, homDefect_zero, sub_zero] at h
      rw [h, ← TauCeti.lazardGcd_nsmul_lazardCocycle hn₀, ← Nat.cast_smul_eq_nsmul R, smul_smul,
        mul_assoc, hd.val_inv_mul, mul_one]

/-- One step towards {forward}`IsSymmetricCocycle.exists_eq_homDefect_𝔾ₐ`: if $`\Gamma - \delta g`
vanishes below degree $`n \ne 0`, a correction $`e` vanishing below degree $`n / p^h` makes
$`\Gamma - \delta(g + e)` vanish below degree $`n + 1`. In the degrees $`p^i`, $`0 < i < h`, the
correction is zero, since both {lean}`Γ` and the coboundary $`\delta g` vanish there. -/
private theorem IsSymmetricCocycle.exists_succ_le_order_sub_homDefect_𝔾ₐ_add (hp : p.Prime)
    (hpR : (p : R) = 0) (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order)
    (hv : IsUnit (PowerSeries.coeff (p ^ h) (F.nsmulSeries p)))
    {Γ : MvPowerSeries (Fin 2) R} (hΓ : F.IsSymmetricCocycle Γ)
    (hΓh : ∀ i, 0 < i → i < h → ((p ^ i : ℕ) : ℕ∞) < Γ.order) {n : ℕ} (hn : n ≠ 0)
    {g : PowerSeries R} (hgn : (n : ℕ∞) ≤ (Γ - F.homDefect 𝔾ₐ g).order) :
    ∃ e : PowerSeries R, PowerSeries.constantCoeff e = 0 ∧ ((n / p ^ h : ℕ) : ℕ∞) ≤ e.order ∧
      ((n + 1 : ℕ) : ℕ∞) ≤ (Γ - F.homDefect 𝔾ₐ (g + e)).order := by
  by_cases hpow : ∃ i, 0 < i ∧ i < h ∧ n = p ^ i
  · obtain ⟨i, hi₀, hih, rfl⟩ := hpow
    refine ⟨0, map_zero _, by simp, ?_⟩
    have hδ : ((p ^ i : ℕ) : ℕ∞) ≤ (F.homDefect 𝔾ₐ g).order := by
      simpa using le_order_sub (hΓh i hi₀ hih).le hgn
    rw [_root_.add_zero]
    refine succ_le_order_of_homogeneousComponent_eq_zero hgn ?_
    rw [map_sub, homogeneousComponent_of_lt_order_eq_zero (hΓh i hi₀ hih),
      homogeneousComponent_homDefect_𝔾ₐ_eq_zero hp
        ((Nat.cast_lt.mpr (Nat.pow_lt_pow_right hp.one_lt hih)).trans_le hF) hδ, sub_zero]
  · push Not at hpow
    obtain ⟨e, he₀, he, hlt⟩ := (hΓ.sub (F.isSymmetricCocycle_homDefect_𝔾ₐ g)
      ).exists_succ_le_order_sub_homDefect_𝔾ₐ hp hpR hF hv hn hpow hgn
    exact ⟨e, he₀, he, by rwa [homDefect_𝔾ₐ_add, ← sub_sub]⟩

/-- Successive approximations to a series whose coboundary is a given cocycle: step $`n` adds the
correction $`e(n + 1, g)` to the current approximation $`g`. -/
private noncomputable def approx (e : ℕ → PowerSeries R → PowerSeries R) : ℕ → PowerSeries R
  | 0 => 0
  | n + 1 => approx e n + e (n + 1) (approx e n)

/-- *Lubin–Tate: symmetric 2-cocycles of order beyond the degrees $`p^i`, $`0 < i < h`, are
coboundaries.* Let {lean}`p` be a prime with $`p = 0` in {lean}`R`, and let {lean}`F` be a
commutative formal group law whose {lean}`p`-series has order at least $`p^h` and a unit coefficient
of $`X^{p^h}`, for instance a law of height {lean}`h` over a field of characteristic {lean}`p`. Let
{lean}`Γ` be a symmetric 2-cocycle of {lean}`F` without constant term that vanishes to order greater
than $`p^i` for every $`0 < i < h`. Then $`\Gamma = g(F(X, Y)) - g(X) - g(Y)` for a power series
$`g` without constant term. -/
theorem IsSymmetricCocycle.exists_eq_homDefect_𝔾ₐ (hp : p.Prime) (hpR : (p : R) = 0)
    (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order)
    (hv : IsUnit (PowerSeries.coeff (p ^ h) (F.nsmulSeries p)))
    {Γ : MvPowerSeries (Fin 2) R} (hΓ : F.IsSymmetricCocycle Γ) (hΓ₀ : constantCoeff Γ = 0)
    (hΓh : ∀ i, 0 < i → i < h → ((p ^ i : ℕ) : ℕ∞) < Γ.order) :
    ∃ g : PowerSeries R, PowerSeries.constantCoeff g = 0 ∧ Γ = F.homDefect 𝔾ₐ g := by
  choose! e he using fun (n : ℕ) (g : PowerSeries R) (hn : n ≠ 0)
    (hgn : (n : ℕ∞) ≤ (Γ - F.homDefect 𝔾ₐ g).order) ↦
    hΓ.exists_succ_le_order_sub_homDefect_𝔾ₐ_add hp hpR hF hv hΓh hn hgn
  -- the approximations: `Γ - δ(approx e n)` vanishes below degree `n + 1`
  have key (n : ℕ) : PowerSeries.constantCoeff (approx e n) = 0 ∧
      ((n + 1 : ℕ) : ℕ∞) ≤ (Γ - F.homDefect 𝔾ₐ (approx e n)).order := by
    induction n with
    | zero =>
      rw [approx, homDefect_zero, sub_zero, Nat.zero_add, Nat.cast_one,
        one_le_order_iff_constCoeff_eq_zero]
      exact ⟨map_zero _, hΓ₀⟩
    | succ n ih =>
      obtain ⟨he₀, -, hlt⟩ := he (n + 1) (approx e n) n.succ_ne_zero ih.2
      exact ⟨by rw [approx, map_add, ih.1, he₀, _root_.add_zero], hlt⟩
  -- the corrections after step `a` vanish below degree `a / pʰ`
  have hstab (a k : ℕ) : ((a / p ^ h : ℕ) : ℕ∞) ≤ (approx e (a + k) - approx e a).order := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := (he (a + k + 1) (approx e (a + k)) (by omega) (key _).2).2.1
      rw [show approx e (a + (k + 1)) - approx e a =
        e (a + k + 1) (approx e (a + k)) + (approx e (a + k) - approx e a) by
          rw [← add_assoc, approx]
          abel]
      refine (le_min (hk.trans' ?_) ih).trans (PowerSeries.min_order_le_order_add _ _)
      exact Nat.cast_le.mpr (Nat.div_le_div_right (by omega))
  -- the limit of the approximations along the multiples of `pʰ`
  obtain ⟨g, hlim⟩ := PowerSeries.exists_forall_le_order_sub
    (f := fun m ↦ approx e (m * p ^ h)) fun m ↦ by
      have := hstab (m * p ^ h) (p ^ h)
      rwa [Nat.mul_div_cancel _ (pow_pos hp.pos h), ← Nat.succ_mul] at this
  refine ⟨g, ?_, ?_⟩
  · have h₁ := PowerSeries.coeff_of_lt_order 0 ((hlim 1).trans_lt' (by simp))
    rwa [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (key _).1, sub_zero] at h₁
  · -- `Γ - δg` vanishes below every degree
    refine sub_eq_zero.mp (order_eq_top_iff.mp (top_le_iff.mp
      (ENat.forall_natCast_le_iff_le.mp fun m _ ↦ ?_)))
    have hdiff := F.le_order_homDefect_𝔾ₐ (hlim m)
    rw [homDefect_𝔾ₐ_sub] at hdiff
    have h := le_order_sub ((key (m * p ^ h)).2.trans' (Nat.cast_le.mpr ?_)) hdiff
    · rwa [sub_sub_sub_cancel_right] at h
    · nlinarith [Nat.one_le_pow h p hp.pos]

/-! ### A basis of the symmetric 2-cocycles modulo coboundaries -/

/-- *Independence modulo coboundaries.* Let {lean}`p` be a prime and let $`[p]_F` have order at
least $`p^h`, so that $`p = 0` in {lean}`R`. Let {lean}`Φ i`, for $`0 < i < h`, vanish below degree
$`p^i` with degree-$`p^i` part the Lazard cocycle $`C_{p^i}`. If a combination $`\sum a_i \Phi i` is
a coboundary $`g(F(X, Y)) - g(X) - g(Y)`, then every $`a_i` vanishes: no coboundary has a nonzero
leading term in the degrees $`p^i`, $`0 < i < h`. -/
theorem eq_zero_of_sum_smul_eq_homDefect_𝔾ₐ (hp : p.Prime)
    (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order) {Φ : ℕ → MvPowerSeries (Fin 2) R}
    (hΦo : ∀ i, 0 < i → i < h → ((p ^ i : ℕ) : ℕ∞) ≤ (Φ i).order)
    (hΦc : ∀ i, 0 < i → i < h →
      homogeneousComponent (p ^ i) (Φ i) = ↑(TauCeti.lazardCocycle (p ^ i) R))
    {a : ℕ → R} {g : PowerSeries R}
    (hag : ∑ i ∈ Finset.Ioo 0 h, a i • Φ i = F.homDefect 𝔾ₐ g) {i : ℕ} (hi₀ : 0 < i)
    (hih : i < h) : a i = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  -- the earlier coefficients vanish, so every term vanishes below degree `pⁱ`, and only the
  -- `i`-th term contributes in degree `pⁱ`
  have hterm (j : ℕ) (hj : j ∈ Finset.Ioo 0 h) : ((p ^ i : ℕ) : ℕ∞) ≤ (a j • Φ j).order ∧
      homogeneousComponent (p ^ i) (a j • Φ j) =
        if j = i then ↑(a i • TauCeti.lazardCocycle (p ^ i) R) else 0 := by
    rw [Finset.mem_Ioo] at hj
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp [ih j hji hj.1 (hji.trans hih), hji.ne]
    · refine ⟨(hΦo j hj.1 hj.2).trans le_order_smul, ?_⟩
      simp [hΦc j hj.1 hj.2]
    · have hlt : ((p ^ i : ℕ) : ℕ∞) < (Φ j).order :=
        (Nat.cast_lt.mpr (Nat.pow_lt_pow_right hp.one_lt hij)).trans_le (hΦo j hj.1 hj.2)
      refine ⟨hlt.le.trans le_order_smul, ?_⟩
      simp [hij.ne', homogeneousComponent_of_lt_order_eq_zero hlt]
  have hord : ((p ^ i : ℕ) : ℕ∞) ≤ (F.homDefect 𝔾ₐ g).order := by
    rw [← hag]
    exact le_order_sum fun j hj ↦ (hterm j hj).1
  -- the coboundary vanishes in degree `pⁱ`, while the combination has degree-`pⁱ` part `aᵢ C_(pⁱ)`
  have hcomp := homogeneousComponent_homDefect_𝔾ₐ_eq_zero hp
    ((Nat.cast_lt.mpr (Nat.pow_lt_pow_right hp.one_lt hih)).trans_le hF) hord
  rw [← hag, map_sum, Finset.sum_congr rfl fun j hj ↦ (hterm j hj).2, Finset.sum_ite_eq'] at hcomp
  simp only [Finset.mem_Ioo, hi₀, hih, and_self, ↓reduceIte, MvPolynomial.coe_eq_zero_iff] at hcomp
  exact (TauCeti.smul_lazardCocycle_eq_zero_iff
    (hp.two_le.trans (Nat.le_self_pow hi₀.ne' p))).mp hcomp

/-- The remainder $`\Psi - \sum a_i \Phi i - \delta g` of a symmetric 2-cocycle {lean}`Ψ`, for
symmetric 2-cocycles $`\Phi i`, is a symmetric 2-cocycle. -/
private theorem IsSymmetricCocycle.sub_sum_smul_sub_homDefect_𝔾ₐ
    {Φ : ℕ → MvPowerSeries (Fin 2) R} (hΦ : ∀ i, 0 < i → i < h → F.IsSymmetricCocycle (Φ i))
    {Ψ : MvPowerSeries (Fin 2) R} (hΨ : F.IsSymmetricCocycle Ψ) (a : ℕ → R) (g : PowerSeries R) :
    F.IsSymmetricCocycle (Ψ - ∑ i ∈ Finset.Ioo 0 h, a i • Φ i - F.homDefect 𝔾ₐ g) :=
  (hΨ.sub (IsSymmetricCocycle.sum fun i hi ↦
    (hΦ i (Finset.mem_Ioo.mp hi).1 (Finset.mem_Ioo.mp hi).2).smul (a i))).sub
    (F.isSymmetricCocycle_homDefect_𝔾ₐ g)

/-- One step towards {forward}`IsSymmetricCocycle.exists_eq_sum_smul_add_homDefect_𝔾ₐ`: if
$`\Psi - \sum a_i \Phi i - \delta g` vanishes below degree $`n \ne 0`, then changing $`a_i` when
$`n = p^i` with $`0 < i < h`, and {lean}`g` otherwise, makes it vanish below degree $`n + 1`. -/
private theorem IsSymmetricCocycle.exists_succ_le_order_sub_sum_smul_sub_homDefect_𝔾ₐ
    (hp : p.Prime) (hpR : (p : R) = 0) (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order)
    (hv : IsUnit (PowerSeries.coeff (p ^ h) (F.nsmulSeries p)))
    {Φ : ℕ → MvPowerSeries (Fin 2) R} (hΦ : ∀ i, 0 < i → i < h → F.IsSymmetricCocycle (Φ i))
    (hΦo : ∀ i, 0 < i → i < h → ((p ^ i : ℕ) : ℕ∞) ≤ (Φ i).order)
    (hΦc : ∀ i, 0 < i → i < h →
      homogeneousComponent (p ^ i) (Φ i) = ↑(TauCeti.lazardCocycle (p ^ i) R))
    {Ψ : MvPowerSeries (Fin 2) R} (hΨ : F.IsSymmetricCocycle Ψ) {n : ℕ} (hn : n ≠ 0)
    {a : ℕ → R} {g : PowerSeries R} (hg₀ : PowerSeries.constantCoeff g = 0)
    (hagn : (n : ℕ∞) ≤ (Ψ - ∑ i ∈ Finset.Ioo 0 h, a i • Φ i - F.homDefect 𝔾ₐ g).order) :
    ∃ (b : ℕ → R) (e : PowerSeries R), PowerSeries.constantCoeff e = 0 ∧
      ((n + 1 : ℕ) : ℕ∞) ≤ (Ψ - ∑ i ∈ Finset.Ioo 0 h, b i • Φ i - F.homDefect 𝔾ₐ e).order := by
  have hrem := hΨ.sub_sum_smul_sub_homDefect_𝔾ₐ hΦ a g
  by_cases hpow : ∃ i, 0 < i ∧ i < h ∧ n = p ^ i
  · -- in degree `pⁱ` the leading term is `c C_(pⁱ)`, removed by adding `c` to `aᵢ`
    obtain ⟨i, hi₀, hih, rfl⟩ := hpow
    obtain ⟨c, hc⟩ := hrem.exists_homogeneousComponent_eq_smul_lazardCocycle hn hagn
    refine ⟨a + Pi.single i c, g, hg₀, ?_⟩
    have hsum : ∑ j ∈ Finset.Ioo 0 h, (a + Pi.single i c : ℕ → R) j • Φ j =
        ∑ j ∈ Finset.Ioo 0 h, a j • Φ j + c • Φ i := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_right_inj]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ioo.mpr ⟨hi₀, hih⟩) fun j _ hji ↦ by
        simp [hji], Pi.single_eq_same]
    rw [hsum, sub_add_eq_sub_sub, sub_right_comm]
    refine succ_le_order_of_homogeneousComponent_eq_zero
      (le_order_sub hagn ((hΦo i hi₀ hih).trans le_order_smul)) ?_
    rw [map_sub, hc, map_smul, hΦc i hi₀ hih, MvPolynomial.coe_smul, sub_self]
  · -- elsewhere the leading term is that of a coboundary
    push Not at hpow
    obtain ⟨e, he₀, -, hlt⟩ :=
      hrem.exists_succ_le_order_sub_homDefect_𝔾ₐ hp hpR hF hv hn hpow hagn
    refine ⟨a, g + e, by rw [map_add, hg₀, he₀, _root_.add_zero], ?_⟩
    rwa [homDefect_𝔾ₐ_add, ← sub_sub]

/-- *Lubin–Tate: the symmetric 2-cocycles modulo coboundaries are spanned by $`h - 1` classes.* Let
{lean}`p` be a prime with $`p = 0` in {lean}`R`, and let {lean}`F` be a commutative formal group law
whose {lean}`p`-series has order at least $`p^h` and a unit coefficient of $`X^{p^h}`, for instance
a law of height {lean}`h` over a field of characteristic {lean}`p`. Let $`\Phi i`, for $`0 < i < h`,
be symmetric 2-cocycles of {lean}`F` vanishing below degree $`p^i` with degree-$`p^i` part the
Lazard cocycle $`C_{p^i}`. Then every symmetric 2-cocycle {lean}`Ψ` of {lean}`F` without constant
term is $`\sum a_i \Phi i + (g(F(X, Y)) - g(X) - g(Y))` for some coefficients $`a_i` and a power
series $`g` without constant term.

Together with {name}`FormalGroup.eq_zero_of_sum_smul_eq_homDefect_𝔾ₐ`, the classes of the $`\Phi i`
form a basis of the symmetric 2-cocycles modulo coboundaries. -/
theorem IsSymmetricCocycle.exists_eq_sum_smul_add_homDefect_𝔾ₐ (hp : p.Prime)
    (hpR : (p : R) = 0) (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order)
    (hv : IsUnit (PowerSeries.coeff (p ^ h) (F.nsmulSeries p)))
    {Φ : ℕ → MvPowerSeries (Fin 2) R} (hΦ : ∀ i, 0 < i → i < h → F.IsSymmetricCocycle (Φ i))
    (hΦo : ∀ i, 0 < i → i < h → ((p ^ i : ℕ) : ℕ∞) ≤ (Φ i).order)
    (hΦc : ∀ i, 0 < i → i < h →
      homogeneousComponent (p ^ i) (Φ i) = ↑(TauCeti.lazardCocycle (p ^ i) R))
    {Ψ : MvPowerSeries (Fin 2) R} (hΨ : F.IsSymmetricCocycle Ψ) (hΨ₀ : constantCoeff Ψ = 0) :
    ∃ (a : ℕ → R) (g : PowerSeries R), PowerSeries.constantCoeff g = 0 ∧
      Ψ = ∑ i ∈ Finset.Ioo 0 h, a i • Φ i + F.homDefect 𝔾ₐ g := by
  -- match `Ψ` degree by degree up to degree `pʰ`
  have key (n : ℕ) : ∃ (a : ℕ → R) (g : PowerSeries R), PowerSeries.constantCoeff g = 0 ∧
      ((n + 1 : ℕ) : ℕ∞) ≤ (Ψ - ∑ i ∈ Finset.Ioo 0 h, a i • Φ i - F.homDefect 𝔾ₐ g).order := by
    induction n with
    | zero =>
      refine ⟨0, 0, map_zero _, ?_⟩
      simpa [one_le_order_iff_constCoeff_eq_zero] using hΨ₀
    | succ n ih =>
      obtain ⟨a, g, hg₀, hag⟩ := ih
      exact hΨ.exists_succ_le_order_sub_sum_smul_sub_homDefect_𝔾ₐ hp hpR hF hv hΦ hΦo hΦc
        n.succ_ne_zero hg₀ hag
  obtain ⟨a, g, hg₀, hag⟩ := key (p ^ h)
  -- the remainder vanishes beyond the degrees `pⁱ`, `0 < i < h`, so it is a coboundary
  obtain ⟨e, he₀, he⟩ := (hΨ.sub_sum_smul_sub_homDefect_𝔾ₐ hΦ a g).exists_eq_homDefect_𝔾ₐ hp hpR
    hF hv (one_le_order_iff_constCoeff_eq_zero.mp
      ((Nat.one_le_cast.mpr (Nat.le_add_left 1 _)).trans hag))
    fun i _ hih ↦ (Nat.cast_lt.mpr (Nat.lt_succ_of_le
      (Nat.pow_le_pow_right hp.pos hih.le))).trans_le hag
  refine ⟨a, g + e, by rw [map_add, hg₀, he₀, _root_.add_zero], ?_⟩
  rw [homDefect_𝔾ₐ_add, ← he]
  abel

end FormalGroup
