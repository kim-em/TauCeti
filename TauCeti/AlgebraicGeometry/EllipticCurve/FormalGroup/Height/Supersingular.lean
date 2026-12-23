/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Order
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal-group height and supersingularity of elliptic curves at every prime

Let $`W` be an elliptic curve over a field $`K`, with formal group law
$`\hat{E} = \operatorname{formalGroup}(W)`. Using the identification
$`\operatorname{ord}([n]_{\hat{E}}) = \deg_i [n]` and nonvanishing $`[n]_{\hat{E}} \ne 0` (for
$`n \ne 0`) from {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Order`, when $`K` has
prime characteristic $`p`, multiplication by $`p` has total degree $`p^2` and factors as
$`[p] = V \circ F` with $`F` purely inseparable of degree $`p` and $`V` of prime degree $`p`.
Comparing $`\deg_s [p] \cdot \deg_i [p] = p^2` with the Verschiebung criteria of
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular` yields the
complete formal-group height stratification at every prime $`p` (including $`p = 2` and $`p = 3`,
Silverman V.3.1):

* $`W` is ordinary at $`p` if and only if {forward_lean}`Ê` has height $`1`, equivalently if and
  only if the coefficient of $`T^{p - 1}` in the invariant differential of {forward_lean}`Ê` is
  nonzero;
* $`W` is supersingular at $`p` if and only if {forward_lean}`Ê` has height $`2`, equivalently if
  and only if its height exceeds $`1`, equivalently if and only if the coefficient of $`T^{p - 1}`
  in the invariant differential vanishes;
* the formal group of an elliptic curve in characteristic $`p` always has height $`1` or $`2`
  (never $`\top` and never $`\ge 3`).

Because every isogeny $`\varphi : W_1 \to W_2` induces a nonzero formal-group homomorphism
$`\operatorname{formalGroupHom}(\varphi) : \operatorname{FormalGroupHom}(\operatorname{formalGroup}(W_1), \operatorname{formalGroup}(W_2))`,
formal-group height — and hence ordinarity and supersingularity — are invariant under arbitrary
isogenies. As a separate application of the order bounds and cuspidal vanishing in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Order`, the family-level truncation of
Landweber height ideals over arbitrary commutative rings is proved in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Bound`.

## Main results

* {forward}`WeierstrassCurve.isOrdinary_iff_height_formalGroup_eq_one` and
  {forward}`WeierstrassCurve.isSupersingular_iff_height_formalGroup_eq_two`: an elliptic curve in
  prime characteristic $`p` is ordinary iff $`\operatorname{height}(p, \hat{E}) = 1`, and in
  arbitrary characteristic $`p` (prime or zero) is supersingular iff
  $`\operatorname{height}(p, \hat{E}) = 2`.
* {forward}`WeierstrassCurve.height_formalGroup_eq_one_or_eq_two` and
  {forward}`WeierstrassCurve.height_formalGroup_le_two`: the formal group of an elliptic curve in
  prime characteristic $`p` has height $`1` or $`2`.
* {forward}`WeierstrassCurve.isOrdinary_iff_coeff_invariantDifferential_formalGroup_ne_zero`,
  {forward}`WeierstrassCurve.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero`,
  and
  {forward}`WeierstrassCurve.height_formalGroup_eq_two_iff_coeff_invariantDifferential_formalGroup_eq_zero`:
  characterizations of ordinarity, supersingularity, and height $`2` via the coefficient of
  $`T^{p - 1}` in the invariant differential (the Hasse invariant in prime characteristic).
* {forward}`TauCeti.Isogeny.height_formalGroup_eq`, {forward}`TauCeti.Isogeny.isSupersingular_iff`,
  and {forward}`TauCeti.Isogeny.isOrdinary_iff`: formal-group height, supersingularity, and
  ordinarity of elliptic curves are invariant under arbitrary isogenies.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.4, IV.7 and V.3.1.
* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §12.4.
-/

public section

open TauCeti.Isogeny

/-! ### Formal-group height of elliptic curves over fields -/

namespace WeierstrassCurve

section FieldHeight

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- *For $`p \ne 0`, the formal group of an elliptic curve over a field has finite
{lean}`p`-height.* -/
theorem height_formalGroup_ne_top {p : ℕ} (hp : p ≠ 0) : (formalGroup W).height p ≠ ⊤ := by
  rw [Ne, FormalGroup.height_eq_top_iff]
  exact W.nsmulSeries_formalGroup_ne_zero hp

/-- *An elliptic curve in characteristic {lean}`p` (prime or zero) is supersingular if and only if
its formal group has height $`2`* (Silverman V.3.1 in prime characteristic; in characteristic zero,
$`p = 0`, neither condition holds since {lean}`¬ W.IsSupersingular 0` and
$`\operatorname{height}(0, \hat{E}) = \top`). -/
theorem isSupersingular_iff_height_formalGroup_eq_two {p : ℕ} [CharP K p] :
    W.IsSupersingular p ↔ (formalGroup W).height p = 2 := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    have : ExpChar K p := .prime hp
    set φ := mulByIntIsogenyOfNeZero W.toAffine (n := p) (mod_cast hp.ne_zero)
    have hdeg : φ.separableDegree * φ.inseparableDegree = p ^ 2 := by
      rw [φ.separableDegree_mul_inseparableDegree, degree_mulByIntIsogenyOfNeZero,
        Int.natAbs_natCast]
    rw [W.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one p,
      ← Nat.cast_ofNat (R := ℕ∞), FormalGroup.height_eq_natCast_iff,
      W.order_nsmulSeries_formalGroup_of_ne_zero hp.ne_zero, Nat.cast_inj (R := ℕ∞)]
    have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
    constructor <;> intro h
    · rwa [h, one_mul] at hdeg
    · rw [h] at hdeg
      exact (Nat.mul_eq_right hp2.ne').mp hdeg
  · simp

section CharP

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- *An elliptic curve in prime characteristic {lean}`p` is ordinary if and only if its formal group
has height $`1`* (Silverman V.3.1). -/
theorem isOrdinary_iff_height_formalGroup_eq_one :
    W.IsOrdinary p ↔ (formalGroup W).height p = 1 := by
  have : ExpChar K p := .prime hp.out
  set φ := mulByIntIsogenyOfNeZero W.toAffine (n := p) (mod_cast hp.out.ne_zero)
  have hdeg : φ.separableDegree * φ.inseparableDegree = p ^ 2 := by
    rw [φ.separableDegree_mul_inseparableDegree, degree_mulByIntIsogenyOfNeZero,
      Int.natAbs_natCast]
  rw [W.isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_eq p hp.out,
    ← Nat.cast_one, FormalGroup.height_eq_natCast_iff, pow_one,
    W.order_nsmulSeries_formalGroup_of_ne_zero hp.out.ne_zero, Nat.cast_inj (R := ℕ∞)]
  have hp0 : p ≠ 0 := hp.out.ne_zero
  constructor <;> intro h
  · rw [h, sq] at hdeg
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) hdeg
  · rw [h, sq] at hdeg
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp0) hdeg

/-- *The formal group of an elliptic curve in prime characteristic {lean}`p` has height $`1` or
$`2`.* -/
theorem height_formalGroup_eq_one_or_eq_two :
    (formalGroup W).height p = 1 ∨ (formalGroup W).height p = 2 := by
  by_cases h : W.IsSupersingular p
  · exact Or.inr (W.isSupersingular_iff_height_formalGroup_eq_two.mp h)
  · exact Or.inl (W.isOrdinary_iff_height_formalGroup_eq_one.mp (W.not_isSupersingular.mp h))

/-- *The formal group of an elliptic curve in prime characteristic {lean}`p` has height at most
$`2`.* -/
theorem height_formalGroup_le_two : (formalGroup W).height p ≤ 2 := by
  rcases W.height_formalGroup_eq_one_or_eq_two (p := p) with h | h
  · rw [h]
    exact one_le_two
  · rw [h]

/-- *An elliptic curve in prime characteristic {lean}`p` is supersingular if and only if its formal
group has height strictly greater than $`1`.* -/
theorem isSupersingular_iff_one_lt_height_formalGroup :
    W.IsSupersingular p ↔ 1 < (formalGroup W).height p := by
  rw [← not_isOrdinary, isOrdinary_iff_height_formalGroup_eq_one,
    (formalGroup W).one_le_height.lt_iff_ne', Ne]

end CharP

section AnyCharP

variable {p : ℕ} [CharP K p]

/-- *Coefficient criterion for ordinarity of an elliptic curve in characteristic {lean}`p` (prime or
zero).* In prime characteristic {lean}`p`, this is the classical Hasse-invariant criterion:
{lean}`W` is ordinary iff the coefficient of $`T^{p - 1}` in the invariant differential of its
formal group is nonzero (Katz–Mazur §12.4, Silverman IV.4, IV.7 and V.3.1). At $`p = 0`
(characteristic zero), $`p - 1` is $`0` in $`\mathbb{N}`, so the test evaluates the normalized
constant coefficient $`1 \ne 0` and agrees with the library's characteristic-zero ordinarity
convention ({name}`WeierstrassCurve.isOrdinary_zero`). -/
theorem isOrdinary_iff_coeff_invariantDifferential_formalGroup_ne_zero :
    W.IsOrdinary p ↔ PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential ≠ 0 := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    rw [isOrdinary_iff_height_formalGroup_eq_one, height_formalGroup_eq_one_iff]
  · simp

/-- *Coefficient criterion for supersingularity of an elliptic curve in characteristic {lean}`p`
(prime or zero).* In prime characteristic {lean}`p`, {lean}`W` is supersingular iff the Hasse
invariant $`\operatorname{coeff}(p - 1, \omega)` vanishes (Katz–Mazur §12.4, Silverman IV.4, IV.7
and V.3.1). At $`p = 0` (characteristic zero), $`p - 1` is $`0` in $`\mathbb{N}`, so the test
evaluates the normalized constant coefficient $`1 = 0` and agrees with
{name}`WeierstrassCurve.not_isSupersingular_zero`. -/
theorem isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero :
    W.IsSupersingular p ↔ PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential = 0 := by
  rw [← not_isOrdinary, isOrdinary_iff_coeff_invariantDifferential_formalGroup_ne_zero, not_not]

/-- *Height-two coefficient criterion for an elliptic curve in characteristic {lean}`p` (prime or
zero).* In prime characteristic {lean}`p`, an elliptic curve has formal group of height $`2` iff its
Hasse invariant $`\operatorname{coeff}(p - 1, \omega)` vanishes. At $`p = 0` (characteristic zero),
$`p - 1` is $`0` in $`\mathbb{N}`, so the coefficient is the normalized constant coefficient $`1`
while the library's $`0`-height is $`\top`, so both sides are false. -/
theorem height_formalGroup_eq_two_iff_coeff_invariantDifferential_formalGroup_eq_zero :
    (formalGroup W).height p = 2 ↔
      PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential = 0 := by
  rw [← W.isSupersingular_iff_height_formalGroup_eq_two,
    W.isSupersingular_iff_coeff_invariantDifferential_formalGroup_eq_zero]

end AnyCharP

end FieldHeight

end WeierstrassCurve

/-! ### Invariance under arbitrary isogenies -/

namespace TauCeti.Isogeny

open WeierstrassCurve

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₂.IsElliptic]

/-- *Isogenous elliptic curves have the same formal-group height.* -/
theorem height_formalGroup_eq (φ : Isogeny W₁.toAffine W₂.toAffine) (p : ℕ) :
    (formalGroup W₁).height p = (formalGroup W₂).height p := by
  have : W₁.IsElliptic := φ.isElliptic
  exact φ.formalGroupHom.height_eq (by simp [φ.formalSeries_ne_zero]) p

/-- *Supersingularity of elliptic curves is invariant under arbitrary isogenies* in exponential
characteristic {lean}`p`. -/
theorem isSupersingular_iff (φ : Isogeny W₁.toAffine W₂.toAffine) (p : ℕ) [ExpChar K p] :
    W₁.IsSupersingular p ↔ W₂.IsSupersingular p := by
  -- In characteristic zero (`p = 1`) both curves have trivial `1`-torsion; in prime characteristic
  -- `p` the criterion `isSupersingular_iff_height_formalGroup_eq_two` reduces to
  -- `height_formalGroup_eq`.
  have : W₁.IsElliptic := φ.isElliptic
  rcases ‹ExpChar K p› with _ | ⟨hp⟩
  · simp [WeierstrassCurve.isSupersingular_iff_forall, one_nsmul]
  · have : Fact p.Prime := ⟨hp⟩
    rw [W₁.isSupersingular_iff_height_formalGroup_eq_two,
      W₂.isSupersingular_iff_height_formalGroup_eq_two, φ.height_formalGroup_eq p]

/-- *Ordinarity of elliptic curves is invariant under arbitrary isogenies* in exponential
characteristic {lean}`p`. -/
theorem isOrdinary_iff (φ : Isogeny W₁.toAffine W₂.toAffine) (p : ℕ) [ExpChar K p] :
    W₁.IsOrdinary p ↔ W₂.IsOrdinary p := by
  rw [← W₁.not_isSupersingular, ← W₂.not_isSupersingular, φ.isSupersingular_iff p]

end TauCeti.Isogeny

end
