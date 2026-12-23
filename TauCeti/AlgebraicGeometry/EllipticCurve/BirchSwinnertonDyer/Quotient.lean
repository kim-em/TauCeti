/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The Birch–Swinnerton-Dyer quotient of an elliptic curve over $`\mathbb{Q}`

For an elliptic curve $`E` over $`\mathbb{Q}` whose Shafarevich–Tate group
$`\operatorname{Sha}(E/\mathbb{Q})` is finite, the _arithmetic side_ of the Birch–Swinnerton-Dyer
conjecture is the real number

  $`\Omega(E) \cdot \operatorname{Reg}(E/\mathbb{Q}) \cdot \#\operatorname{Sha}(E/\mathbb{Q}) \cdot \prod_p c_p / \#E(\mathbb{Q})_{\mathrm{tors}}^2`.

Its factors are, in order:

* {name}`WeierstrassCurve.minimalRealPeriod` of $`E`, the real period
  $`2 \int_{D(x) > 0} dx / \sqrt{D}(x)` of a global minimal equation of $`E`; every global minimal
  equation gives the same value;
* {name}`WeierstrassCurve.Affine.regulator`, the absolute determinant of the Néron–Tate pairing on a
  basis of $`E(\mathbb{Q})` modulo torsion, which is $`1` in rank zero; it is defined since
  $`E(\mathbb{Q})` is finitely generated
  ({name}`WeierstrassCurve.Affine.moduleFinite_point_of_numberField`);
* the order of $`\operatorname{sha}(E)`, the classes in $`H^1(G_{\mathbb{Q}}, E(\mathbb{Q}^s))` that
  vanish over $`\mathbb{R}` and over every $`\mathbb{Q}_p`; its finiteness is conjectural and is
  taken as a hypothesis;
* {name}`WeierstrassCurve.tamagawaProduct` of $`E`, the product of the local Tamagawa numbers $`c_p`
  over the primes of $`\mathbb{Z}`, all but finitely many of which are $`1`;
* the order of the torsion subgroup of $`E(\mathbb{Q})`, finite by
  {name}`WeierstrassCurve.Affine.finite_torsion`.

The real period is the only factor that depends on the Weierstrass equation rather than on the
curve; it is normalised by global minimality, which is why the quotient is pinned to $`\mathbb{Q}`,
where global minimal models exist and the units of $`\mathbb{Z}` are $`\pm1`. The
Birch–Swinnerton-Dyer conjecture predicts that this quotient is the leading coefficient
$`L^{(r)}(E, 1) / r!` of the $`L`-function of $`E` at $`s = 1`, $`r` being the rank of
$`E(\mathbb{Q})`.

## Main definitions

* {forward}`WeierstrassCurve.bsdQuotient` of $`E`: the Birch–Swinnerton-Dyer quotient of $`E`, for
  $`\operatorname{Sha}(E/\mathbb{Q})` finite.

## Main results

* {forward}`WeierstrassCurve.bsdQuotient_def`: the quotient in terms of its five factors.
* {forward}`WeierstrassCurve.bsdQuotient_pos`: the quotient is positive.
* {forward}`WeierstrassCurve.IsGlobalMinimal.bsdQuotient_eq`: on a global minimal equation the
  period factor is the real period of the equation itself.

## References

* B. J. Birch and H. P. F. Swinnerton-Dyer, _Notes on elliptic curves. II_, J. Reine Angew. Math.
  218 (1965), 79–108.
* J. Tate, _On the conjectures of Birch and Swinnerton-Dyer and a geometric analog_, Séminaire
  Bourbaki 306 (1966).
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], Appendix C, §16.
* J. E. Cremona, _Algorithms for Modular Elliptic Curves_, 2nd ed., Cambridge University Press,
  1997.
-/

public section

open WeierstrassCurve.Affine

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- *The Birch–Swinnerton-Dyer quotient* of an elliptic curve {lean}`E` over $`\mathbb{Q}` whose
Shafarevich–Tate group is finite:

  $`\Omega(E) \cdot \operatorname{Reg}(E/\mathbb{Q}) \cdot \#\operatorname{Sha}(E/\mathbb{Q}) \cdot \prod_p c_p / \#E(\mathbb{Q})_{\mathrm{tors}}^2`,

with $`\Omega(E)` the real period of a global minimal equation, $`\operatorname{Reg}(E/\mathbb{Q})`
the regulator of the Néron–Tate pairing, $`c_p` the local Tamagawa number at the prime $`p` and
$`E(\mathbb{Q})_{\mathrm{tors}}` the torsion subgroup of the Mordell–Weil group. The order of
$`\operatorname{Sha}(E/\mathbb{Q})` is counted with the finiteness hypothesis, so the quotient has
no value on a curve with infinite $`\operatorname{Sha}(E/\mathbb{Q})`
({forward}`WeierstrassCurve.bsdQuotient_def` restates it with {name}`Nat.card`). -/
noncomputable def bsdQuotient [Finite E.sha] : ℝ :=
  letI := Fintype.ofFinite E.sha
  E.minimalRealPeriod * E.toAffine.regulator * Fintype.card E.sha * E.tamagawaProduct (R := ℤ) /
    Nat.card (AddCommGroup.torsion E.toAffine.Point) ^ 2

/-- *The Birch–Swinnerton-Dyer quotient in terms of its factors*:
$`\Omega(E) \cdot \operatorname{Reg}(E/\mathbb{Q}) \cdot \#\operatorname{Sha}(E/\mathbb{Q}) \cdot \prod_p c_p / \#E(\mathbb{Q})_{\mathrm{tors}}^2`.
-/
theorem bsdQuotient_def [Finite E.sha] :
    E.bsdQuotient = E.minimalRealPeriod * E.toAffine.regulator * Nat.card E.sha *
      E.tamagawaProduct (R := ℤ) / Nat.card (AddCommGroup.torsion E.toAffine.Point) ^ 2 := by
  let := Fintype.ofFinite E.sha
  rw [bsdQuotient, Nat.card_eq_fintype_card (α := E.sha)]

/-- *The Birch–Swinnerton-Dyer quotient is positive*: each of its five factors is. -/
theorem bsdQuotient_pos [Finite E.sha] : 0 < E.bsdQuotient := by
  have := finite_torsion (W := E.toAffine)
  have := E.minimalRealPeriod_pos
  have := E.toAffine.regulator_pos
  have := E.tamagawaProduct_pos (R := ℤ)
  have : 0 < Nat.card E.sha := Nat.card_pos
  have : 0 < Nat.card (AddCommGroup.torsion E.toAffine.Point) := Nat.card_pos
  rw [bsdQuotient_def]
  positivity

/-- *The Birch–Swinnerton-Dyer quotient of a global minimal equation*: if {lean}`E` is itself
globally minimal over $`\mathbb{Z}`, the period factor is the real period of the equation {lean}`E`
over $`\mathbb{R}`. -/
theorem IsGlobalMinimal.bsdQuotient_eq {E : WeierstrassCurve ℚ} [E.IsElliptic] [Finite E.sha]
    (h : IsGlobalMinimal ℤ E) :
    E.bsdQuotient = (E.baseChange ℝ).realPeriod * E.toAffine.regulator * Nat.card E.sha *
      E.tamagawaProduct (R := ℤ) / Nat.card (AddCommGroup.torsion E.toAffine.Point) ^ 2 := by
  rw [bsdQuotient_def, h.minimalRealPeriod_eq]

end WeierstrassCurve
