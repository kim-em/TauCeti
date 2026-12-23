/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The statement of the Birch–Swinnerton-Dyer conjecture over $`\mathbb{Q}`

For an elliptic curve $`E` over $`\mathbb{Q}` with $`L`-series $`L(E, s) = \sum a_n n^{-s}`
(Mathlib's {name}`WeierstrassCurve.LSeries`, the Dirichlet series of the Euler product
{name}`WeierstrassCurve.LFunction` of the local factors at all primes), the Birch–Swinnerton-Dyer
conjecture comes in two strengths.

* The _weak_ conjecture: $`L(E, s)` has an analytic continuation to a neighbourhood of $`s = 1`, and
  its order of vanishing there is the rank of the Mordell–Weil group $`E(\mathbb{Q})`.
* The _strong_ conjecture: the weak conjecture holds, $`\operatorname{Sha}(E/\mathbb{Q})` is finite,
  and the leading Taylor coefficient $`L^{(r)}(E, 1) / r!` is the Birch–Swinnerton-Dyer quotient
  $`\Omega(E) \cdot \operatorname{Reg}(E/\mathbb{Q}) \cdot \#\operatorname{Sha}(E/\mathbb{Q}) \cdot \prod_p c_p / \#E(\mathbb{Q})_{\mathrm{tors}}^2`
  ({name}`WeierstrassCurve.bsdQuotient`).

The series converges absolutely only on a right half-plane not containing $`s = 1`, so the values at
$`s = 1` are those of an analytic continuation. Both the existence of a continuation and the
finiteness of $`\operatorname{Sha}(E/\mathbb{Q})` are part of what is conjectured: they are
asserted, not assumed, so neither statement can hold vacuously. A continuation is a function
analytic on a connected open set containing $`s = 1` which agrees with the actual Dirichlet series
on the part of the half-plane of absolute convergence that the set meets
({name}`LSeries.IsContinuationOn`). The order of vanishing and the leading coefficient are then
required of every such continuation, so the statements do not depend on a choice of one; each has
finite order of vanishing at $`s = 1`
({name}`WeierstrassCurve.analyticOrderAt_ne_top_of_isContinuationOn`). By the modularity theorem
$`L(E, s)` extends to an entire function, with which every continuation agrees on its domain
({name}`LSeries.IsContinuationOn.eqOn_of_subset`), so over $`\mathbb{Q}` the existence clause is a
theorem and the statements are the classical conjectures. Neither modularity nor the conjectures are
proved here.

The weak and strong formulation, with the continuation and the finiteness of
$`\operatorname{Sha}(E/\mathbb{Q})` asserted, follows D. Loeffler (Lean Zulip, 30 November 2026).

## Main definitions

* {forward}`WeierstrassCurve.WeakBirchSwinnertonDyer` of $`E`: the weak Birch–Swinnerton-Dyer
  conjecture for $`E`.
* {forward}`WeierstrassCurve.BirchSwinnertonDyer` of $`E`: the strong Birch–Swinnerton-Dyer
  conjecture for $`E`.
* {forward}`TauCeti.BirchSwinnertonDyerConjecture`: the strong conjecture for every elliptic curve
  over $`\mathbb{Q}`.

## Main results

* {forward}`WeierstrassCurve.WeakBirchSwinnertonDyer.apply_one_ne_zero_iff`: the $`L`-function does
  not vanish at $`s = 1` exactly when $`E(\mathbb{Q})` has rank zero.
* {forward}`WeierstrassCurve.BirchSwinnertonDyer.iteratedDeriv_finrank_div_factorial`: the leading
  coefficient identity, with the order of vanishing replaced by the rank.
* {forward}`WeierstrassCurve.BirchSwinnertonDyer.apply_one_eq_bsdQuotient`: in rank zero, $`L(E, 1)`
  is the Birch–Swinnerton-Dyer quotient.

## References

* B. J. Birch and H. P. F. Swinnerton-Dyer, _Notes on elliptic curves. II_, J. Reine Angew. Math.
  218 (1965), 79–108.
* J. Tate, _On the conjectures of Birch and Swinnerton-Dyer and a geometric analog_, Séminaire
  Bourbaki 306 (1966).
* A. Wiles, _The Birch and Swinnerton-Dyer conjecture_, in _The Millennium Prize Problems_, Clay
  Mathematics Institute, 2006.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], Appendix C, §16.
* D. Loeffler, discussion on the Lean Zulip (Tau Ceti channel), 30 November 2026: the weak and
  strong formulations used here.
-/

public section

namespace WeierstrassCurve

/-- *The weak Birch–Swinnerton-Dyer conjecture* for an elliptic curve {lean}`E` over $`\mathbb{Q}`:
the $`L`-series $`\sum a_n n^{-s}` of {lean}`E` has an analytic continuation to a connected open set
containing $`s = 1` ({name}`LSeries.IsContinuationOn`), and the order of vanishing at $`s = 1` of
every such continuation is the rank of $`E(\mathbb{Q})`. The curve is required to be elliptic
although the two fields elaborate without it: for a singular equation the Euler factors of
{name}`WeierstrassCurve.LFunction` depend on a choice of minimal model, so the statement would not
be about {lean}`E` alone. -/
structure WeakBirchSwinnertonDyer (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop where
  /-- The $`L`-series has an analytic continuation to a connected open set containing $`s = 1`. -/
  exists_isContinuationOn : ∃ (F : ℂ → ℂ) (U : Set ℂ),
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U ∧ 1 ∈ U
  /-- The order of vanishing of the $`L`-function at $`s = 1` is the rank of $`E(\mathbb{Q})`. -/
  analyticOrderAt_eq_finrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → 1 ∈ U →
      analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

namespace WeakBirchSwinnertonDyer

variable {E} {F : ℂ → ℂ} {U : Set ℂ}

/-- Under the weak Birch–Swinnerton-Dyer conjecture, the order of vanishing at $`s = 1`, as a
natural number, is the rank of $`E(\mathbb{Q})`. -/
theorem analyticOrderNatAt_eq_finrank (h : E.WeakBirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderNatAt F 1 = Module.finrank ℤ E.toAffine.Point := by
  rw [analyticOrderNatAt, h.analyticOrderAt_eq_finrank hF h₁, ENat.toNat_natCast]

/-- Under the weak Birch–Swinnerton-Dyer conjecture, the $`L`-function does not vanish at $`s = 1`
exactly when $`E(\mathbb{Q})` has rank zero. -/
theorem apply_one_ne_zero_iff (h : E.WeakBirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    F 1 ≠ 0 ↔ Module.finrank ℤ E.toAffine.Point = 0 := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), ← h.analyticOrderAt_eq_finrank hF h₁,
    (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero]

end WeakBirchSwinnertonDyer

/-- *The Birch–Swinnerton-Dyer conjecture* for an elliptic curve {lean}`E` over $`\mathbb{Q}`, in
its strong form: the weak conjecture {lean}`WeierstrassCurve.WeakBirchSwinnertonDyer E` holds,
$`\operatorname{Sha}(E/\mathbb{Q})` is finite, and for every analytic continuation $`F` of the
$`L`-series of {lean}`E` to a connected open set containing $`s = 1` the leading Taylor coefficient
$`F^{(r)}(1) / r!` at $`s = 1`, $`r` being the order of vanishing there, is the
Birch–Swinnerton-Dyer quotient {name}`WeierstrassCurve.bsdQuotient` of {lean}`E`. -/
structure BirchSwinnertonDyer : Prop extends E.WeakBirchSwinnertonDyer where
  /-- The Shafarevich–Tate group $`\operatorname{Sha}(E/\mathbb{Q})` is finite. -/
  [finite_sha : Finite E.sha]
  /-- The leading Taylor coefficient of the $`L`-function at $`s = 1` is the
  Birch–Swinnerton-Dyer quotient. -/
  leadingCoeff_eq_bsdQuotient : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → 1 ∈ U →
      iteratedDeriv (analyticOrderNatAt F 1) F 1 / (analyticOrderNatAt F 1).factorial =
        E.bsdQuotient

namespace BirchSwinnertonDyer

variable {E} {F : ℂ → ℂ} {U : Set ℂ}

/-- *The leading coefficient identity at the rank*: under the Birch–Swinnerton-Dyer conjecture,
$`F^{(r)}(1) / r! = \Omega(E) \cdot \operatorname{Reg}(E/\mathbb{Q}) \cdot \#\operatorname{Sha}(E/\mathbb{Q}) \cdot \prod_p c_p / \#E(\mathbb{Q})_{\mathrm{tors}}^2`
with $`r` the rank of $`E(\mathbb{Q})`. The instance argument only names the finiteness of
$`\operatorname{Sha}(E/\mathbb{Q})` that the right-hand side needs; it is supplied by
{name}`WeierstrassCurve.BirchSwinnertonDyer.finite_sha`. -/
theorem iteratedDeriv_finrank_div_factorial (h : E.BirchSwinnertonDyer) [Finite E.sha]
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) F 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial = E.bsdQuotient := by
  rw [← h.toWeakBirchSwinnertonDyer.analyticOrderNatAt_eq_finrank hF h₁]
  exact h.leadingCoeff_eq_bsdQuotient hF h₁

/-- *The rank-zero case*: under the Birch–Swinnerton-Dyer conjecture, if $`E(\mathbb{Q})` has rank
zero then $`L(E, 1)` is the Birch–Swinnerton-Dyer quotient. The instance argument only names the
finiteness of $`\operatorname{Sha}(E/\mathbb{Q})` that the right-hand side needs. -/
theorem apply_one_eq_bsdQuotient (h : E.BirchSwinnertonDyer) [Finite E.sha]
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)
    (h₀ : Module.finrank ℤ E.toAffine.Point = 0) : F 1 = E.bsdQuotient := by
  simpa [h₀] using h.iteratedDeriv_finrank_div_factorial hF h₁

end BirchSwinnertonDyer

end WeierstrassCurve

namespace TauCeti

/-- *The Birch–Swinnerton-Dyer conjecture over $`\mathbb{Q}`*, in its strong form: every elliptic
curve over $`\mathbb{Q}` satisfies {name}`WeierstrassCurve.BirchSwinnertonDyer`. -/
def BirchSwinnertonDyerConjecture : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.BirchSwinnertonDyer

/-- The defining characterization of {name}`TauCeti.BirchSwinnertonDyerConjecture`. This is the
interface to it outside its defining module. -/
theorem birchSwinnertonDyerConjecture_iff :
    BirchSwinnertonDyerConjecture ↔ ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      E.BirchSwinnertonDyer :=
  Iff.rfl

end TauCeti
