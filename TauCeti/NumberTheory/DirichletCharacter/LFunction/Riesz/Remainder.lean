/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.Chebyshev.RieszRemainder
import TauCeti.NumberTheory.DirichletCharacter.LFunction.VonMangoldt
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz and size bounds for the Riesz remainder of a Dirichlet character

For a Dirichlet character $`\chi` the _Riesz remainder_ is
$`G_{\chi}(y) = \sum_{1 \le n \le y} \chi(n) \Lambda(n) (y / n - 1) + y (L'/L)(1, \chi)`, with the
sum written as $`\operatorname{rieszSum}(n \mapsto \chi(n) \Lambda(n), y)` and $`(L'/L)(1, \chi)` as
$`\operatorname{logDeriv}(\operatorname{LFunction}(\chi))(1)`. Since
$`\|\chi(n) \Lambda(n)\| \le \Lambda(n)` ({name}`DirichletCharacter.norm_mul_vonMangoldt_le`, in
{module}`TauCeti.NumberTheory.DirichletCharacter.LFunction.VonMangoldt`), the bounds of
{module}`TauCeti.NumberTheory.Chebyshev.RieszRemainder` for coefficients dominated by $`\Lambda`
give, for $`a \ge 0`, $`w, w' > 0` and $`y, z` with $`\max y z \ge 1`, resp. $`y \ge 1`,
* $`\|w G_{\chi}(a / w) - w' G_{\chi}(a / w')\| \le 3 (a / \min w w') |w - w'|`;
* $`\|G_{\chi}(y) - G_{\chi}(z)\| \le |y - z| (\log (\max y z) + \log 4 + \|(L'/L)(1, \chi)\|)`;
* $`\|G_{\chi}(y)\| \le y (\log y + \log 4 + \|(L'/L)(1, \chi)\|)`.

The statements carry no hypothesis on $`\chi`: for a nonprincipal $`\chi` they bound the Riesz
remainder, while for a principal $`\chi` the function $`L(\cdot, \chi)` has a pole at $`1` and the
constant is Mathlib's junk value of $`\operatorname{logDeriv}(\operatorname{LFunction}(\chi))(1)`.
The Mellin side of the Riesz remainder is treated in
{module -checked}`TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Mellin`.

## Main results

* {forward}`DirichletCharacter.norm_mul_rieszSum_div_add_mul_logDeriv_sub_le`,
  {forward}`DirichletCharacter.norm_rieszSum_add_mul_logDeriv_sub_le`,
  {forward}`DirichletCharacter.norm_rieszSum_add_mul_logDeriv_le`: the three bounds for $`G_{\chi}`.

## References

* The Riesz remainder $`G_{\chi}` and these bounds, in the form with an absolute constant, are those
  of the formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  https://github.com/leanprover-community/riemann-hypothesis.
-/

public section

open ArithmeticFunction TauCeti

namespace DirichletCharacter

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

variable [NeZero q]

/-- *Lipschitz bound in the weight for the Riesz remainder of a Dirichlet character.* Let
$`G_{\chi}(y) = \sum_{1 \le n \le y} \chi(n) \Lambda(n) (y / n - 1) + y (L'/L)(1, \chi)`. For
$`a \ge 0` and $`w, w' > 0`,
$`\|w G_{\chi}(a / w) - w' G_{\chi}(a / w')\| \le 3 (a / \min w w') |w - w'|`. For a nonprincipal
{lean}`χ`, $`G_{\chi}` is the Riesz remainder; for a principal {lean}`χ` the constant is Mathlib's
junk value of {lean}`logDeriv (LFunction χ) 1` at the pole
({name}`Chebyshev.norm_mul_rieszSum_div_add_mul_sub_le` holds for every constant). -/
theorem norm_mul_rieszSum_div_add_mul_logDeriv_sub_le {a w w' : ℝ} (ha : 0 ≤ a) (hw : 0 < w)
    (hw' : 0 < w') :
    ‖(w : ℂ) * (rieszSum (fun n ↦ χ n * Λ n) (a / w) +
          ((a / w : ℝ) : ℂ) * logDeriv (LFunction χ) 1) -
        (w' : ℂ) * (rieszSum (fun n ↦ χ n * Λ n) (a / w') +
          ((a / w' : ℝ) : ℂ) * logDeriv (LFunction χ) 1)‖ ≤
      3 * (a / min w w') * |w - w'| :=
  Chebyshev.norm_mul_rieszSum_div_add_mul_sub_le χ.norm_mul_vonMangoldt_le _ ha hw hw'

/-- *Lipschitz bound for the Riesz remainder of a Dirichlet character.* Let
$`G_{\chi}(y) = \sum_{1 \le n \le y} \chi(n) \Lambda(n) (y / n - 1) + y (L'/L)(1, \chi)`. If
{lean}`max y z ≥ 1`, then
$`\|G_{\chi}(y) - G_{\chi}(z)\| \le |y - z| (\log (\max y z) + \log 4 + \|(L'/L)(1, \chi)\|)`. For a
principal {lean}`χ` the constant $`(L'/L)(1, \chi)` is Mathlib's junk value at the pole. -/
theorem norm_rieszSum_add_mul_logDeriv_sub_le {y z : ℝ} (h : 1 ≤ max y z) :
    ‖(rieszSum (fun n ↦ χ n * Λ n) y + y * logDeriv (LFunction χ) 1) -
        (rieszSum (fun n ↦ χ n * Λ n) z + z * logDeriv (LFunction χ) 1)‖ ≤
      |y - z| * (Real.log (max y z) + Real.log 4 + ‖logDeriv (LFunction χ) 1‖) :=
  Chebyshev.norm_rieszSum_add_mul_sub_le χ.norm_mul_vonMangoldt_le _ h

/-- *Size bound for the Riesz remainder of a Dirichlet character.* For $`y \ge 1`,
$`\|\sum_{1 \le n \le y} \chi(n) \Lambda(n) (y / n - 1) + y (L'/L)(1, \chi)\| \le y (\log y + \log 4 + \|(L'/L)(1, \chi)\|)`.
For a principal {lean}`χ` the constant $`(L'/L)(1, \chi)` is Mathlib's junk value at the pole. -/
theorem norm_rieszSum_add_mul_logDeriv_le {y : ℝ} (hy : 1 ≤ y) :
    ‖rieszSum (fun n ↦ χ n * Λ n) y + y * logDeriv (LFunction χ) 1‖ ≤
      y * (Real.log y + Real.log 4 + ‖logDeriv (LFunction χ) 1‖) :=
  Chebyshev.norm_rieszSum_add_mul_le χ.norm_mul_vonMangoldt_le _ hy

end DirichletCharacter
