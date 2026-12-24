/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Artin–Mazur zeta function of a self-map

For a self-map $`f` of a type, write $`N_n = \#\operatorname{Fix}(f^n)` for the number of fixed
points of its $`n`-th iterate, as a {name}`Nat.card`, so $`N_n = 0` when there are infinitely many.
The Artin–Mazur (dynamical) zeta function of $`f` is the formal power series

$`\zeta_f(t) = \exp\left(\sum_{n \ge 1} N_n t^n / n\right)`

over $`\mathbb{Q}` ({forward}`Function.artinMazurZeta`). The coefficient at $`n = 0` of the series
in the exponential is $`N_0 / 0 = 0` in $`\mathbb{Q}`, so the exponential is the substitution of a
series without constant term into {lean}`PowerSeries.exp ℚ`. Thus $`\zeta_f` has constant
coefficient one ({forward}`Function.constantCoeff_artinMazurZeta`), and it is characterized by its
formal logarithm $`\sum_n N_n t^n / n` ({forward}`Function.logOf_artinMazurZeta`, together with
{name}`PowerSeries.logOf_inj`): the numbers $`N_n` are recovered from $`\zeta_f`, and identities of
zeta functions are proved by comparing logarithms. Over $`\mathbb{C}`, when the $`N_n` grow at most
exponentially, this series is the Taylor expansion of the analytic zeta function of Artin and Mazur.

## Main definitions

* {forward}`Function.artinMazurZeta`: the Artin–Mazur zeta function
  $`\exp\left(\sum \#\operatorname{Fix}(f^n) t^n / n\right)` of a self-map $`f`.

## Main results

* {forward}`Function.constantCoeff_artinMazurZeta`: $`\zeta_f` has constant coefficient one.
* {forward}`Function.logOf_artinMazurZeta`: the formal logarithm of $`\zeta_f` is
  $`\sum_n \#\operatorname{Fix}(f^n) t^n / n`.

## References

* M. Artin and B. Mazur, _On periodic points_, Ann. of Math. (2) 81 (1965), 82–99.
* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446, arXiv:0808.3489, equation (9).
-/

public section

open PowerSeries

namespace Function

variable {α : Type*}

/-- The *Artin–Mazur zeta function* $`\exp\left(\sum_n \#\operatorname{Fix}(f^n) t^n / n\right)` of
a self-map {lean}`f`, a formal power series over $`\mathbb{Q}`. Here $`\#\operatorname{Fix}(f^n)` is
the {name}`Nat.card` of the set of fixed points of the $`n`-th iterate, which is $`0` when this set
is infinite, and the term at $`n = 0` is $`\#\operatorname{Fix}(f^0) / 0 = 0`. -/
noncomputable def artinMazurZeta (f : α → α) : ℚ⟦X⟧ :=
  (exp ℚ).subst (mk fun n ↦ (n : ℚ)⁻¹ • (Nat.card (fixedPoints f^[n]) : ℚ))

theorem artinMazurZeta_def (f : α → α) :
    artinMazurZeta f = (exp ℚ).subst (mk fun n ↦ (n : ℚ)⁻¹ • (Nat.card (fixedPoints f^[n]) : ℚ)) :=
  (rfl)

/-- The series $`\sum_n \#\operatorname{Fix}(f^n) t^n / n` in the exponential has no constant term.
-/
private theorem constantCoeff_mk_inv_smul_natCard (f : α → α) :
    constantCoeff (mk fun n ↦ (n : ℚ)⁻¹ • (Nat.card (fixedPoints f^[n]) : ℚ)) = 0 := by
  simp

/-- The Artin–Mazur zeta function has constant coefficient one. -/
@[simp]
theorem constantCoeff_artinMazurZeta (f : α → α) : constantCoeff (artinMazurZeta f) = 1 :=
  constantCoeff_subst_exp (constantCoeff_mk_inv_smul_natCard f)

/-- The formal logarithm of the Artin–Mazur zeta function of {lean}`f` is
$`\sum_n \#\operatorname{Fix}(f^n) t^n / n`. Since {name}`PowerSeries.logOf` is injective on series
with constant coefficient one ({name}`PowerSeries.logOf_inj`), this characterizes
{lean}`artinMazurZeta f`. -/
@[simp]
theorem logOf_artinMazurZeta (f : α → α) :
    logOf (artinMazurZeta f) = mk fun n ↦ (n : ℚ)⁻¹ • (Nat.card (fixedPoints f^[n]) : ℚ) :=
  logOf_subst_exp (constantCoeff_mk_inv_smul_natCard f)

end Function
