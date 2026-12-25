/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Padic.Basic
public import TauCeti.RingTheory.PowerSeries.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series over the $`p`-adic integers: evaluation and division by $`X - c`

An arbitrary power series $`\psi \in \mathbb{Z}_p[[X]]` can be evaluated at a $`p`-adic integer $`c`
exactly when $`p \mid c`: this is the condition {name}`PowerSeries.HasEval` of $`c`, which for
$`\mathbb{Z}_p` is topological nilpotence
({name}`TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd`), and $`\psi \mapsto \psi(c)` is
then Mathlib's continuous $`\mathbb{Z}_p`-algebra homomorphism
{name}`PowerSeries.aeval` : $`\mathbb{Z}_p[[X]] \to_{\mathbb{Z}_p\text{-alg}} \mathbb{Z}_p`,
given by the convergent sum of the monomials
({name}`PowerSeries.hasSum_aeval`). The linear topology on $`\mathbb{Z}_p` that this evaluation
needs is {name}`TauCeti.Huber.PadicInt.instIsLinearTopology`. For such $`c`, division by $`X - c` is
$`\psi = (X - c) \cdot q + \psi(c)` with the explicit quotient {name}`PowerSeries.divXSubC`, whose
$`n`-th coefficient is the convergent series $`\sum_k \psi_{n+1+k} c^k`, so a power series is
divisible by $`X - c` exactly when it vanishes at $`c`: this is the special case of Weierstrass
division that produces the basis corrections in Labute's classification of Demushkin groups, and the
specialisation to $`\mathbb{Z}_p` and its maximal ideal $`(p)` of the results of
{module}`TauCeti.RingTheory.PowerSeries.Evaluation`.

## Main results

* {forward}`PadicInt.X_sub_C_mul_divXSubC_add_C_aeval`: for $`p \mid c`,
  $`\psi = (X - C(c)) \cdot q + C(\psi(c))` with the explicit quotient
  $`q = ` {name}`PowerSeries.divXSubC` applied to $`\psi`.
* {forward}`PadicInt.X_sub_C_dvd_iff_aeval_eq_zero`: for $`p \mid c`,
  $`(X - C c) \mid \psi \leftrightarrow \psi(c) = 0`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), §4, p. 122.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- *Division by $`X - c` over $`\mathbb{Z}_p`.* For a {lean}`p`-adic integer {lean}`c` divisible by
{lean}`p`, a power series {lean}`f` over $`\mathbb{Z}_p` is $`(X - C(c)) \cdot q + C(f(c))`, with
the explicit quotient $`q = ` {name}`PowerSeries.divXSubC` applied to {lean}`f`. -/
theorem X_sub_C_mul_divXSubC_add_C_aeval {c : ℤ_[p]} (hc : (p : ℤ_[p]) ∣ c)
    (f : PowerSeries ℤ_[p]) :
    (PowerSeries.X - PowerSeries.C c) *
        PowerSeries.divXSubC (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc) f +
      PowerSeries.C
        (PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc) f) =
      f :=
  PowerSeries.X_sub_C_mul_divXSubC_add_C_aeval _ f

/-- *Divisibility by $`X - c` over $`\mathbb{Z}_p`.* For a {lean}`p`-adic integer {lean}`c`
divisible by {lean}`p`, a power series over $`\mathbb{Z}_p` is divisible by
{lean}`PowerSeries.X - PowerSeries.C c` exactly when its value at {lean}`c` is zero. -/
theorem X_sub_C_dvd_iff_aeval_eq_zero {c : ℤ_[p]} (hc : (p : ℤ_[p]) ∣ c) (f : PowerSeries ℤ_[p]) :
    (PowerSeries.X - PowerSeries.C c) ∣ f ↔
      PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc) f = 0 :=
  PowerSeries.X_sub_C_dvd_iff_aeval_eq_zero _ f

end PadicInt
