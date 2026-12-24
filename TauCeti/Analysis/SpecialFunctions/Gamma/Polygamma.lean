/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# The polygamma functions

The polygamma function $`\psi^{(n)}(z)` ({forward_lean}`Complex.polygamma n z`) is the $`n`-th
derivative of the digamma function $`\psi = \Gamma'/\Gamma`, so $`\psi^{(0)} = \psi` and
$`\psi^{(1)} = \psi'` is the trigamma function. Like $`\psi`, it is holomorphic off the poles
$`0, -1, -2, \ldots`, and for $`n \ge 1` and $`z` off the poles it is the series

  $`\psi^{(n)}(z) = (-1)^{n+1} n! \sum_{k \ge 0} (k + z)^{-n-1}`.

The case $`n = 1` is DLMF 5.15.1, Gauss' series $`\psi'(z) = \sum_k (z + k)^{-2}` off the poles
({name}`Complex.hasSum_deriv_digamma`); the series of higher order follow from it by termwise
differentiation ({name}`HasSumLocallyUniformlyOn.deriv`), since the series converge uniformly on
bounded sets ({name}`TauCeti.hasSumUniformlyOn_div_natCast_add_pow`). With Lean's summands, whose
term $`k = m` is $`0` at the pole $`z = -m` by the convention $`x / 0 = 0`, the series converges
absolutely at every point, the poles included, where it does not represent $`\psi^{(n)}`.

## Main definitions

* {forward_lean}`Complex.polygamma n z`: the polygamma function
  $`\psi^{(n)}(z) =` {forward_lean (ns := Complex)}`iteratedDeriv n digamma z`.

## Main results

* {forward}`Complex.polygamma_zero`, {forward}`Complex.polygamma_one`: $`\psi^{(0)} = \psi` and
  $`\psi^{(1)} = \psi'`.
* {forward}`Complex.deriv_polygamma`: $`(\psi^{(n)})' = \psi^{(n+1)}`.
* {forward}`Complex.analyticAt_polygamma`, {forward}`Complex.differentiableAt_polygamma`,
  {forward}`Complex.hasDerivAt_polygamma`: $`\psi^{(n)}` is holomorphic off the poles.
* {forward}`Complex.polygamma_ofReal`: at real points off the poles, in particular for $`x > 0`,
  $`\psi^{(n)}(x)` is real, the $`n`-th derivative of the real digamma function.
* {forward}`Complex.hasSum_polygamma`: the series of $`\psi^{(n)}` for $`n \ge 1`, off the poles.
* {forward}`Complex.summable_norm_polygamma_series`: with Lean's summands, the series converges
  absolutely at every point.

## References

* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Ch. 2, §2.1, p. 39.
* R. Remmert, _Classical Topics in Complex Function Theory_, Springer, 1998, Ch. 2, §2.3, Cor. 2,
  p. 42.
* _NIST Digital Library of Mathematical Functions_, §5.15, equation 5.15.1 (the case $`n = 1`).

The statements follow lean-DLMF (https://github.com/bjbraams/lean-DLMF), its polygamma file in
the Gamma chapter (its definition of the polygamma function and its series formula for it); the
proof of the series is adapted to Tau Ceti's Gauss series for $`\psi'`.
-/

public section

open Filter Topology
open scoped Nat

namespace Complex

/-- The polygamma function $`\psi^{(n)}(z)`, the {lean}`n`-th derivative of the digamma function
(DLMF 5.15). At the poles $`z = 0, -1, -2, \ldots` it takes the junk value of {name}`iteratedDeriv`.
-/
noncomputable def polygamma (n : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv n digamma z

/-- {lean}`Complex.polygamma n` is the {lean}`n`-th iterated derivative of {name}`digamma`. -/
theorem polygamma_def (n : ℕ) : polygamma n = iteratedDeriv n digamma := (rfl)

/-- The zeroth polygamma function is the digamma function. -/
@[simp]
theorem polygamma_zero : polygamma 0 = digamma := by
  rw [polygamma_def, iteratedDeriv_zero]

/-- The first polygamma function is the derivative of the digamma function (the trigamma
function). -/
@[simp]
theorem polygamma_one : polygamma 1 = deriv digamma := by
  rw [polygamma_def, iteratedDeriv_one]

/-- The derivative of $`\psi^{(n)}` is $`\psi^{(n+1)}`. This holds at every point, the poles
included, where both sides are junk values. It is a pre-simp lemma, so that it fires before
{name}`polygamma_zero` and {name}`polygamma_one` rewrite {lean}`polygamma n`. -/
@[simp↓]
theorem deriv_polygamma (n : ℕ) : deriv (polygamma n) = polygamma (n + 1) := by
  rw [polygamma_def, polygamma_def, iteratedDeriv_succ]

/-- The polygamma functions are analytic off the poles $`0, -1, -2, \ldots`. -/
theorem analyticAt_polygamma (n : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    AnalyticAt ℂ (polygamma n) z := by
  rw [polygamma_def, iteratedDeriv_eq_iterate]
  exact (analyticAt_digamma hz).iterated_deriv n

/-- The polygamma functions are differentiable off the poles $`0, -1, -2, \ldots`. -/
theorem differentiableAt_polygamma (n : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    DifferentiableAt ℂ (polygamma n) z :=
  (analyticAt_polygamma n hz).differentiableAt

/-- Off the poles, $`\psi^{(n)}` has derivative $`\psi^{(n+1)}`. -/
theorem hasDerivAt_polygamma (n : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasDerivAt (polygamma n) (polygamma (n + 1) z) z := by
  simpa using (differentiableAt_polygamma n hz).hasDerivAt

/-- At a real point $`x \notin \{0, -1, -2, \ldots\}`, in particular for $`x > 0`, $`\psi^{(n)}(x)`
is real: it is the {lean}`n`-th derivative of the real digamma function. It is a pre-simp lemma, so
that it fires before {name}`polygamma_zero` and {name}`polygamma_one` rewrite {lean}`polygamma n`.
-/
@[simp↓]
theorem polygamma_ofReal (n : ℕ) {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) :
    polygamma n x = ((iteratedDeriv n Real.digamma x : ℝ) : ℂ) := by
  rw [polygamma_def]
  exact TauCeti.iteratedDeriv_digamma_ofReal n hx

/-! ### The series of $`\psi^{(n)}` -/

/-- Away from its pole, that is for $`w \ne -k`, the derivative of the term of the polygamma series
of order {lean}`n` is the term of order $`n + 1`. -/
private theorem hasDerivAt_polygamma_term (n k : ℕ) {w : ℂ} (hw : (k : ℂ) + w ≠ 0) :
    HasDerivAt (fun w ↦ (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1))
      ((-1) ^ (n + 1 + 1) * ((n + 1)! : ℂ) / ((k : ℂ) + w) ^ (n + 1 + 1)) w := by
  convert ((hasDerivAt_id w).const_add (k : ℂ)).const_div_pow hw ((-1) ^ (n + 1) * (n ! : ℂ))
    (n + 1) using 1
  · rfl
  · rw [Nat.factorial_succ, id]
    push_cast
    ring

/-- With Lean's summands, the polygamma series of order $`n \ge 1` converges absolutely at every
point. At a pole $`z = -m`, the term $`k = m` is $`0` by the convention $`x / 0 = 0`, and the series
does not represent $`\psi^{(n)}(z)`. -/
theorem summable_norm_polygamma_series {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖(-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + z) ^ (n + 1)‖ :=
  ((TauCeti.hasSumUniformlyOn_div_natCast_add_pow ((-1) ^ (n + 1) * (n ! : ℂ))
    (p := n + 1) (by omega) (K := {z}) (R := ‖z‖) fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw]).hasSum (Set.mem_singleton z)).summable.norm

/-- *The series of the polygamma functions*: for $`n \ge 1` and $`z \notin \{0, -1, -2, \ldots\}`,
$`\psi^{(n)}(z) = (-1)^{n+1} n! \sum_{k \ge 0} (k + z)^{-n-1}`. The case $`n = 1` is DLMF 5.15.1,
Gauss' series {name}`Complex.hasSum_deriv_digamma`; the higher orders follow by termwise
differentiation. -/
theorem hasSum_polygamma {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasSum (fun k : ℕ ↦ (-1) ^ (n + 1) * n.factorial / ((k : ℂ) + z) ^ (n + 1))
      (polygamma n z) := by
  induction n, hn using Nat.le_induction generalizing z with
  | base => simpa [add_comm] using hasSum_deriv_digamma hz
  | succ n hn ih =>
    -- Differentiate the series of order `n` termwise on a ball around `z` free of poles, where
    -- it converges uniformly.
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_ne_neg_natCast hz)
    have hkw {w : ℂ} (hw : w ∈ Metric.ball z ε) (k : ℕ) : (k : ℂ) + w ≠ 0 := by
      rw [ne_eq, add_comm, add_eq_zero_iff_eq_neg]
      exact hball hw k
    have hU := TauCeti.hasSumUniformlyOn_div_natCast_add_pow ((-1) ^ (n + 1) * (n ! : ℂ))
      (p := n + 1) (by omega) (K := Metric.ball z ε) (R := ‖z‖ + ε)
      fun w hw ↦ by linarith [norm_le_norm_add_norm_sub' w z, (mem_ball_iff_norm.mp hw).le]
    have hL := hU.hasSumLocallyUniformlyOn.deriv Metric.isOpen_ball fun k w hw ↦
      (hasDerivAt_polygamma_term n k (hkw hw k)).differentiableAt.differentiableWithinAt
    -- Near `z`, the series of order `n` is `ψ⁽ⁿ⁾`, so their derivatives agree at `z`.
    have hsum : deriv (fun w ↦ ∑' k : ℕ, (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1))
        z = polygamma (n + 1) z := by
      have heq : (fun w ↦ ∑' k : ℕ, (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1))
          =ᶠ[𝓝 z] polygamma n := by
        filter_upwards [eventually_ne_neg_natCast hz] with w hw
        exact (ih hw).tsum_eq
      rw [heq.deriv_eq, deriv_polygamma]
    have hterm (k : ℕ) : deriv (fun w ↦ (-1) ^ (n + 1) * (n ! : ℂ) / ((k : ℂ) + w) ^ (n + 1)) z =
        (-1) ^ (n + 1 + 1) * ((n + 1)! : ℂ) / ((k : ℂ) + z) ^ (n + 1 + 1) :=
      (hasDerivAt_polygamma_term n k (hkw (Metric.mem_ball_self hε) k)).deriv
    simpa only [hterm, hsum] using hL.hasSum (Metric.mem_ball_self hε)

end Complex
