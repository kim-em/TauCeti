/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.F1.EulerIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal branch of Appell's $`F_1`

For all parameters, the regularized Appell series
$`\mathbf{F}_1(\alpha; \beta, \beta'; \gamma; x, y)` continues analytically from the simplex
$`\|x\| + \|y\| < 1` to the principal domain {name}`Complex.appellDomain1`
$`= \{1 - x \in \operatorname{slitPlane}, 1 - y \in \operatorname{slitPlane}\}`
({name}`Complex.exists_isAppellContinuation_F1`, from Euler's integral and two contiguous
relations). The principal branch {forward}`Complex.regularizedAppellF1` is the value of that
continuation, unique by {name}`Complex.IsAppellContinuation.eqOn_appellDomain1`, and $`0` off
{forward_lean (ns := Complex.IsAppellContinuation)}`appellDomain1`; {forward}`Complex.appellF1` is
$`\Gamma(\gamma) \mathbf{F}_1`.

## Main definitions

* {forward_lean}`Complex.regularizedAppellF1 a b b' c x y`: the principal branch of
  $`\mathbf{F}_1(\alpha; \beta, \beta'; \gamma; x, y)`.
* {forward_lean}`Complex.appellF1 a b b' c x y`: the principal branch of
  $`F_1 = \Gamma(\gamma) \mathbf{F}_1`.

## Main results

* {forward}`Complex.isAppellContinuation_regularizedAppellF1`,
  {forward}`Complex.IsAppellContinuation.regularizedAppellF1_eq`: $`\mathbf{F}_1` is a continuation
  of the series to {forward_lean (ns := Complex.IsAppellContinuation)}`appellDomain1`, and equals
  every such continuation there.
* {forward}`Complex.regularizedAppellF1_eq_eulerIntegral`: Euler's integral for
  $`0 < re \alpha < re \gamma` on {forward_lean (ns := Complex.IsAppellContinuation)}`appellDomain1`
  (DLMF 16.15.1); {forward}`Complex.appellF1_eq_integral`: its classical form with $`\Gamma(\gamma)`
  in the numerator.
* {forward}`Complex.regularizedAppellF1_eq_series`, {forward}`Complex.appellF1_eq_appellF1Series`:
  agreement with the series on the bidisc.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), _Encyclopedia of Special Functions: The Askey–Bateman Project_,
  Vol. II, Cambridge University Press, 2020, Thm. 3.4.1.
* NIST _Digital Library of Mathematical Functions_, Release 1.2.8, 16.15.1,
  {url}`https://dlmf.nist.gov/16.15`.
-/

public section

namespace Complex

open scoped Classical in
/-- The principal branch of the regularized Appell function
$`\mathbf{F}_1(\alpha; \beta, \beta'; \gamma; x, y)`, for all complex parameters and
{lean}`(x, y) ∈ appellDomain1`: the value of the analytic continuation of the regularized series
from the simplex to {name}`appellDomain1`, which exists
({name}`Complex.exists_isAppellContinuation_F1`) and is unique there
({name}`Complex.IsAppellContinuation.eqOn_appellDomain1`). The value $`0` off {name}`appellDomain1`
is junk. -/
noncomputable def regularizedAppellF1 (a b b' c x y : ℂ) : ℂ :=
  if h : ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f then
    if (x, y) ∈ appellDomain1 then h.choose (x, y) else 0
  else 0

/-- The principal branch of Appell's
$`F_1(\alpha; \beta, \beta'; \gamma; x, y) = \Gamma(\gamma) \mathbf{F}_1(\alpha; \beta, \beta'; \gamma; x, y)`;
the value $`0` at $`\gamma \in \{0, -1, -2, \ldots\}` is Mathlib's junk value of $`\Gamma`, and off
{name}`appellDomain1` it is the junk value of $`\mathbf{F}_1`. -/
noncomputable def appellF1 (a b b' c x y : ℂ) : ℂ :=
  Gamma c * regularizedAppellF1 a b b' c x y

/-- The defining formula of {name}`Complex.appellF1`. -/
theorem appellF1_def (a b b' c x y : ℂ) :
    appellF1 a b b' c x y = Gamma c * regularizedAppellF1 a b b' c x y := (rfl)

/-- On {name}`appellDomain1`, $`\mathbf{F}_1` is the value of any continuation of its series to
{name}`appellDomain1`. -/
theorem IsAppellContinuation.regularizedAppellF1_eq {a b b' c : ℂ} {f : ℂ × ℂ → ℂ}
    (hf : IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f)
    {x y : ℂ} (hxy : (x, y) ∈ appellDomain1) :
    regularizedAppellF1 a b b' c x y = f (x, y) := by
  have h : ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f := ⟨f, hf⟩
  rw [regularizedAppellF1, dite_eq_left h, ite_eq_left hxy]
  exact h.choose_spec.eqOn_appellDomain1 hf hxy

/-- Off {name}`appellDomain1`, $`\mathbf{F}_1` has the junk value $`0`. -/
@[simp]
theorem regularizedAppellF1_of_notMem_appellDomain1 {a b b' c x y : ℂ}
    (hxy : (x, y) ∉ appellDomain1) : regularizedAppellF1 a b b' c x y = 0 := by
  simp [regularizedAppellF1, hxy]

/-- Off {name}`appellDomain1`, $`F_1` has the junk value $`0`. -/
@[simp]
theorem appellF1_of_notMem_appellDomain1 {a b b' c x y : ℂ} (hxy : (x, y) ∉ appellDomain1) :
    appellF1 a b b' c x y = 0 := by
  rw [appellF1_def, regularizedAppellF1_of_notMem_appellDomain1 hxy, mul_zero]

/-- $`\mathbf{F}_1` continues its series analytically from the simplex to {name}`appellDomain1`. -/
theorem isAppellContinuation_regularizedAppellF1 (a b b' c : ℂ) :
    IsAppellContinuation appellDomain1 (fun p => regularizedAppellF1Series a b b' c p.1 p.2)
      (fun p => regularizedAppellF1 a b b' c p.1 p.2) := by
  obtain ⟨f, hf⟩ := exists_isAppellContinuation_F1 a b b' c
  exact hf.congr isOpen_appellDomain1 appellSimplex_subset_appellDomain1
    fun _ hz ↦ (hf.regularizedAppellF1_eq hz).symm

/-- *Euler's integral for $`\mathbf{F}_1`* (DLMF 16.15.1, regularized): for
$`0 < re \alpha < re \gamma` and {lean}`(x, y) ∈ appellDomain1`,
$`\mathbf{F}_1(\alpha; \beta, \beta'; \gamma; x, y) = (\Gamma(\alpha) \Gamma(\gamma - \alpha))^{-1} \int_0^1 u^{\alpha-1} (1 - u)^{\gamma-\alpha-1} (1 - xu)^{-\beta} (1 - yu)^{-\beta'} \, du`.
-/
theorem regularizedAppellF1_eq_eulerIntegral {a b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1)
    (ha : 0 < a.re) (hac : a.re < c.re) :
    regularizedAppellF1 a b b' c x y = appellF1EulerIntegral a b b' c x y := by
  refine IsAppellContinuation.regularizedAppellF1_eq
    ⟨analyticOnNhd_appellF1EulerIntegral b b' ha hac, fun z hz ↦ ?_⟩ h
  rw [regularizedAppellF1Series_def,
    (hasSum_appellF1EulerIntegral b b' ha hac (appellSimplex_subset_appellBidisc hz)).tsum_eq]

/-- *Euler's integral for $`F_1`* (DLMF 16.15.1): for $`0 < re \alpha < re \gamma` and
{lean}`(x, y) ∈ appellDomain1`,
$`F_1(\alpha; \beta, \beta'; \gamma; x, y) = \frac{\Gamma(\gamma)}{\Gamma(\alpha) \Gamma(\gamma - \alpha)} \int_0^1 u^{\alpha-1} (1 - u)^{\gamma-\alpha-1} (1 - xu)^{-\beta} (1 - yu)^{-\beta'} \, du`.
-/
theorem appellF1_eq_integral {a b b' c x y : ℂ} (h : (x, y) ∈ appellDomain1) (ha : 0 < a.re)
    (hac : a.re < c.re) :
    appellF1 a b b' c x y =
      Gamma c / (Gamma a * Gamma (c - a)) *
        ∫ u : ℝ in 0..1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
          ((1 - x * u) ^ (-b) * (1 - y * u) ^ (-b')) := by
  rw [appellF1_def, regularizedAppellF1_eq_eulerIntegral h ha hac, appellF1EulerIntegral_def,
    div_eq_mul_inv, mul_assoc]

/-- $`\mathbf{F}_1` is the sum of its regularized series on the bidisc $`\max(\|x\|, \|y\|) < 1`,
for all parameters. -/
theorem regularizedAppellF1_eq_series (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF1 a b b' c x y = regularizedAppellF1Series a b b' c x y := by
  obtain ⟨f, hf, heq⟩ := exists_analyticOnNhd_eqOn_regularizedAppellF1Series a b b' c
  rw [IsAppellContinuation.regularizedAppellF1_eq ⟨hf, heq.mono appellSimplex_subset_appellBidisc⟩
    (appellBidisc_subset_appellDomain1 h)]
  exact heq h

/-- $`F_1` is the sum of its classical series $`\Gamma(\gamma) \mathbf{F}_1` on the bidisc, for all
parameters. -/
theorem appellF1_eq_appellF1Series (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF1 a b b' c x y = appellF1Series a b b' c x y := by
  rw [appellF1_def, appellF1Series_def, regularizedAppellF1_eq_series a b b' c h]

end Complex
