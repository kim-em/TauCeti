/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Window
public import TauCeti.Analysis.SpecialFunctions.Pow.NNRat
public import TauCeti.RingTheory.WittVector.GaussValuation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Log.Base
import scripts.DocRoles

set_option doc.verso true

/-!
# Gauss points of $`\mathcal{Y} = D(p) \cap D([\varpi])`

Let $`O` be the ring of integers of a valuation $`v` with values in $`\mathbb{R}_{\ge 0}` (a
{name}`Valuation` on $`K`), perfect of characteristic $`p`, and let $`\varpi \in O` be nonzero with
$`v(\varpi) < 1`; for instance $`O = \mathcal{O}_F` for a perfect nonarchimedean field $`F` of
characteristic $`p` with pseudouniformiser $`\varpi`, so that $`\mathbb{W} O = A_{\mathrm{inf}}`.
For $`0 < \rho < 1` the Gauss valuation

```
λ_ρ(∑ₙ [xₙ] pⁿ) = supₙ v(xₙ) ρⁿ
```

({name}`TauCeti.WittVector.gaussValuation`) defines a point $`\eta_{\rho}` of
$`\operatorname{Spv}(\mathbb{W} O)`, the _Gauss point_ of radius $`\rho`. It is continuous for the
$`(p, [\varpi])`-adic topology ({name}`TauCeti.WittVector.isContinuous_gaussValuation`), at most
$`1` everywhere, and does not vanish at $`p` or $`[\varpi]`, since $`\lambda_{\rho}(p) = \rho` and
$`\lambda_{\rho}([\varpi]) = v(\varpi)`. So $`\eta_{\rho}` lies in the open subset
$`\mathcal{Y} \subseteq \operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` whose quotient by Frobenius
is the adic Fargues–Fontaine curve; in particular $`\mathcal{Y}` is nonempty. Its support is
trivial, and its radius $`\kappa(\eta_{\rho})` is $`\log v(\varpi) / \log \rho`, in the
order-theoretic sense of {name}`TauCeti.FarguesFontaine.IsRadiusLowerBound`:
$`q = a / b \le \kappa(\eta_{\rho})` exactly when $`v(\varpi)^b \le \rho^a`. For $`q \ne 0` this
says $`v(\varpi)^{1 / q} \le \rho`, so for $`q, q' \ne 0` the Gauss points with
$`q \le \kappa \le q'` are those of radius $`\rho \in [v(\varpi)^{1 / q}, v(\varpi)^{1 / q'}]`: the
radius $`\kappa` and the Gauss radius $`\rho` are related reciprocally.

The radius $`\rho = 0` is allowed too: $`\lambda_0(\sum_n [x_n] p^n) = v(x_0)` is the valuation $`v`
pulled back along the projection $`\mathbb{W} O \to O` to the first coordinate. The point $`\eta_0`
still lies in $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`, but its support is
$`p \mathbb{W} O`, so it is not in $`\mathcal{Y}`.

## Main definitions

* {forward}`TauCeti.FarguesFontaine.gaussPoint` : the Gauss point
  $`\eta_{\rho} \in \operatorname{Spv}(\mathbb{W} O)`.

## Main results

* {forward}`TauCeti.FarguesFontaine.gaussPoint_vle_iff` : $`\eta_{\rho}` compares Witt vectors by
  $`\lambda_{\rho}`.
* {forward}`TauCeti.FarguesFontaine.supp_gaussPoint` : the support of $`\eta_{\rho}` is trivial.
* {forward}`TauCeti.FarguesFontaine.supp_gaussPoint_zero` : the support of $`\eta_0` is
  $`p \mathbb{W} O`.
* {forward}`TauCeti.FarguesFontaine.gaussPoint_mem_spa` : $`\eta_{\rho}` is a point of
  $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`, for $`0 \le \rho < 1`.
* {forward}`TauCeti.FarguesFontaine.gaussPoint_mem_spaY` : $`\eta_{\rho}` is a point of
  $`\mathcal{Y}`.
* {forward}`TauCeti.FarguesFontaine.spaY_nonempty` : $`\mathcal{Y}` is nonempty.
* {forward}`TauCeti.FarguesFontaine.isRadiusLowerBound_gaussPoint_iff` and its upper analogue : the
  radius of $`\eta_{\rho}` as a valuation inequality.
* {forward}`TauCeti.FarguesFontaine.isRadiusLowerBound_gaussPoint_iff_le_logb` and
  {forward}`TauCeti.FarguesFontaine.isRadiusUpperBound_gaussPoint_iff_logb_le` : the real-valued
  radius dictionary for $`\eta_{\rho}`.
* {forward}`TauCeti.FarguesFontaine.isRadiusLowerBound_gaussPoint_iff_rpow` and its upper analogue :
  the reciprocal radius dictionary,
  $`q \le \kappa(\eta_{\rho}) \leftrightarrow v(\varpi)^{1 / q} \le \rho` for $`q \ne 0`.

## References

* L. Fargues and J.-M. Fontaine, _Courbes et fibrés vectoriels en théorie de Hodge p-adique_,
  Astérisque 406 (2018), Chapter 1.
* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, lecture notes, Arizona Winter School 2017,
  §3.1.
* K. S. Kedlaya, _Noetherian properties of Fargues–Fontaine curves_, IMRN 2016, no. 8,
  §2, for the radius parametrisation of the interval rings.
-/

public section

open scoped NNReal

namespace TauCeti.FarguesFontaine

open TauCeti.ValuationSpectrum _root_.WittVector TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K] [CharP O p]
  [PerfectRing O p] {v : Valuation K ℝ≥0} {ρ : ℝ≥0}

variable (p) in
/-- *The Gauss point $`\eta_{\rho}`* of $`\operatorname{Spv}(\mathbb{W} O)`, for $`\rho < 1`: the
point given by the Gauss valuation $`\lambda_{\rho}(\sum_n [x_n] p^n) = \sup_n v(x_n) \rho^n`. -/
noncomputable def gaussPoint (hv : v.Integers O) (ρ : ℝ≥0) (hρ : ρ < 1) :
    Spv (WittVector p O) :=
  ofValuation (gaussValuation p hv ρ hρ)

/-- The Gauss point $`\eta_{\rho}` is the point defined by the Gauss valuation $`\lambda_{\rho}`. -/
theorem gaussPoint_eq_ofValuation (hv : v.Integers O) (hρ : ρ < 1) :
    gaussPoint p hv ρ hρ = ofValuation (gaussValuation p hv ρ hρ) :=
  (rfl)

/-- The Gauss point $`\eta_{\rho}` compares Witt vectors by their Gauss valuations. -/
@[simp]
theorem gaussPoint_vle_iff (hv : v.Integers O) (hρ : ρ < 1) (x y : WittVector p O) :
    (gaussPoint p hv ρ hρ).toValuativeRel.vle x y ↔
      gaussValuation p hv ρ hρ x ≤ gaussValuation p hv ρ hρ y :=
  vle_ofValuation _ x y

/-- *The support of a Gauss point is trivial*, for $`0 < \rho`. -/
@[simp]
theorem supp_gaussPoint (hv : v.Integers O) (hρ₀ : 0 < ρ) (hρ : ρ < 1) :
    (gaussPoint p hv ρ hρ).supp = ⊥ :=
  Ideal.ext fun x ↦ by
    rw [mem_supp_iff, gaussPoint_vle_iff, map_zero, nonpos_iff_eq_zero,
      gaussValuation_eq_zero_iff hv hρ₀, Ideal.mem_bot]

/-- *The support of the Gauss point of radius $`0` is $`p \mathbb{W} O`.* The valuation $`\lambda_0`
only sees the first Teichmüller coordinate, $`\lambda_0(\sum_n [x_n] p^n) = v(x_0)`, which vanishes
exactly on the multiples of {lean}`p`. -/
@[simp]
theorem supp_gaussPoint_zero (hv : v.Integers O) :
    (gaussPoint p hv 0 zero_lt_one).supp = Ideal.span {(p : WittVector p O)} := by
  -- `λ_0(x) = v(x₀)`, since the weights `0 ^ n` vanish for `n ≥ 1`
  have hval (x : WittVector p O) : gaussValuation p hv 0 zero_lt_one x =
      v (algebraMap O K (x.teichmullerCoeff 0)) := by
    refine le_antisymm ?_ (by simpa using le_gaussValuation hv zero_lt_one x 0)
    rw [gaussValuation_apply]
    exact ciSup_le fun n ↦ by cases n <;> simp
  ext x
  rw [mem_supp_iff, gaussPoint_vle_iff, map_zero, nonpos_iff_eq_zero, hval, map_eq_zero,
    map_eq_zero_iff _ hv.hom_inj, teichmullerCoeff_zero, ← pow_one (p : WittVector p O),
    mem_span_p_pow_iff_le_coeff_eq_zero]
  simp

/-- *The Gauss point $`\eta_{\rho}` lies in $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`*, for
$`\rho < 1`, {lean}`ϖ` with $`v(\varpi) < 1`, and the $`(p, [\varpi])`-adic topology on
$`\mathbb{W} O`. This includes the radius $`\rho = 0`. -/
theorem gaussPoint_mem_spa [TopologicalSpace (WittVector p O)] {ϖ : O}
    (hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})) (hv : v.Integers O)
    (hρ : ρ < 1) (hϖ : v (algebraMap O K ϖ) < 1) :
    gaussPoint p hv ρ hρ ∈ spa (⊤ : Subring (WittVector p O)) := by
  rw [mem_spa_iff, gaussPoint_eq_ofValuation, isContinuous_ofValuation_iff,
    ← gaussPoint_eq_ofValuation]
  exact ⟨isContinuous_gaussValuation hI hv hρ hϖ, fun a _ ↦ by simp [gaussValuation_le_one]⟩

/-- *The Gauss point $`\eta_{\rho}` lies in $`\mathcal{Y} = D(p) \cap D([\varpi])`*, for
$`0 < \rho < 1`, a nonzero {lean}`ϖ` with $`v(\varpi) < 1`, and the $`(p, [\varpi])`-adic topology
on $`\mathbb{W} O`. -/
theorem gaussPoint_mem_spaY [TopologicalSpace (WittVector p O)] {ϖ : O}
    (hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})) (hv : v.Integers O)
    (hρ₀ : 0 < ρ) (hρ : ρ < 1) (hϖ₀ : ϖ ≠ 0) (hϖ : v (algebraMap O K ϖ) < 1) :
    gaussPoint p hv ρ hρ ∈ spaY p ϖ := by
  rw [mem_spaY_iff]
  refine ⟨gaussPoint_mem_spa hI hv hρ hϖ, ?_, ?_⟩ <;>
    simp [hρ₀.ne', map_eq_zero_iff _ hv.hom_inj, hϖ₀]

/-- *$`\mathcal{Y}` is nonempty*: if {lean}`O` has a nonzero element {lean}`ϖ` with
$`v(\varpi) < 1`, then the open subset $`\mathcal{Y} = D(p) \cap D([\varpi])` of
$`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` contains the Gauss points, for the
$`(p, [\varpi])`-adic topology. -/
theorem spaY_nonempty [TopologicalSpace (WittVector p O)] {ϖ : O}
    (hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})) (hv : v.Integers O)
    (hϖ₀ : ϖ ≠ 0) (hϖ : v (algebraMap O K ϖ) < 1) : (spaY p ϖ).Nonempty :=
  ⟨_, gaussPoint_mem_spaY (ρ := 2⁻¹) hI hv (by norm_num) (by norm_num) hϖ₀ hϖ⟩

/-- *The radius of a Gauss point, from below.* For $`q = a / b` in lowest terms, the predicate
{lean}`IsRadiusLowerBound p ϖ q (gaussPoint p hv ρ hρ)` holds exactly when
$`v(\varpi)^b \le \rho^a`. This holds for all
$`\rho < 1` and {lean}`ϖ`; when moreover $`0 < \rho` and $`0 < v(\varpi) < 1`, it says that
$`q \le \log v(\varpi) / \log \rho`, so the radius $`\kappa(\eta_{\rho})` is
$`\log v(\varpi) / \log \rho`. -/
theorem isRadiusLowerBound_gaussPoint_iff (hv : v.Integers O) (hρ : ρ < 1) (ϖ : O) (q : ℚ≥0) :
    IsRadiusLowerBound p ϖ q (gaussPoint p hv ρ hρ) ↔
      v (algebraMap O K ϖ) ^ q.den ≤ ρ ^ q.num := by
  rw [isRadiusLowerBound_iff_of_eq_div q.den_ne_zero (NNRat.num_div_den q).symm]
  simp

/-- *The radius of a Gauss point, from above.* For $`q = a / b` in lowest terms, the predicate
{lean}`IsRadiusUpperBound p ϖ q (gaussPoint p hv ρ hρ)` holds exactly when
$`\rho^a \le v(\varpi)^b`. This holds for all
$`\rho < 1` and {lean}`ϖ`; when moreover $`0 < \rho` and $`0 < v(\varpi) < 1`, it says that
$`\log v(\varpi) / \log \rho \le q`. -/
theorem isRadiusUpperBound_gaussPoint_iff (hv : v.Integers O) (hρ : ρ < 1) (ϖ : O) (q : ℚ≥0) :
    IsRadiusUpperBound p ϖ q (gaussPoint p hv ρ hρ) ↔
      ρ ^ q.num ≤ v (algebraMap O K ϖ) ^ q.den := by
  rw [isRadiusUpperBound_iff_of_eq_div q.den_ne_zero (NNRat.num_div_den q).symm]
  simp

/-- *The lower radius bound on a Gauss point is a real ratio inequality.* When the coefficient norm
of {lean}`ϖ` is positive, the order-theoretic condition $`q \le \kappa(\eta_{\rho})` is equivalent
to {lean}`(q : ℝ) ≤ Real.logb (ρ : ℝ) (v (algebraMap O K ϖ))`. For $`\rho = 0` both sides say
$`q = 0`. This is the real-valued form of the radius dictionary used for interval rings. -/
theorem isRadiusLowerBound_gaussPoint_iff_le_logb (hv : v.Integers O) (hρ : ρ < 1)
    (ϖ : O) (hϖ₀ : 0 < v (algebraMap O K ϖ)) (q : ℚ≥0) :
    IsRadiusLowerBound p ϖ q (gaussPoint p hv ρ hρ) ↔
      (q : ℝ) ≤ Real.logb (ρ : ℝ) (v (algebraMap O K ϖ)) := by
  rw [isRadiusLowerBound_gaussPoint_iff hv hρ ϖ q]
  rcases eq_or_ne ρ 0 with rfl | hρ₀
  · -- For `ρ = 0` both sides say `q = 0`, as `v ϖ ≤ 1` and `logb 0 _ = 0`.
    rcases eq_or_ne q 0 with rfl | hq
    · simpa using hv.map_le_one ϖ
    · have hq' : q.num ≠ 0 := NNRat.num_ne_zero.mpr hq
      simp [hq, hq', (pow_pos hϖ₀ q.den).not_ge]
  rw [← NNReal.coe_le_coe, NNRat.cast_def]
  push_cast
  have hρ₀' : 0 < ρ := pos_iff_ne_zero.2 hρ₀
  exact Real.pow_le_pow_iff_div_le_logb_of_base_lt_one hρ₀' hρ hϖ₀ q.den_pos

/-- *The upper radius bound on a Gauss point is a real ratio inequality.* When the coefficient norm
of {lean}`ϖ` is positive and the Gauss radius lies in $`(0, 1)`, $`\kappa(\eta_{\rho}) \le q` is
equivalent to {lean}`Real.logb (ρ : ℝ) (v (algebraMap O K ϖ)) ≤ (q : ℝ)`. -/
theorem isRadiusUpperBound_gaussPoint_iff_logb_le (hv : v.Integers O) (hρ₀ : 0 < ρ) (hρ : ρ < 1)
    (ϖ : O) (hϖ₀ : 0 < v (algebraMap O K ϖ)) (q : ℚ≥0) :
    IsRadiusUpperBound p ϖ q (gaussPoint p hv ρ hρ) ↔
      Real.logb (ρ : ℝ) (v (algebraMap O K ϖ)) ≤ (q : ℝ) := by
  rw [isRadiusUpperBound_gaussPoint_iff hv hρ ϖ q, ← NNReal.coe_le_coe, NNRat.cast_def]
  push_cast
  exact Real.pow_le_pow_iff_logb_le_div_of_base_lt_one hρ₀ hρ hϖ₀ q.den_pos

/-- *The reciprocal radius dictionary, from below.* For $`q \ne 0`, the bound
$`q \le \kappa(\eta_{\rho})` holds exactly when $`v(\varpi)^{1 / q} \le \rho`. So for $`q' \ne 0`
too, the Gauss points with $`q \le \kappa \le q'` are those of radius
$`\rho \in [v(\varpi)^{1 / q}, v(\varpi)^{1 / q'}]`
({forward}`isRadiusUpperBound_gaussPoint_iff_rpow`).
-/
theorem isRadiusLowerBound_gaussPoint_iff_rpow (hv : v.Integers O) (hρ : ρ < 1) (ϖ : O)
    {q : ℚ≥0} (hq : q ≠ 0) :
    IsRadiusLowerBound p ϖ q (gaussPoint p hv ρ hρ) ↔
      v (algebraMap O K ϖ) ^ ((q : ℝ)⁻¹) ≤ ρ := by
  have hnum : (0 : ℝ) < q.num := by exact_mod_cast NNRat.num_pos.mpr (pos_iff_ne_zero.mpr hq)
  rw [isRadiusLowerBound_gaussPoint_iff, NNReal.rpow_inv_nnratCast, NNReal.rpow_inv_le_iff hnum,
    NNReal.rpow_natCast]

/-- *The reciprocal radius dictionary, from above.* For $`q \ne 0`, the bound
$`\kappa(\eta_{\rho}) \le q` holds exactly when $`\rho \le v(\varpi)^{1 / q}`. -/
theorem isRadiusUpperBound_gaussPoint_iff_rpow (hv : v.Integers O) (hρ : ρ < 1) (ϖ : O)
    {q : ℚ≥0} (hq : q ≠ 0) :
    IsRadiusUpperBound p ϖ q (gaussPoint p hv ρ hρ) ↔
      ρ ≤ v (algebraMap O K ϖ) ^ ((q : ℝ)⁻¹) := by
  have hnum : (0 : ℝ) < q.num := by exact_mod_cast NNRat.num_pos.mpr (pos_iff_ne_zero.mpr hq)
  rw [isRadiusUpperBound_gaussPoint_iff, NNReal.rpow_inv_nnratCast, NNReal.le_rpow_inv_iff hnum,
    NNReal.rpow_natCast]

end TauCeti.FarguesFontaine
