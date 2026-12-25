/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Summable
import scripts.DocRoles

set_option doc.verso true

/-!
# The series of translates over $`G_f/K_A` weighted by coefficients

For a set $`A` of finite places, coefficients $`c` on $`G_f` and a function $`y` on $`G(s)`, the
series
$`\operatorname{rallisSeries}(c, A, y, g) = \sum_{q \in G_f/K_A} c(r(q)) \cdot y(g \cdot (1, r(q)))`
sums the right translates of $`y` by the representatives $`r(q)` of the cosets of the level $`K_A`
({forward}`TauCeti.finiteAdelicUnitaryGroup.cosetRep`). If the moduli $`|c(r(q))|` are summable,
then for bounded $`y` the series converges absolutely and uniformly
({forward (full := TauCeti.finiteAdelicUnitaryGroup.summable_norm_rallisSeries_term)}`summable_norm_rallisSeries_term`,
{forward (full := TauCeti.finiteAdelicUnitaryGroup.hasSum_rallisSeries)}`hasSum_rallisSeries`,
{forward (full := TauCeti.finiteAdelicUnitaryGroup.tendstoUniformly_rallisSeries)}`tendstoUniformly_rallisSeries`),
is bounded by the sum of the moduli times $`\sup |y|`
({forward (full := TauCeti.finiteAdelicUnitaryGroup.norm_rallisSeries_le)}`norm_rallisSeries_le`)
and is continuous for continuous $`y`
({forward (full := TauCeti.finiteAdelicUnitaryGroup.continuous_rallisSeries)}`continuous_rallisSeries`);
it commutes with left translations
({forward (full := TauCeti.finiteAdelicUnitaryGroup.rallisSeries_comp_mul_left)}`rallisSeries_comp_mul_left`).
The moduli are summable when $`E` contains roots of $`X^2 + X + 1` and $`X^2 + 1`, $`2n < M` and
$`|c(r(q))| \le [L : L \cap r(q)^{-1}L]^{-M/2}` on the representatives
({forward (full := TauCeti.finiteAdelicUnitaryGroup.summable_norm_cosetRep_of_le_vacuumCoeffNorm)}`summable_norm_cosetRep_of_le_vacuumCoeffNorm`).

With $`c` the vacuum coefficient $`(b(\det g)\cdot\Delta(g)^M)^{-1}`, whose modulus is
$`[L : L \cap g^{-1}L]^{-M/2}`, this is the series of translates used in the unramified part of the
Rallis inner product formula in Weil's convergent range: S. Rallis, _Injectivity properties of
liftings associated to Weil representations_, Compositio Math. 52 (1984); J.-S. Li, *Non-vanishing
theorems for the cohomology of certain arithmetic quotients*, J. Reine Angew. Math. 428 (1992).

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC):
New.SiegelWeil.rallisSeries, New.SiegelWeil.tendstoUniformly_rallisSeries,
New.SiegelWeil.norm_rallisSeries_le, New.SiegelWeil.continuous_rallisSeries and
the lemma on composing the series with left multiplication, of
[src/Lib/SiegelWeil/UnramifiedSeries/](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/SiegelWeil/UnramifiedSeries).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-- The series $`\Sigma_{q \in G_f/K_A} c(r(q)) \cdot y(g \cdot (1, r(q)))` of right translates of
{lean}`y` by the representatives $`r(q)` of the cosets of $`K_A`, weighted by the coefficients
{lean}`c`. -/
def rallisSeries (c : finiteAdelicUnitaryGroup E ι → ℂ) (A : Set (HeightOneSpectrum (𝓞 E)))
    (y : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) : ℂ :=
  ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
    c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q))

/-- The defining sum of {name}`rallisSeries`. -/
theorem rallisSeries_def (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) (y : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) :
    rallisSeries c A y g = ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)) := (rfl)

/-- The series of translates commutes with left translations: applied to {lean}`fun g' ↦ y (x * g')`
and evaluated at {lean}`g`, it is the series of {lean}`y` at $`x \cdot g`. -/
@[simp]
theorem rallisSeries_comp_mul_left (c : finiteAdelicUnitaryGroup E ι → ℂ)
    (A : Set (HeightOneSpectrum (𝓞 E))) (y : adelicUnitaryGroup E s → ℂ)
    (x g : adelicUnitaryGroup E s) :
    rallisSeries c A (fun g' ↦ y (x * g')) g = rallisSeries c A y (x * g) := by
  simp only [rallisSeries_def, mul_assoc]

/-- If {lean}`E` contains roots of $`X^2 + X + 1` and $`X^2 + 1` and $`2n < M`, coefficients bounded
on the representatives by the moduli of the vacuum coefficients are absolutely summable over the
cosets of $`K_A`. -/
theorem summable_norm_cosetRep_of_le_vacuumCoeffNorm {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {M : ℕ} (hM : 2 * Nat.card ι < M) {c : finiteAdelicUnitaryGroup E ι → ℂ}
    (A : Set (HeightOneSpectrum (𝓞 E)))
    (hc : ∀ q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      ‖c (cosetRep q)‖ ≤ vacuumCoeffNorm M (cosetRep q)) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖ :=
  (summable_vacuumCoeffNorm_cosetRep hω hi hM A).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc

variable {c : finiteAdelicUnitaryGroup E ι → ℂ} {A : Set (HeightOneSpectrum (𝓞 E))}
  (hc : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦ ‖c (cosetRep q)‖)
  {y : adelicUnitaryGroup E s → ℂ} {C : ℝ} (hy : ∀ g, ‖y g‖ ≤ C)
include hc hy

/-- If $`\Sigma_q \|c(r(q))\| < \infty` and {lean}`y` is bounded, the terms of
{lean}`rallisSeries c A y g` are absolutely summable. -/
theorem summable_norm_rallisSeries_term (g : adelicUnitaryGroup E s) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      ‖c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q))‖ :=
  (hc.mul_right C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_mul_le_of_le le_rfl (hy _)

/-- If $`\Sigma_q \|c(r(q))\| < \infty` and {lean}`y` is bounded, the terms of
{lean}`rallisSeries c A y g` sum to it. -/
theorem hasSum_rallisSeries (g : adelicUnitaryGroup E s) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
      (rallisSeries c A y g) :=
  (summable_norm_rallisSeries_term hc hy g).of_norm.hasSum

/-- If $`\Sigma_q \|c(r(q))\| < \infty` and {lean}`y` is bounded by {lean}`C`, the partial sums of
{lean}`rallisSeries c A y` over finite sets of cosets converge to it uniformly. -/
theorem tendstoUniformly_rallisSeries :
    TendstoUniformly (fun (Q : Finset (finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A)) g ↦
      ∑ q ∈ Q, c (cosetRep q) * y (g * adelicUnitaryGroup.ofFinite E s (cosetRep q)))
      (rallisSeries c A y) Filter.atTop :=
  tendstoUniformly_tsum (hc.mul_right C) fun _ _ ↦ norm_mul_le_of_le le_rfl (hy _)

/-- If $`\Sigma_q \|c(r(q))\| < \infty` and {lean}`y` is bounded by {lean}`C`, then
$`|\operatorname{rallisSeries}(c, A, y)| \le \left(\sum_q |c(r(q))|\right) \cdot C`. -/
theorem norm_rallisSeries_le (g : adelicUnitaryGroup E s) :
    ‖rallisSeries c A y g‖ ≤
      (∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A, ‖c (cosetRep q)‖) * C :=
  tsum_of_norm_bounded (hc.hasSum.mul_right C) fun _ ↦ norm_mul_le_of_le le_rfl (hy _)

/-- If $`\Sigma_q \|c(r(q))\| < \infty` and {lean}`y` is continuous and bounded,
{lean}`rallisSeries c A y` is continuous. -/
theorem continuous_rallisSeries (hy_cont : Continuous y) : Continuous (rallisSeries c A y) :=
  (tendstoUniformly_rallisSeries hc hy).continuous (.of_forall fun _ ↦ by fun_prop)

end TauCeti.finiteAdelicUnitaryGroup
