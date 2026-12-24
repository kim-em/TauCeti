/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.Additive.GowersNorm.DiscreteCube
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrability of products over the discrete cube

Gowers norms, box norms and directional box norms of dimension $`k` are integrals of products
$`\prod_{\omega} \operatorname{conjPow}(\omega, F \omega(v \omega(x)))` over the $`2^k` vertices
$`\omega` of the cube {forward_lean}`ι → Bool`, where $`k = |\iota|` and each $`v \omega` is a
measure-preserving map. This file shows that such a product is integrable as soon as every
$`F \omega` lies in $`L^{2^k}`, with

$`\int \left\|\prod_{\omega} \operatorname{conjPow}(\omega, F \omega(v \omega(x)))\right\| \le \prod_{\omega} \|F \omega\|_{L^{2^k}}`.

This is the generalized Hölder inequality with $`2^k` exponents all equal to $`2^k`
({name}`TauCeti.integral_prod_norm_le_prod_eLpNorm`), after the measure-preserving changes of
variables $`F \omega \mapsto F \omega \circ v \omega`, which do not change $`L^p` norms; the
conjugations $`\operatorname{conjPow}(\omega)` do not change norms either. Nothing is assumed about
the maps $`v \omega` jointly: they need not be independent or injective.

The results are then specialized to the three shapes of cube that the norms use:

* the cube $`x + \omega \cdot h` of a Gowers norm, and more generally $`x + g \omega z` for
  measurable maps $`g \omega` and a point $`(x, z)` drawn from $`\mu \otimes P`, where $`\mu` is a
  right-invariant measure on an additive monoid and $`P` is a probability measure; this covers the
  cubes $`x + \sum_{i} \operatorname{select}(\omega, y^0, y^1, i)` of directional box norms as well;
* the box vertices $`\operatorname{select}(\omega, x^0, x^1)` of a box norm, for two independent
  samples $`x^0`, $`x^1` of a finite product of probability measures.

Along the way, {name}`TauCeti.DiscreteCube.shift` ω is measurable, the map
$`(x^0, x^1) \mapsto \operatorname{select}(\omega, x^0, x^1)` is measurable and measure-preserving,
and the directional cube point
$`(y^0, y^1) \mapsto \sum_{i} \operatorname{select}(\omega, y^0, y^1, i)` is measurable.

The dimension enters the statements through a hypothesis $`\operatorname{card}(\iota) = k`, so that
for the cube {forward_lean}`Fin k → Bool` the exponent is literally $`2^k` (take
{forward_lean}`Fintype.card_fin k`).

## Main results

* {forward}`TauCeti.DiscreteCube.integrable_prod_conjPow_comp`,
  {forward}`TauCeti.DiscreteCube.integral_norm_prod_conjPow_comp_le`: the general statement.
* {forward}`TauCeti.DiscreteCube.integrable_prod_conjPow_add_comp`,
  {forward}`TauCeti.DiscreteCube.integral_norm_prod_conjPow_add_comp_le`: cubes $`x + g \omega z`.
* {forward}`TauCeti.DiscreteCube.integrable_prod_conjPow_add_shift`,
  {forward}`TauCeti.DiscreteCube.integral_norm_prod_conjPow_add_shift_le`: Gowers cubes
  $`x + \omega \cdot h`.
* {forward}`TauCeti.DiscreteCube.integrable_prod_conjPow_add_sum_select`,
  {forward}`TauCeti.DiscreteCube.integral_norm_prod_conjPow_add_sum_select_le`: directional cubes
  $`x + \sum_{i} \operatorname{select}(\omega, y^0, y^1, i)`.
* {forward}`TauCeti.DiscreteCube.integrable_prod_conjPow_select`,
  {forward}`TauCeti.DiscreteCube.integral_norm_prod_conjPow_select_le`: box vertices
  $`\operatorname{select}(\omega, x^0, x^1)`.

## References

* B. Green and T. Tao, _Linear equations in primes_, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
* N. Kravitz, B. Kuca and J. Leng, _Quantitative concatenation for polynomial box norms_, §3.3.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.DiscreteCube

variable {ι : Type*} [Fintype ι]

/-! ### Measurability of the cube maps -/

/-- The shift $`h \mapsto \omega \cdot h` is measurable. -/
@[fun_prop]
theorem measurable_shift {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ω : ι → Bool) : Measurable (shift ω : (ι → G) → G) := by
  simp_rw [funext (shift_apply ω)]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  cases ω i <;> simp [measurable_pi_apply]

section Select

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

omit [Fintype ι] in
/-- The box vertex $`(x^0, x^1) \mapsto \operatorname{select}(\omega, x^0, x^1)` is measurable. -/
@[fun_prop]
theorem measurable_select (ω : ι → Bool) :
    Measurable fun x : (∀ i, X i) × (∀ i, X i) ↦ select ω x.1 x.2 := by
  simp_rw [select_eq_piecewise]
  exact measurable_piecewise_snd_fst

/-- *The box vertices have the product distribution.* If $`x^0` and $`x^1` are independent samples
of a finite product of probability measures, so is the vertex
$`\operatorname{select}(\omega, x^0, x^1)` of the box they span. -/
theorem measurePreserving_select (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ω : ι → Bool) :
    MeasurePreserving (fun x : (∀ i, X i) × (∀ i, X i) ↦ select ω x.1 x.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  simp_rw [select_eq_piecewise]
  exact measurePreserving_piecewise μ {i | ω i = true}

end Select

/-- The directional cube point
$`(y^0, y^1) \mapsto \sum_{i} \operatorname{select}(\omega, y^0, y^1, i)` is measurable. -/
@[fun_prop]
theorem measurable_sum_select {G : Type*} [AddCommMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (ω : ι → Bool) :
    Measurable fun y : (ι → G) × (ι → G) ↦ ∑ i, select ω y.1 y.2 i := by
  fun_prop

/-! ### Products over the cube of functions composed with measure-preserving maps -/

/-- The $`2^k` reciprocal exponents $`(2^k)^{-1}`, one for each vertex of the cube of dimension
$`k = |\iota|`, sum to $`1`. -/
private theorem sum_inv_two_pow_card [DecidableEq ι] {k : ℕ} (hk : Fintype.card ι = k) :
    ∑ _ω : ι → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ = 1 := by
  simp [hk, ENNReal.mul_inv_cancel]

variable [DecidableEq ι] {k : ℕ} {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {P : Measure Ω} {Q : Measure Y}

/-- *Integrability of products over the cube.* If every $`v \omega : \Omega \to Y` carries {lean}`P`
to {lean}`Q` and every $`F \omega` lies in $`L^{2^k}(Q)`, then
{lean}`fun x ↦ ∏ ω, conjPow ω (F ω (v ω x))` is {lean}`P`-integrable. -/
theorem integrable_prod_conjPow_comp (hk : Fintype.card ι = k) {v : (ι → Bool) → Ω → Y}
    (hv : ∀ ω, MeasurePreserving (v ω) P Q) {F : (ι → Bool) → Y → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) Q) :
    Integrable (fun x ↦ ∏ ω, conjPow ω (F ω (v ω x))) P := by
  refine integrable_fun_prod_of_memLp (fun ω _ ↦ ?_) (sum_inv_two_pow_card hk)
  have h := (hF ω).comp_measurePreserving (hv ω)
  exact h.congr_norm ((continuous_conjPow ω).comp_aestronglyMeasurable h.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ (norm_conjPow ω _).symm)

/-- *Hölder's inequality for products over the cube.* If every $`v \omega : \Omega \to Y` carries
{lean}`P` to {lean}`Q` and every $`F \omega` lies in $`L^{2^k}(Q)`, then the integral of the norm of
{lean}`fun x ↦ ∏ ω, conjPow ω (F ω (v ω x))` is at most $`\prod_{\omega} \|F \omega\|_{L^{2^k}(Q)}`.
-/
theorem integral_norm_prod_conjPow_comp_le (hk : Fintype.card ι = k) {v : (ι → Bool) → Ω → Y}
    (hv : ∀ ω, MeasurePreserving (v ω) P Q) {F : (ι → Bool) → Y → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) Q) :
    ∫ x, ‖∏ ω, conjPow ω (F ω (v ω x))‖ ∂P ≤
      ∏ ω, (eLpNorm (F ω) (2 ^ k) Q).toReal := by
  simp_rw [norm_prod, norm_conjPow]
  refine (integral_prod_norm_le_prod_eLpNorm (f := fun ω x ↦ F ω (v ω x))
    (fun ω _ ↦ (hF ω).comp_measurePreserving (hv ω)) (sum_inv_two_pow_card hk)).trans_eq ?_
  exact Finset.prod_congr rfl fun ω _ ↦ by
    rw [← Function.comp_def, eLpNorm_comp_measurePreserving (hF ω).aestronglyMeasurable (hv ω)]

/-! ### The cubes of Gowers norms and directional box norms -/

section AddComp

variable {G : Type*} [AddMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G}
  [SFinite μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure P] {g : (ι → Bool) → Ω → G}

/-- For a right-invariant measure {lean}`μ`, a probability measure {lean}`P` and measurable maps
$`g \omega : \Omega \to G`, the product
$`\prod_{\omega} \operatorname{conjPow}(\omega, f \omega(x + g \omega(z)))` is integrable against
$`\mu \otimes P` when every $`f \omega` lies in $`L^{2^k}(\mu)`. -/
theorem integrable_prod_conjPow_add_comp (hk : Fintype.card ι = k)
    (hg : ∀ ω, Measurable (g ω)) {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    Integrable (fun z : G × Ω ↦ ∏ ω, conjPow ω (f ω (z.1 + g ω z.2))) (μ.prod P) :=
  integrable_prod_conjPow_comp hk (fun ω ↦ measurePreserving_add_comp μ P (hg ω)) hf

/-- For a right-invariant measure {lean}`μ`, a probability measure {lean}`P` and measurable maps
$`g \omega : \Omega \to G`, the integral against $`\mu \otimes P` of the norm of
$`\prod_{\omega} \operatorname{conjPow}(\omega, f \omega(x + g \omega(z)))` is at most
$`\prod_{\omega} \|f \omega\|_{L^{2^k}(\mu)}`. -/
theorem integral_norm_prod_conjPow_add_comp_le (hk : Fintype.card ι = k)
    (hg : ∀ ω, Measurable (g ω))
    {f : (ι → Bool) → G → ℂ} (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    ∫ z : G × Ω, ‖∏ ω, conjPow ω (f ω (z.1 + g ω z.2))‖ ∂(μ.prod P) ≤
      ∏ ω, (eLpNorm (f ω) (2 ^ k) μ).toReal :=
  integral_norm_prod_conjPow_comp_le hk (fun ω ↦ measurePreserving_add_comp μ P (hg ω)) hf

end AddComp

section Shift

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G}
  [SFinite μ] [μ.IsAddRightInvariant] {P : Measure (ι → G)} [IsProbabilityMeasure P]

/-- *Integrability for the Gowers cube.* For a right-invariant measure {lean}`μ` and a probability
measure {lean}`P` on $`\iota \to G`, such as
{lean}`Measure.pi fun _ : ι ↦ μ` for a probability measure {lean}`μ`, the product
$`\prod_{\omega} \operatorname{conjPow}(\omega, f \omega(x + \omega \cdot h))` is integrable against
$`\mu \otimes P` when every $`f \omega` lies in $`L^{2^k}(\mu)`. -/
theorem integrable_prod_conjPow_add_shift (hk : Fintype.card ι = k) {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    Integrable (fun z : G × (ι → G) ↦ ∏ ω, conjPow ω (f ω (z.1 + shift ω z.2))) (μ.prod P) :=
  integrable_prod_conjPow_add_comp hk (fun ω ↦ measurable_shift ω) hf

/-- *Hölder's inequality for the Gowers cube.* For a right-invariant measure {lean}`μ` and a
probability measure {lean}`P` on $`\iota \to G`, the integral against $`\mu \otimes P` of the norm
of $`\prod_{\omega} \operatorname{conjPow}(\omega, f \omega(x + \omega \cdot h))` is at most
$`\prod_{\omega} \|f \omega\|_{L^{2^k}(\mu)}`. -/
theorem integral_norm_prod_conjPow_add_shift_le (hk : Fintype.card ι = k) {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    ∫ z : G × (ι → G), ‖∏ ω, conjPow ω (f ω (z.1 + shift ω z.2))‖ ∂(μ.prod P) ≤
      ∏ ω, (eLpNorm (f ω) (2 ^ k) μ).toReal :=
  integral_norm_prod_conjPow_add_comp_le hk (fun ω ↦ measurable_shift ω) hf

end Shift

section SumSelect

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure G}
  [SFinite μ] [μ.IsAddRightInvariant] {P : Measure ((ι → G) × (ι → G))} [IsProbabilityMeasure P]

/-- *Integrability for directional cubes.* For a right-invariant measure {lean}`μ` and a probability
measure {lean}`P` on pairs $`(y^0, y^1)` of points of $`\iota \to G`, such as the product of two
copies of {name (full := MeasureTheory.Measure.pi)}`Measure.pi` ν for directions $`\nu i`, the
product
$`\prod_{\omega} \operatorname{conjPow}(\omega, f \omega(x + \sum_{i} \operatorname{select}(\omega, y^0, y^1, i)))`
is integrable against $`\mu \otimes P` when every $`f \omega` lies in $`L^{2^k}(\mu)`. -/
theorem integrable_prod_conjPow_add_sum_select (hk : Fintype.card ι = k) {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    Integrable (fun z : G × ((ι → G) × (ι → G)) ↦
      ∏ ω, conjPow ω (f ω (z.1 + ∑ i, select ω z.2.1 z.2.2 i))) (μ.prod P) :=
  integrable_prod_conjPow_add_comp hk (P := P) (μ := μ) (fun ω ↦ measurable_sum_select ω) hf

/-- *Hölder's inequality for directional cubes.* For a right-invariant measure {lean}`μ` and a
probability measure {lean}`P` on pairs $`(y^0, y^1)` of points of $`\iota \to G`, the integral
against $`\mu \otimes P` of the norm of
$`\prod_{\omega} \operatorname{conjPow}(\omega, f \omega(x + \sum_{i} \operatorname{select}(\omega, y^0, y^1, i)))`
is at most $`\prod_{\omega} \|f \omega\|_{L^{2^k}(\mu)}`. -/
theorem integral_norm_prod_conjPow_add_sum_select_le (hk : Fintype.card ι = k)
    {f : (ι → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    ∫ z : G × ((ι → G) × (ι → G)),
        ‖∏ ω, conjPow ω (f ω (z.1 + ∑ i, select ω z.2.1 z.2.2 i))‖ ∂(μ.prod P) ≤
      ∏ ω, (eLpNorm (f ω) (2 ^ k) μ).toReal :=
  integral_norm_prod_conjPow_add_comp_le hk (P := P) (μ := μ) (fun ω ↦ measurable_sum_select ω) hf

end SumSelect

/-! ### The boxes of box norms -/

section Box

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- *Integrability for boxes.* For a finite product {lean}`Measure.pi μ` of probability measures,
the product
$`\prod_{\omega} \operatorname{conjPow}(\omega, F \omega(\operatorname{select}(\omega, x^0, x^1)))`
over the vertices of the box spanned by two independent samples $`x^0`, $`x^1` is integrable when
every $`F \omega` lies in $`L^{2^k}` of {lean}`Measure.pi μ`. -/
theorem integrable_prod_conjPow_select (hk : Fintype.card ι = k) {F : (ι → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ)) :
    Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
  integrable_prod_conjPow_comp hk (fun ω ↦ measurePreserving_select μ ω) hF

/-- *Hölder's inequality for boxes.* For a finite product {lean}`Measure.pi μ` of probability
measures, the integral of the norm of
$`\prod_{\omega} \operatorname{conjPow}(\omega, F \omega(\operatorname{select}(\omega, x^0, x^1)))`
over two independent samples $`x^0`, $`x^1` is at most $`\prod_{\omega} \|F \omega\|_{L^{2^k}}`, the
norms taken in $`L^{2^k}` of {lean}`Measure.pi μ`. -/
theorem integral_norm_prod_conjPow_select_le (hk : Fintype.card ι = k)
    {F : (ι → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ)) :
    ∫ x : (∀ i, X i) × (∀ i, X i), ‖∏ ω, conjPow ω (F ω (select ω x.1 x.2))‖
        ∂((Measure.pi μ).prod (Measure.pi μ)) ≤
      ∏ ω, (eLpNorm (F ω) (2 ^ k) (Measure.pi μ)).toReal :=
  integral_norm_prod_conjPow_comp_le hk (fun ω ↦ measurePreserving_select μ ω) hF

end Box

end TauCeti.DiscreteCube
