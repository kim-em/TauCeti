/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Basic
public import TauCeti.Analysis.PDE.Vortex.Reconstruction
public import TauCeti.Analysis.PDE.Vortex.Symmetry
public import TauCeti.Analysis.PDE.Vortex.Uniqueness
public import TauCeti.Analysis.Complex.ZeroMultiplicity
public import Mathlib.Data.Sym.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Topology.Sym.Basic
import TauCeti.Analysis.Complex.ContinuousLog.Rouche
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero divisor of a framed plane vortex

In the coordinates of {name}`TauCeti.Vortex.equation`, a field $`x = (b_1, b_2, p, q)` has section
$`\alpha = 2 (p + i q)` ({name}`TauCeti.Vortex.sectionValue`). Its degree-$`m` end framing is
$`\alpha(z) (z / |z|)^{-m} \to 1` at infinity; every continuous field of the affine space $`A_m^s`,
$`s > 1`, has it
({name (scope := "TauCeti.Analysis.PDE.Vortex.FieldSpace")}`TauCeti.Vortex.tendsto_sectionValue_mul_inv_pow`).

Under the holomorphicity rows $`\bar\partial_a \alpha = 0` with $`C^k` connection coefficients,
$`k \ge 1`, the section factors near every point as $`(w - z)^{n(z)} v(w)` with $`v` of class $`C^k`
at $`z` and nonzero there ({forward}`TauCeti.Vortex.exists_contDiffAt_section_eq_pow_mul`), so $`n`
is a zero multiplicity function of the section ({name}`TauCeti.IsZeroMultiplicity`). When $`\alpha`
is eventually nonzero near infinity (in particular when $`|\alpha|^2 \to 1`), the zeros are isolated
and bounded, hence form an effective divisor $`D`, a {lean}`Multiset ℂ`
({forward}`TauCeti.Vortex.exists_multiset_sectionValue_eq_pow_count_mul`,
{forward}`TauCeti.Vortex.exists_multiset_isZeroMultiplicity_sectionValue`,
{forward}`TauCeti.Vortex.exists_multiset_isZeroMultiplicity_sectionValue_of_tendsto`,
{forward}`TauCeti.Vortex.exists_multiset_isZeroMultiplicity_sectionValue_of_contDiff`). Under the
degree-$`m` end framing, the topological argument principle
{name}`TauCeti.finsum_eq_of_tendsto_mul_inv_pow` shows that the multiplicities add up to $`m`. Hence
the zeros of a framed degree-$`m` vortex section, counted with multiplicity, form an effective
divisor of degree $`m`, a point of $`\operatorname{Sym} \mathbb{C} m`
({forward}`TauCeti.Vortex.exists_sym_sectionValue_eq_pow_count_mul`). Only the holomorphicity rows
are used; the curvature equation is not needed. The divisor is determined by the section, since zero
multiplicities are unique ({name}`TauCeti.IsZeroMultiplicity.unique`).

The second part of the file proves how the divisor transforms, which is the action of the
symmetries of the vortex equations on $`\operatorname{Sym}^m \mathbb{C}`:

* translating a field by $`a`, that is pulling it back by $`z \mapsto z + a`, moves its divisor by
  $`-a` ({forward}`TauCeti.Vortex.isZeroMultiplicity_sectionValue_translateField`);
* rotating a field by $`u`, that is pulling it back by $`z \mapsto u z`, rotates its divisor by
  $`u^{-1}` ({forward}`TauCeti.Vortex.isZeroMultiplicity_sectionValue_rotateField`);
* dilating a field by $`t \ne 0`, that is pulling it back by $`z \mapsto t z`, divides its divisor
  by $`t` ({forward}`TauCeti.Vortex.isZeroMultiplicity_sectionValue_dilateField`);
* continuous gauge transformations, in particular the smooth framed gauges and the constant
  line-frame gauges, do not change the divisor
  ({forward}`TauCeti.Vortex.isZeroMultiplicity_sectionValue_gaugeTransform`).

The divisor also depends continuously on the field: if fields converge locally uniformly, the
divisors of their sections converge in $`\operatorname{Sym} \mathbb{C} m`
({forward}`TauCeti.Vortex.tendsto_of_tendstoLocallyUniformly`), by Hurwitz's theorem
{name}`TauCeti.IsZeroMultiplicity.tendsto_of_tendstoLocallyUniformly`. Since $`H^s(\mathbb{C})`,
$`s > 1`, embeds continuously in the bounded continuous functions, convergence in the affine field
space $`A_m^s` is stronger than locally uniform convergence. The topology of $`A_m^s` on its
continuous fields, and the resulting continuity of the divisor
({name (scope := "TauCeti.Analysis.PDE.Vortex.FramedGauge.FieldTopology")}`TauCeti.Vortex.SobolevFieldSpace.tendsto_of_tendsto`),
are in {module -checked}`TauCeti.Analysis.PDE.Vortex.FramedGauge.FieldTopology`.

Conversely, by Taubes's uniqueness theorem
({name}`TauCeti.Vortex.existsUnique_framedGaugeGroup_smul_eq`), two smooth framed vortices with a
common end framing are related by a framed gauge exactly when their divisors are equal
({forward}`TauCeti.Vortex.exists_framedGaugeGroup_smul_eq_iff`): the divisor is a complete invariant
of the framed gauge orbit. In the other direction, the field reconstructed from
$`\prod_{a \in D} (w - a)` and a continuous amplitude has divisor $`D`
({forward}`TauCeti.Vortex.isZeroMultiplicity_sectionValue_amplitudeField_prod_sub`). Existence of a
vortex for a given divisor is not proved here.

The identification of the framing degree with the flux $`(2\pi)^{-1} \int i F_a` (Jaffe–Taubes,
Chapter III) is
{name (scope := "TauCeti.Analysis.PDE.Vortex.Flux.Basic")}`TauCeti.Vortex.integral_curvature_eq_of_tendsto_sectionValue_mul_inv_pow`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Birkhäuser, 1980, Chapter III.
* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public noncomputable section

open Complex Filter Topology
open scoped ContDiff

namespace TauCeti.Vortex

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)} {k : ℕ∞} (hn : 1 ≤ k)
  (hb₁ : ContDiff ℝ k (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ k (fun w ↦ x w 1))
  (hp : Differentiable ℝ (fun w ↦ x w 2)) (hq : Differentiable ℝ (fun w ↦ x w 3))
  (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)

include hn hb₁ hb₂ hp hq hhol

/-- Local $`C^k` factorization and zero-multiplicity count of a section nonvanishing near infinity.
-/
private theorem exists_multiset_isZeroMultiplicity_and_eq_pow_count_mul
    (htail : ∀ᶠ w in cocompact ℂ, sectionValue x w ≠ 0) :
    ∃ D : Multiset ℂ, IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) ∧
      ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ k v z ∧ v z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ D.count z * v w := by
  choose n v hvc hv₀ hvf using
    exists_contDiffAt_sectionValue_eq_pow_mul hn hb₁ hb₂ hp hq hhol htail.exists
  have hmult : IsZeroMultiplicity (sectionValue x) n :=
    isZeroMultiplicity_iff.2 fun z ↦ ⟨v z, (hvc z).continuousAt, hv₀ z, hvf z⟩
  obtain ⟨D, rfl⟩ := hmult.exists_eq_count htail
  exact ⟨D, hmult, fun z ↦ ⟨v z, hvc z, hv₀ z, hvf z⟩⟩

/-- *The zero divisor of a vortex section nonvanishing near infinity.* If the section of a field
with $`C^k` connection coefficients, $`k \ge 1`, satisfying the holomorphicity rows is eventually
nonzero near infinity, then there is an effective divisor $`D`, a {lean}`Multiset ℂ` whose
multiplicity at each $`z` is the exponent of a local factorization $`\alpha(w) = (w - z)^D(z) v(w)`,
with $`v` of class $`C^k` at $`z` and nonzero there. -/
theorem exists_multiset_sectionValue_eq_pow_count_mul
    (htail : ∀ᶠ w in cocompact ℂ, sectionValue x w ≠ 0) :
    ∃ D : Multiset ℂ, ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ k v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ D.count z * v w :=
  let ⟨D, _, hD⟩ :=
    exists_multiset_isZeroMultiplicity_and_eq_pow_count_mul hn hb₁ hb₂ hp hq hhol htail
  ⟨D, hD⟩

omit hn hb₁ hb₂ hp hq hhol in
/-- The zero multiplicities of a field with $`C^1` connection coefficients satisfying the
holomorphicity rows and nonvanishing near infinity are the counts of an effective divisor $`D`, a
{lean}`Multiset ℂ`: the form of {name}`exists_multiset_sectionValue_eq_pow_count_mul` used by
{name}`TauCeti.IsZeroMultiplicity`. -/
theorem exists_multiset_isZeroMultiplicity_sectionValue
    (hb₁ : ContDiff ℝ 1 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 1 (fun w ↦ x w 1))
    (hp : Differentiable ℝ (fun w ↦ x w 2)) (hq : Differentiable ℝ (fun w ↦ x w 3))
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (htail : ∀ᶠ w in cocompact ℂ, sectionValue x w ≠ 0) :
    ∃ D : Multiset ℂ, IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z :=
  let ⟨D, hmult, _⟩ :=
    exists_multiset_isZeroMultiplicity_and_eq_pow_count_mul le_rfl hb₁ hb₂ hp hq hhol htail
  ⟨D, hmult⟩

omit hn hb₁ hb₂ hp hq hhol in
/-- The zero multiplicities of a field with $`C^1` connection coefficients and differentiable
section satisfying the holomorphicity rows with $`|\alpha|^2 \to 1` at infinity are the counts of an
effective divisor $`D`, a {lean}`Multiset ℂ`. -/
theorem exists_multiset_isZeroMultiplicity_sectionValue_of_tendsto
    (hb₁ : ContDiff ℝ 1 (fun w ↦ x w 0)) (hb₂ : ContDiff ℝ 1 (fun w ↦ x w 1))
    (hp : Differentiable ℝ (fun w ↦ x w 2)) (hq : Differentiable ℝ (fun w ↦ x w 3))
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ D : Multiset ℂ, IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z := by
  refine exists_multiset_isZeroMultiplicity_sectionValue hb₁ hb₂ hp hq hhol ?_
  filter_upwards [hlim.eventually (lt_mem_nhds zero_lt_one)] with w hw hz
  rw [sectionValue_eq_zero_iff] at hz
  simp [hz] at hw

omit hn hb₁ hb₂ hp hq hhol in
/-- The zero multiplicities of a $`C^1` field satisfying the holomorphicity rows with
$`|\alpha|^2 \to 1` at infinity are the counts of an effective divisor $`D`, a {lean}`Multiset ℂ`:
the form of {name}`exists_multiset_isZeroMultiplicity_sectionValue_of_tendsto` with one regularity
hypothesis on the whole field. -/
theorem exists_multiset_isZeroMultiplicity_sectionValue_of_contDiff (hx : ContDiff ℝ 1 x)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ D : Multiset ℂ, IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z := by
  have hi (i : Fin 4) : ContDiff ℝ 1 fun w ↦ x w i := contDiff_euclidean.1 hx i
  exact exists_multiset_isZeroMultiplicity_sectionValue_of_tendsto (hi 0) (hi 1)
    ((hi 2).differentiable one_ne_zero) ((hi 3).differentiable one_ne_zero) hhol hlim

/-- *The zero divisor of a framed degree-{lean}`m` vortex lies in {lean}`Sym ℂ m`.* If the section
of a field with $`C^k` connection coefficients, $`k \ge 1`, satisfying the holomorphicity rows has
the end framing $`\alpha(z) (z / |z|)^{-m} \to 1`, then there is an effective divisor $`D` of degree
{lean}`m` whose multiplicity at each $`z` is the exponent of a local factorization
$`\alpha(w) = (w - z)^D(z) v(w)`, with $`v` of class $`C^k` at $`z` and nonzero there. -/
theorem exists_sym_sectionValue_eq_pow_count_mul {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    ∃ D : Sym ℂ m, ∀ z, ∃ v : ℂ → ℂ, ContDiffAt ℝ k v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, sectionValue x w = (w - z) ^ Multiset.count z (D : Multiset ℂ) * v w := by
  have htail : ∀ᶠ w in cocompact ℂ, sectionValue x w ≠ 0 := by
    filter_upwards [hframe.eventually_ne one_ne_zero] with w hw h0
    exact hw (by simp [h0])
  obtain ⟨D, hmult, hD⟩ :=
    exists_multiset_isZeroMultiplicity_and_eq_pow_count_mul hn hb₁ hb₂ hp hq hhol htail
  exact ⟨⟨D, hmult.card_eq_of_tendsto_mul_inv_pow hframe⟩, hD⟩

/-- The zero multiplicities of a framed degree-{lean}`m` field satisfying the holomorphicity rows
are the counts of an effective divisor of degree {lean}`m`: the form of
{name}`exists_sym_sectionValue_eq_pow_count_mul` used by {name}`TauCeti.IsZeroMultiplicity`. -/
theorem exists_sym_isZeroMultiplicity_sectionValue {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    ∃ D : Sym ℂ m, IsZeroMultiplicity (sectionValue x) fun z ↦ (D : Multiset ℂ).count z := by
  obtain ⟨D, hD⟩ := exists_sym_sectionValue_eq_pow_count_mul hn hb₁ hb₂ hp hq hhol hframe
  exact ⟨D, isZeroMultiplicity_iff.2 fun z ↦
    let ⟨v, hv, hv₀, hfac⟩ := hD z
    ⟨v, hv.continuousAt, hv₀, hfac⟩⟩

omit hn hb₁ hb₂ hp hq hhol

/-! ### The divisor under translations, rotations, dilations and gauge transformations -/

section Laws

variable {y : ℂ → EuclideanSpace ℝ (Fin 4)} {D D' : Multiset ℂ}

/-- *Translation law for the divisor.* Translating a field by {lean}`a`, that is pulling it back by
$`z \mapsto z + a`, moves its zero divisor {lean}`D` to $`D - a`. -/
theorem isZeroMultiplicity_sectionValue_translateField
    (h : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z) (a : ℂ) :
    IsZeroMultiplicity (sectionValue (translateField a x)) fun z ↦ (D.map (· - a)).count z := by
  convert h.comp_mul_add one_ne_zero a using 1
  · funext w
    rw [sectionValue_translateField, one_mul]
  · funext z
    rw [one_mul, ← Multiset.count_map_eq_count' (· - a) D (sub_left_injective (b := a)) (z + a),
      add_sub_cancel_right]

/-- *Rotation law for the divisor.* Rotating a field by {lean}`u`, that is pulling it back by
$`z \mapsto u z`, rotates its zero divisor {lean}`D` to $`u^{-1} D`. -/
theorem isZeroMultiplicity_sectionValue_rotateField
    (h : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z) (u : Circle) :
    IsZeroMultiplicity (sectionValue (rotateField u x))
      fun z ↦ (D.map ((u : ℂ)⁻¹ * ·)).count z := by
  convert h.comp_const_mul (Circle.coe_ne_zero u) using 1
  exact funext (sectionValue_rotateField u x)

/-- *Dilation law for the divisor.* Pulling a field back by $`z \mapsto t \cdot z`, $`t \ne 0`,
divides its zero divisor {lean}`D` by {lean}`t`. -/
theorem isZeroMultiplicity_sectionValue_dilateField
    (h : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z) {t : ℝ}
    (ht : t ≠ 0) :
    IsZeroMultiplicity (sectionValue (dilateField t x))
      fun z ↦ (D.map ((t : ℂ)⁻¹ * ·)).count z := by
  convert h.comp_const_mul (Complex.ofReal_ne_zero.2 ht) using 1
  exact funext fun w ↦ by rw [sectionValue_dilateField, Complex.real_smul]

/-- *Gauge invariance of the divisor.* A continuous gauge transformation multiplies the
section by a function without zeros, so it does not change the zero multiplicities. This applies
to the smooth framed gauges and to the constant line-frame gauges. -/
theorem isZeroMultiplicity_sectionValue_gaugeTransform {n : ℂ → ℕ} {u : ℂ → Circle}
    (hu : Continuous fun z ↦ (u z : ℂ)) (h : IsZeroMultiplicity (sectionValue x) n) :
    IsZeroMultiplicity (sectionValue (gaugeTransform u x)) n := by
  rw [show sectionValue (gaugeTransform u x) = fun w ↦ (u w : ℂ) * sectionValue x w from
    funext (sectionValue_gaugeTransform u x)]
  exact h.mul_left_of_continuous hu fun z ↦ Circle.coe_ne_zero (u z)

/-- Smooth framed gauges do not change the zero multiplicities. -/
theorem isZeroMultiplicity_sectionValue_framedGaugeGroup_smul {n : ℂ → ℕ}
    (h : IsZeroMultiplicity (sectionValue x) n) (u : framedGaugeGroup) :
    IsZeroMultiplicity (sectionValue (u • x)) n :=
  isZeroMultiplicity_sectionValue_gaugeTransform
    ((mem_framedGaugeGroup _).1 u.property).1.continuous h

/-- *The divisor is a complete invariant of the framed gauge orbit.* Two smooth vortices {lean}`x`
and {lean}`y` with the same end framing $`\alpha(z) \cdot \operatorname{phase}(z) \to 1`, where
$`|\operatorname{phase}| \to 1` at infinity, and with zero divisors {lean}`D` and {lean}`D'`, are
related by a smooth framed gauge exactly when $`D = D'`. -/
theorem exists_framedGaugeGroup_smul_eq_iff (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hxsol : ∀ z, equation x z = 0) (hysol : ∀ z, equation y z = 0) {phase : ℂ → ℂ}
    (hphase : Tendsto (fun z ↦ ‖phase z‖) (cocompact ℂ) (𝓝 1))
    (hxfr : Tendsto (fun z ↦ sectionValue x z * phase z) (cocompact ℂ) (𝓝 1))
    (hyfr : Tendsto (fun z ↦ sectionValue y z * phase z) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z)
    (hD' : IsZeroMultiplicity (sectionValue y) fun z ↦ D'.count z) :
    (∃ u : framedGaugeGroup, u • y = x) ↔ D = D' := by
  refine ⟨fun ⟨u, hu⟩ ↦ Multiset.ext.2 fun z ↦ ?_, fun hDD' ↦ ?_⟩
  · have h := isZeroMultiplicity_sectionValue_framedGaugeGroup_smul hD' u
    rw [hu] at h
    exact congrFun (hD.unique h) z
  · subst hDD'
    exact (existsUnique_framedGaugeGroup_smul_eq hx hy hxsol hysol hphase hxfr hyfr
      (isZeroMultiplicity_iff.1 hD) (isZeroMultiplicity_iff.1 hD')).exists

/-- A reconstructed field with a continuous amplitude {lean}`u` has the zero multiplicities of the
function {lean}`f` it is built from, since its section is $`\exp(u) f`. -/
theorem isZeroMultiplicity_sectionValue_amplitudeField {u : ℂ → ℝ} (hu : Continuous u)
    {f : ℂ → ℂ} {n : ℂ → ℕ} (h : IsZeroMultiplicity f n) :
    IsZeroMultiplicity (sectionValue (amplitudeField u f)) n := by
  rw [show sectionValue (amplitudeField u f) = fun w ↦ (Real.exp (u w) : ℂ) * f w from
    funext (sectionValue_amplitudeField u f)]
  exact h.mul_left_of_continuous (by fun_prop) fun z ↦ by simp

/-- *The divisor of a reconstructed field.* The field reconstructed from $`\prod_{a \in D} (w - a)`
and a continuous amplitude has zero divisor {lean}`D`. -/
theorem isZeroMultiplicity_sectionValue_amplitudeField_prod_sub {u : ℂ → ℝ} (hu : Continuous u)
    (D : Multiset ℂ) :
    IsZeroMultiplicity (sectionValue (amplitudeField u fun w ↦ (D.map fun a ↦ w - a).prod))
      fun z ↦ D.count z :=
  isZeroMultiplicity_sectionValue_amplitudeField hu (isZeroMultiplicity_prod_sub D)

end Laws

/-! ### Continuity of the divisor -/

/-- *Continuity of the divisor.* If fields $`y(i)` converge locally uniformly to {lean}`x`, and the
zero multiplicities of their sections are the counts of $`E(i)` and of {lean}`D` in {lean}`Sym ℂ m`,
then $`E i \to D` in {lean}`Sym ℂ m`. -/
theorem tendsto_of_tendstoLocallyUniformly {m : ℕ} {ι : Type*} {l : Filter ι}
    {y : ι → ℂ → EuclideanSpace ℝ (Fin 4)} {D : Sym ℂ m} {E : ι → Sym ℂ m}
    (hx : IsZeroMultiplicity (sectionValue x) fun z ↦ (D : Multiset ℂ).count z)
    (hy : ∀ᶠ i in l, IsZeroMultiplicity (sectionValue (y i)) fun z ↦ (E i : Multiset ℂ).count z)
    (hxy : TendstoLocallyUniformly y x l) : Tendsto E l (𝓝 D) := by
  -- the section is the value at the point of a `2`-Lipschitz function of the field
  set Φ : EuclideanSpace ℝ (Fin 4) → ℂ := fun v ↦ 2 * ((v 2 : ℂ) + (v 3 : ℂ) * I)
  have hΦ (u : ℂ → EuclideanSpace ℝ (Fin 4)) : Φ ∘ u = sectionValue u :=
    funext fun z ↦ (sectionValue_apply u z).symm
  have hlip : LipschitzWith 2 Φ := LipschitzWith.of_dist_le_mul fun v w ↦ by
    have h := norm_sectionValue_le ((fun _ ↦ v) - fun _ ↦ w) 0
    rw [sectionValue_sub, ← congrFun (hΦ _) 0, ← congrFun (hΦ _) 0] at h
    simpa [dist_eq_norm] using h
  have hsec := hlip.uniformContinuous.comp_tendstoLocallyUniformly hxy
  simp only [hΦ] at hsec
  exact hx.tendsto_of_tendstoLocallyUniformly hy hsec

end TauCeti.Vortex
