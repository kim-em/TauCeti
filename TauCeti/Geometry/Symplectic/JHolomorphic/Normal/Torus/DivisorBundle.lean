/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Pi
public import TauCeti.Analysis.Normed.Operator.Banach
public import TauCeti.Geometry.Symplectic.AlmostComplex.Pi
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Flat.Basic
import TauCeti.Analysis.Complex.QuasiPeriodic.CauchyRiemann
import TauCeti.Logic.Function.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The leading operator of the divisor bundle of a flat torus

Let $`C = \mathbb{C} / \Lambda` be a square-zero torus whose normal line $`N` carries a flat unitary
connection, so that in a periodic unitary frame its normal Cauchy–Riemann operator is
$`\bar\partial + c` with a constant $`c \in \mathbb{C}` (the flat-torus module). In Taubes's
construction of Seiberg–Witten solutions near the torus taken with multiplicity $`m`, the vortices
of degree $`m` in the fibres of $`N` are parametrized by the divisors of degree $`m` of the fibres,
and the coefficients of the monic polynomial with these roots identify the bundle of such divisors
with the _divisor bundle_ $`N \oplus N^2 \oplus \cdots \oplus N^m`: the $`j`-th coefficient is a
section of $`N^j`. In the frame $`e^j` of $`N^j` induced by the frame $`e` of $`N`, the
Cauchy–Riemann operator of the flat line $`N^j` is $`\bar\partial + j c`. That identification of
divisors with coefficients is the motivation and is not constructed here; this file treats the
operator. The _leading operator_ of the divisor bundle is their direct sum

$$`\bigoplus_{j=1}^m (\bar\partial + j c) : \bigoplus_{j=1}^m W^{1,p}(C, \mathbb{C}) \to \bigoplus_{j=1}^m L^p(C, \Lambda^{0,1})`

({forward}`TauCeti.torusDivisorOperator`), indexed by $`j - 1 \in \operatorname{Fin}(m)`. Its
inverse on square-integrable sections in lattice coordinates is
{name (scope := "TauCeti.Analysis.Complex.Wirtinger.FlatTorus.DivisorBundle")}`TauCeti.divisorBundleCRInverse`.
Here the operator is realized on the Sobolev sections $`W^{1,p} \to L^p` of the torus, the scale on
which the normal operators of tori are Fredholm and their determinant lines are oriented
({name}`TauCeti.torusCanonicalDetLineOrientation`), and this file proves:

* it is Fredholm for $`1 < p < \infty` ({forward}`TauCeti.isFredholm_torusDivisorOperator`), and
  complex linear for multiplication by $`i` in every summand
  ({forward}`TauCeti.isComplexLinearMap_torusDivisorOperator`), so its determinant line carries its
  complex orientation;
* it is bijective exactly when every power $`N^j`, $`1 \le j \le m`, has nontrivial holonomy
  ({forward}`TauCeti.bijective_torusDivisorOperator_iff`);
* if the holonomy of $`N` is irrational,
  $`\operatorname{Im}(c \overline{\omega_0}) / \pi \notin \mathbb{Q}` for a period $`\omega_0`,
  Taubes's normalization of the reference structure near a square-zero torus, it is bijective on
  $`C` and on every finite covering torus, for every multiplicity $`m`
  ({forward}`TauCeti.bijective_torusDivisorOperator_of_irrational`): every power $`N^j`, $`j \ge 1`,
  is a flat line of nontrivial holonomy, also on the covers
  ({name}`TauCeti.bijective_torusCauchyRiemannSobolevL_of_irrational`);
* its inverse, the _leading complex inverse_ of the divisor bundle, is a bounded operator
  ({forward}`TauCeti.isInvertible_torusDivisorOperator_of_irrational`), by the open mapping theorem;
* its determinant sign for the complex orientation is $`1`
  ({forward}`TauCeti.detLineSign_complexDetLineOrientation_torusDivisorOperator_of_irrational`): the
  complex orientation of a bijective complex-linear operator is the orientation given by
  bijectivity.

## Main definitions

* {forward}`TauCeti.torusDivisorOperator`: the leading operator
  $`\bigoplus_{j=1}^m (\bar\partial + j c)` of the divisor bundle.

## Main results

* {forward}`TauCeti.isFredholm_torusDivisorOperator`,
  {forward}`TauCeti.isComplexLinearMap_torusDivisorOperator`: the leading operator is a
  complex-linear Fredholm operator.
* {forward}`TauCeti.bijective_torusDivisorOperator_iff`: it is bijective exactly when every power of
  the flat line has nontrivial holonomy.
* {forward}`TauCeti.bijective_torusDivisorOperator_of_irrational`,
  {forward}`TauCeti.isInvertible_torusDivisorOperator_of_irrational`: for irrational holonomy it is
  bijective, with bounded inverse, on every finite cover.
* {forward}`TauCeti.detLineSign_complexDetLineOrientation_torusDivisorOperator_of_irrational`: its
  determinant sign is $`1`.

## References

* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. *52* (1999),
  453–609.
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal ComplexConjugate

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) (c : ℂ) (m : ℕ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The *leading operator of the divisor bundle* $`N \oplus N^2 \oplus \cdots \oplus N^m` of a flat
line $`N` over the torus $`\mathbb{C} / \Lambda` with normal operator $`\bar\partial + c`: the
direct sum of the realizations
$`W^{1,p}(\mathbb{C} / \Lambda, \mathbb{C}) \to L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` of the
Cauchy–Riemann operators $`\bar\partial + j c` of the powers $`N^j`, $`1 \le j \le m`, the summand
$`N^j` indexed by $`j - 1 \in \operatorname{Fin}(m)`. -/
def torusDivisorOperator :
    (Fin m → SobolevSection A volume p 1) →L[ℝ] (Fin m → zeroOneSobolevSections A volume p 0) :=
  ContinuousLinearMap.piMap fun j : Fin m ↦
    torusCauchyRiemannSobolevL A (ν := fun _ ↦ ((j : ℕ) + 1 : ℂ) * c) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p

/-- The summand of index $`j - 1` of the leading operator of the divisor bundle is the realization
of $`\bar\partial + j c`. -/
@[simp]
theorem torusDivisorOperator_apply (σ : Fin m → SobolevSection A volume p 1) (j : Fin m) :
    torusDivisorOperator A c m p σ j =
      torusCauchyRiemannSobolevL A (ν := fun _ ↦ ((j : ℕ) + 1 : ℂ) * c) (μ := fun _ ↦ 0)
        contMDiff_const contMDiff_const p (σ j) :=
  (rfl)

/-- *The leading operator of the divisor bundle is Fredholm* on $`W^{1,p}`, $`1 < p < \infty`, as a
finite direct sum of the Fredholm realizations of Cauchy–Riemann operators. -/
theorem isFredholm_torusDivisorOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusDivisorOperator A c m p).IsFredholm :=
  (ContinuousLinearMap.isFredholm_piMap_iff _).2 fun _ ↦
    isFredholm_torusCauchyRiemannSobolevL A _ _ p hp hp_top

/-- *The leading operator of the divisor bundle is complex linear* for multiplication by $`i` in
every summand, the coordinatewise almost complex structures on the Sobolev sections and on the
Sobolev $`(0,1)`-forms ({name}`TauCeti.AlmostComplexStructure.pi`). -/
theorem isComplexLinearMap_torusDivisorOperator :
    IsComplexLinearMap
      (AlmostComplexStructure.pi fun _ : Fin m ↦ SobolevSection.almostComplexStructure A volume p 1)
      (AlmostComplexStructure.pi fun _ : Fin m ↦
        zeroOneSobolevSections.almostComplexStructure A volume p 0)
      (torusDivisorOperator A c m p :
        (Fin m → SobolevSection A volume p 1) →ₗ[ℝ] Fin m → zeroOneSobolevSections A volume p 0) :=
  AlmostComplexStructure.isComplexLinearMap_piMap fun _ ↦
    isComplexLinearMap_torusCauchyRiemannSobolevL A _ p

variable [IsZLattice ℝ Λ.toIntSubmodule] {L : AddSubgroup ℂ} {c} {ω₀ : ℂ}

/-- *Invertibility of the leading operator of the divisor bundle.* For a full lattice {lean}`Λ` and
$`1 < p < \infty`, the realization of $`\bigoplus_{j=1}^m (\bar\partial + j c)` on
$`\mathbb{C} / \Lambda` is bijective exactly when every power $`N^j`, $`1 \le j \le m`, of the flat
line has nontrivial holonomy: $`\operatorname{Im}(j c \overline{\gamma})` is not an integer multiple
of $`\pi` for some $`\gamma \in \Lambda`, as for a single power
({name}`TauCeti.bijective_torusCauchyRiemannSobolevL_const_iff`). -/
theorem bijective_torusDivisorOperator_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    Function.Bijective (torusDivisorOperator A c m p) ↔
      ∀ j : Fin m, ∃ γ ∈ Λ, ∀ n : ℤ, (((j : ℕ) + 1 : ℂ) * c * conj γ).im ≠ n * Real.pi := by
  rw [torusDivisorOperator, ContinuousLinearMap.coe_piMap', Pi.map_bijective]
  exact forall_congr' fun _ ↦ bijective_torusCauchyRiemannSobolevL_const_iff A _ hp hp_top

/-- *The leading operator of the divisor bundle of a flat line of irrational holonomy is bijective*,
on every finite cover. Let $`\operatorname{Im}(c \overline{\omega_0}) / \pi` be irrational for a
period {lean}`ω₀` of a subgroup $`L \subseteq \mathbb{C}` in which the full lattice {lean}`Λ` has
finite index. Then for every {lean}`m` the realization of $`\bigoplus_{j=1}^m (\bar\partial + j c)`
on $`\mathbb{C} / \Lambda`, $`1 < p < \infty`, is bijective: every power $`N^j` of the flat line has
nontrivial holonomy on $`\mathbb{C} / \Lambda`. -/
theorem bijective_torusDivisorOperator_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / Real.pi)) (hidx : Λ.relIndex L ≠ 0) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Bijective (torusDivisorOperator A c m p) :=
  (bijective_torusDivisorOperator_iff A m hp hp_top).2 fun j ↦ by
    simpa using exists_mem_forall_im_mul_conj_ne_of_irrational (κ := 0) (j := (j : ℤ) + 1)
      hω₀L hω₀ hidx (by omega) fun _ _ ↦ ⟨0, by simp⟩

/-- *The leading complex inverse of the divisor bundle.* For irrational holonomy, the leading
operator $`\bigoplus_{j=1}^m (\bar\partial + j c)` of the divisor bundle on $`\mathbb{C} / \Lambda`,
$`1 < p < \infty`, is invertible as a bounded operator: its inverse
$`\bigoplus_{j=1}^m L^p(\mathbb{C} / \Lambda, \Lambda^{0,1}) \to \bigoplus_{j=1}^m W^{1,p}(\mathbb{C} / \Lambda, \mathbb{C})`
is bounded, by the open mapping theorem. -/
theorem isInvertible_torusDivisorOperator_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / Real.pi)) (hidx : Λ.relIndex L ≠ 0) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusDivisorOperator A c m p).IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_bijective.2
    (bijective_torusDivisorOperator_of_irrational A m hω₀L hω₀ hidx hp hp_top)

/-- *The leading operator of the divisor bundle has determinant sign $`1`.* For irrational holonomy,
the complex orientation of the determinant line of the complex-linear leading operator
$`\bigoplus_{j=1}^m (\bar\partial + j c)` on $`\mathbb{C} / \Lambda`, $`1 < p < \infty`, is the
orientation given by its bijectivity, on every finite cover and for every multiplicity {lean}`m`. -/
theorem detLineSign_complexDetLineOrientation_torusDivisorOperator_of_irrational (hω₀L : ω₀ ∈ L)
    (hω₀ : Irrational ((c * conj ω₀).im / Real.pi)) (hidx : Λ.relIndex L ≠ 0) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    haveI hF := isFredholm_torusDivisorOperator A c m hp hp_top
    haveI := hF.finite_ker
    haveI := hF.finite_coker
    (isComplexLinearMap_torusDivisorOperator A c m p).complexDetLineOrientation.detLineSign =
      1 := by
  have hF := isFredholm_torusDivisorOperator A c m hp hp_top
  have := hF.finite_ker
  have := hF.finite_coker
  exact (isComplexLinearMap_torusDivisorOperator A c m p)
    |>.detLineSign_complexDetLineOrientation_of_bijective
      (bijective_torusDivisorOperator_of_irrational A m hω₀L hω₀ hidx hp hp_top)

end TauCeti
