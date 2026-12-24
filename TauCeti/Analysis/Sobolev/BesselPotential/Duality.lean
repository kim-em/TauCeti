/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexOrder
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.ReciprocalWeight
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.BochnerDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.LpDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.SeparableDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The density pairing of the Bessel-potential spaces $`H^{s,p}` and $`H^{-s,q}`

Let $`E` be a finite-dimensional real inner product space, $`1 / p + 1 / q = 1`, and let
$`B : F \times G \to K` be a continuous bilinear map, for instance the evaluation pairing of a fiber
$`F` with its dual. Writing $`J^s = \mathcal{F}^- (\langle\xi\rangle^s \mathcal{F} \cdot)` for the
Bessel potential, an element $`u` of Mathlib's Bessel-potential space $`H^{s,p}(E, F)` is a tempered
distribution with $`J^s u \in L^p`, and $`J^s u` is its $`L^p` part
{name}`BesselPotentialSpace.toLp` of $`u`. The *density pairing*

$`\langle u, w\rangle = \int B((J^s u)(x), (J^{-s} w)(x))\, dx`, $`u \in H^{s,p}(E, F)`,
$`w \in H^{-s,q}(E, G)`,

pairs the $`L^p` and $`L^q` parts by Hölder's inequality, with reciprocal Fourier weights
$`\langle\xi\rangle^s` and $`\langle\xi\rangle^{-s}`. It is the continuous extension of
$`\int B(\varphi(x), \psi(x))\, dx` from Schwartz functions: the transpose of a Fourier multiplier
for the bilinear pairing has the reflected symbol
({name}`SchwartzMap.integral_bilin_fourierMultiplierCLM_eq`), the Bessel potentials have the even
symbol $`\langle\xi\rangle^s`, so they are symmetric, and $`J^s` and $`J^{-s}` cancel. For scalar
test functions it is the distributional action $`u \psi` of $`u`.

For $`1 \le p < \infty` and a complex Banach space $`F` whose dual has the Radon–Nikodým property
with respect to Lebesgue measure, the pairing of $`H^{s,p}(E, F)` with $`H^{-s,q}(E, F^\star)`,
$`F^\star` the strong dual {name}`StrongDual` of $`F` over $`\mathbb{C}`, identifies
$`H^{-s,q}(E, F^\star)` isometrically with the continuous dual of $`H^{s,p}(E, F)`. This is the
duality between positive and negative order Sobolev spaces used to extend operators to distributions
by transposition. The pairing is bilinear, not sesquilinear: no complex conjugation is involved, and
the identification is complex-linear. The Bessel potentials $`J^s : H^{s,p} \to L^p` and
$`J^{-s} : H^{-s,q} \to L^q` are isometric isomorphisms, which reduce the statement to the duality
$`L^q(E, F^\star) \simeq (L^p(E, F))^\star` of Lebesgue–Bochner spaces with Banach values: the
Bochner integral pairing is isometric ({name}`TauCeti.norm_bochnerDualMap`) and onto
({name}`TauCeti.HasRNPWith.bochnerDualMap_surjective`). Without the Radon–Nikodým assumption,
{forward}`BesselPotentialSpace.toDualₗᵢ` is still an isometric embedding; for $`1 \le p < \infty`,
its surjectivity is equivalent to that property.

The sesquilinear counterpart is the $`L^2` inner product: for Schwartz functions $`a` and $`b` with
values in a complex Hilbert space, the inner product of the $`L^2` parts of $`a \in H^{-r}` and
$`b \in H^r` is $`\int \langle a, b\rangle`, so
$`|\int \langle a, b\rangle| \le \|a\|_{H^{-r}} \|b\|_{H^r}`.

## Main declarations

* {forward}`ContinuousLinearMap.besselPotentialPairing` applied to $`B`, $`s`, $`p` and $`q`: the
  density pairing $`H^{s,p}(E, F) \times H^{-s,q}(E, G) \to K` induced by $`B`, as a continuous
  bilinear map.
* {forward}`ContinuousLinearMap.besselPotentialPairing_apply`: its integral formula.
* {forward}`ContinuousLinearMap.norm_besselPotentialPairing_le`:
  $`\|\langle u, w\rangle\| \le \|B\| \|u\| \|w\|`.
* {forward}`ContinuousLinearMap.besselPotentialPairing_toBesselPotentialSpaceCLM`: on Schwartz
  functions the pairing is $`\int B(\varphi(x), \psi(x))\, dx`, and
  {forward}`ContinuousLinearMap.eq_besselPotentialPairing_of_forall`: for $`p, q < \infty` it is the
  only continuous bilinear map with this property.
* {forward}`BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing`: the distribution $`u`
  acts on a scalar Schwartz function $`\psi` by $`u \psi = \langle u, \psi\rangle`, and
  {forward}`BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing_left` is the same with
  $`\psi` in the first slot.
* {forward}`BesselPotentialSpace.norm_toDistr_apply_le`: hence
  $`\|u \psi\| \le \|u\|_{H^{s,p}} \|\psi\|_{H^{-s,q}}`.
* {forward}`BesselPotentialSpace.toDualₗᵢ`: the isometric embedding induced by the density pairing,
  with {forward}`BesselPotentialSpace.norm_le_of_forall_toDualₗᵢ_le` showing that the pairing is
  norming without a Radon–Nikodým assumption, and
  {forward}`BesselPotentialSpace.toDualₗᵢ_surjective_iff` characterizing when it represents every
  functional for $`1 \le p < \infty`.
* {forward}`BesselPotentialSpace.dualEquiv`: the isometric isomorphism
  $`H^{-s,q}(E, F^\star) \simeq (H^{s,p}(E, F))^\star` (a complex-linear isometric equivalence)
  given by the density pairing when the dual fibre has the Radon–Nikodým property and
  $`1 \le p < \infty`, with {forward}`BesselPotentialSpace.dualEquiv_apply_eq_integral` and its
  Schwartz-function form {forward}`BesselPotentialSpace.dualEquiv_toBesselPotentialSpaceCLM`.
* {forward}`TemperedDistribution.memSobolev_neg_of_norm_le`: a scalar tempered distribution $`u`
  with $`\|u \varphi\| \le C \|\varphi\|_{H^{t,p}}` for all Schwartz functions $`\varphi` lies in
  $`H^{-t,q}`.
* {forward}`SchwartzMap.inner_toLp_toBesselPotentialSpaceCLM_neg`,
  {forward}`SchwartzMap.norm_integral_inner_le_norm_toBesselPotentialSpaceCLM_mul_norm`: the $`L^2`
  pairing of $`H^{-r}` and $`H^r` on Schwartz functions, and
  $`|\int \langle a, b\rangle| \le \|a\|_{H^{-r}} \|b\|_{H^r}`.
* {forward}`SchwartzMap.norm_toBesselPotentialSpaceCLM_neg_le_of_forall`: conversely, a bound
  $`|\int \langle a, v\rangle| \le C \|v\|_{H^r}` for all Schwartz $`v` gives
  $`\|a\|_{H^{-r}} \le C`; together
  ({forward}`SchwartzMap.norm_toBesselPotentialSpaceCLM_neg_le_iff`), the $`H^{-r}` norm is the dual
  norm of the $`H^r` norm for the $`L^2` pairing.
* {forward}`SchwartzMap.inner_toLp_besselPotentialCLM_left`: the Bessel potentials $`J^a` of real
  order are symmetric for the $`L^2` inner product of Schwartz functions.
* {forward}`BesselPotentialSpace.eq_zero_of_forall_inner_toLp_eq_zero`: an element of $`H^r` whose
  $`L^2` part is orthogonal to the $`L^2` parts of all Schwartz functions in $`H^{-r}` is zero.
* {forward}`BesselPotentialSpace.inner_inclusion_toBesselPotentialSpaceCLM`,
  {forward}`BesselPotentialSpace.norm_inner_inclusion_le`: for $`m \le r`, the $`H^m` inner product
  of $`Y \in H^r` with a Schwartz function $`\varphi` is
  $`\langle Y, J^{2 (m - r)} \varphi\rangle_{H^r}`, hence bounded by
  $`\|\varphi\|_{H^{2m - r}} \|Y\|_{H^r}`.
* {forward}`BesselPotentialSpace.exists_inclusion_eq_and_norm_le`: conversely, an element of $`H^m`
  whose $`H^m` inner products with Schwartz functions $`\varphi` are bounded by
  $`M \|\varphi\|_{H^{2m - r}}` lies in $`H^r`, with norm at most $`M`.

## References

* G. B. Folland, _Real Analysis: Modern Techniques and Their Applications_, 2nd ed., Wiley, 1999,
  §9.3 (the dual of $`H_s` is $`H_{-s}` under the extension of the bilinear pairing of Schwartz
  functions).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §1.
* J. Bergh, J. Löfström, _Interpolation Spaces: An Introduction_, Springer, 1976, §6.2 (the dual
  of $`H^{s,p}` is $`H^{-s,q}`).
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap BesselPotentialSpace

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

namespace ContinuousLinearMap

variable [CompleteSpace F] [CompleteSpace G] [CompleteSpace K]

/-- The *density pairing* $`\langle u, w\rangle = \int B((J^s u)(x), (J^{-s} w)(x))\, dx` of the
Bessel-potential spaces $`H^{s,p}(E, F)` and $`H^{-s,q}(E, G)` for Hölder conjugate {lean}`p` and
{lean}`q`, induced by a continuous bilinear map {lean}`B`. It pairs the $`L^p` and $`L^q` parts of
$`u` and $`w` by Mathlib's {name}`ContinuousLinearMap.lpPairing`, and extends
$`\int B(\varphi(x), \psi(x))\, dx` from Schwartz functions
({forward}`ContinuousLinearMap.besselPotentialPairing_toBesselPotentialSpaceCLM`). -/
def besselPotentialPairing (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [p.HolderConjugate q] :
    H^{s, p}(E, F) →L[ℂ] H^{-s, q}(E, G) →L[ℂ] K :=
  (B.lpPairing volume p q).bilinearComp
    (BesselPotentialSpace.toLpₗᵢ E F s p).toLinearIsometry.toContinuousLinearMap
    (BesselPotentialSpace.toLpₗᵢ E G (-s) q).toLinearIsometry.toContinuousLinearMap

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The density pairing is the integral of {lean}`B` applied to the $`L^p` and $`L^q` parts. -/
theorem besselPotentialPairing_apply (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ) (u : H^{s, p}(E, F))
    (w : H^{-s, q}(E, G)) :
    B.besselPotentialPairing s p q u w = ∫ x, B (u.toLp x) (w.toLp x) := by
  simp [besselPotentialPairing, lpPairing_eq_integral]

/-- Hölder's inequality for the density pairing:
$`\|\langle u, w\rangle\| \le \|B\| \|u\|_{H^{s,p}} \|w\|_{H^{-s,q}}`. -/
theorem norm_besselPotentialPairing_le (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ) (u : H^{s, p}(E, F))
    (w : H^{-s, q}(E, G)) :
    ‖B.besselPotentialPairing s p q u w‖ ≤ ‖B‖ * ‖u‖ * ‖w‖ := by
  rw [besselPotentialPairing_apply, ← BesselPotentialSpace.norm_toLp_eq u,
    ← BesselPotentialSpace.norm_toLp_eq w]
  calc ‖∫ x, B (u.toLp x) (w.toLp x)‖ ≤ ∫ x, ‖B (u.toLp x) (w.toLp x)‖ :=
        norm_integral_le_integral_norm _
    _ = ‖B.holder 1 u.toLp w.toLp‖ := by
        rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae ((B.coeFn_holder (r := 1) u.toLp w.toLp).mono fun x hx ↦ by
          simp only [hx])
    _ ≤ ‖B‖ * ‖u.toLp‖ * ‖w.toLp‖ := B.norm_holder_apply_apply_le _ _

/-- On Schwartz functions the density pairing is the integral $`\int B(\varphi(x), \psi(x))\, dx`,
whatever the order {lean}`s`: the Bessel potentials $`J^s` and $`J^{-s}` of the two factors cancel.
-/
@[simp]
theorem besselPotentialPairing_toBesselPotentialSpaceCLM (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ)
    (φ : 𝓢(E, F)) (ψ : 𝓢(E, G)) :
    B.besselPotentialPairing s p q (SchwartzMap.toBesselPotentialSpaceCLM s p φ)
        (SchwartzMap.toBesselPotentialSpaceCLM (-s) q ψ) = ∫ x, B (φ x) (ψ x) := by
  rw [besselPotentialPairing_apply]
  calc _ = ∫ x, B (SchwartzMap.fourierMultiplierCLM F
          (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ x)
        (SchwartzMap.fourierMultiplierCLM G
          (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) ψ x) := by
        refine integral_congr_ae ?_
        filter_upwards [SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (p := p) φ,
          SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := -s) (p := q) ψ] with x h₁ h₂
        rw [h₁, h₂]
    -- Move `J^s` to the second factor, where it cancels `J^{-s}`.
    _ = ∫ x, B (φ x) (ψ x) := by
        rw [SchwartzMap.integral_bilin_fourierMultiplierCLM_eq (by fun_prop)]
        simp only [norm_neg]
        rw [SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg]

/-- *Uniqueness of the density pairing.* For $`p, q < \infty`, a continuous bilinear map on
$`H^{s,p}(E, F) \times H^{-s,q}(E, G)` that is $`\int B(\varphi(x), \psi(x))\, dx` on Schwartz
functions is the density pairing, since Schwartz functions are dense in both factors. -/
theorem eq_besselPotentialPairing_of_forall (hp : p ≠ ∞) (hq : q ≠ ∞) (B : F →L[ℂ] G →L[ℂ] K)
    (s : ℝ) {T : H^{s, p}(E, F) →L[ℂ] H^{-s, q}(E, G) →L[ℂ] K}
    (hT : ∀ (φ : 𝓢(E, F)) (ψ : 𝓢(E, G)), T (SchwartzMap.toBesselPotentialSpaceCLM s p φ)
      (SchwartzMap.toBesselPotentialSpaceCLM (-s) q ψ) = ∫ x, B (φ x) (ψ x)) :
    T = B.besselPotentialPairing s p q :=
  BesselPotentialSpace.continuousLinearMap_ext hp fun φ ↦
    BesselPotentialSpace.continuousLinearMap_ext hq fun ψ ↦ by
      rw [hT, besselPotentialPairing_toBesselPotentialSpaceCLM]

end ContinuousLinearMap

namespace BesselPotentialSpace

section Distribution

variable [CompleteSpace F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

variable (q) in
/-- The distribution underlying $`u \in H^{s,p}(E, F)` acts on a scalar Schwartz function {lean}`ψ`,
viewed in $`H^{-s,q}(E)`, by the density pairing with the scalar multiplication
$`(v, c) \mapsto c \cdot v`. -/
theorem toDistr_apply_eq_besselPotentialPairing {s : ℝ} (u : H^{s, p}(E, F)) (ψ : 𝓢(E, ℂ)) :
    u.toDistr ψ = (ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing s p q u
      (SchwartzMap.toBesselPotentialSpaceCLM (-s) q ψ) := by
  rw [ContinuousLinearMap.besselPotentialPairing_apply, ← besselPotential_neg_toLp_eq (f := u),
    TemperedDistribution.besselPotential, TemperedDistribution.fourierMultiplierCLM_apply_apply,
    SchwartzMap.fourier_smulLeftCLM_fourierInv_eq (by fun_prop)]
  simp only [norm_neg]
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp_toBesselPotentialSpaceCLM (s := -s) (p := q) ψ] with x hx
  rw [hx]
  simp

/-- The distribution underlying $`w \in H^{-s,q}(E, F)` acts on a scalar Schwartz function
{lean}`ψ`, viewed in $`H^{s,p}(E)`, by the density pairing with the scalar multiplication
$`(c, v) \mapsto c \cdot v`, the Schwartz function in the first slot. -/
theorem toDistr_apply_eq_besselPotentialPairing_left {s : ℝ} (w : H^{-s, q}(E, F))
    (ψ : 𝓢(E, ℂ)) :
    w.toDistr ψ = (ContinuousLinearMap.lsmul ℂ ℂ).besselPotentialPairing s p q
      (SchwartzMap.toBesselPotentialSpaceCLM s p ψ) w := by
  rw [toDistr_apply_eq_besselPotentialPairing p, ContinuousLinearMap.besselPotentialPairing_apply,
    ContinuousLinearMap.besselPotentialPairing_apply, neg_neg]
  simp

variable (q) in
/-- The distribution underlying $`u \in H^{s,p}(E, F)` is bounded on scalar Schwartz functions by
the dual norm: $`\|u \psi\| \le \|u\|_{H^{s,p}} \|\psi\|_{H^{-s,q}}`. -/
theorem norm_toDistr_apply_le {s : ℝ} (u : H^{s, p}(E, F)) (ψ : 𝓢(E, ℂ)) :
    ‖u.toDistr ψ‖ ≤ ‖u‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) q ψ‖ := by
  rw [toDistr_apply_eq_besselPotentialPairing q]
  refine (ContinuousLinearMap.norm_besselPotentialPairing_le _ s u _).trans ?_
  rw [mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact ContinuousLinearMap.opNorm_lsmul_le

end Distribution

section Dual

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The inner product of $`H^s(E, F)` is the $`L^2` inner product of the $`L^2` parts. -/
@[simp]
theorem inner_toLp_toLp {s : ℝ} (f g : H^{s}(E, F)) : inner ℂ f.toLp g.toLp = inner ℂ f g :=
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The density pairing with $`w \in H^{-s,q}(E, F^\star)` is the Bochner integral pairing of the
$`L^q` part of {lean}`w` with the $`L^p` part. -/
private theorem flip_besselPotentialPairing_eq_comp (s : ℝ) (w : H^{-s, q}(E, StrongDual ℂ F)) :
    ((ContinuousLinearMap.id ℂ (StrongDual ℂ F)).flip.besselPotentialPairing s p q).flip w =
      (TauCeti.bochnerDualMap ℂ F volume p q w.toLp).comp
        (toLpₗᵢ E F s p : H^{s, p}(E, F) →L[ℂ] Lp F p (volume : Measure E)) := by
  ext u
  simp [ContinuousLinearMap.besselPotentialPairing_apply, TauCeti.bochnerDualMap_apply]

variable (s) in
/-- The density pairing as a linear isometry $`H^{-s,q}(E, F^\star) \to (H^{s,p}(E, F))^\star`:
through the Bessel potentials it is the Bochner integral pairing of $`L^q(E, F^\star)` with
$`L^p(E, F)`, which is isometric. -/
def toDualₗᵢ : H^{-s, q}(E, StrongDual ℂ F) →ₗᵢ[ℂ] StrongDual ℂ H^{s, p}(E, F) where
  toLinearMap :=
    ((ContinuousLinearMap.id ℂ (StrongDual ℂ F)).flip.besselPotentialPairing (E := E) s p q).flip
  norm_map' w := by
    rw [ContinuousLinearMap.coe_coe, flip_besselPotentialPairing_eq_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, TauCeti.norm_bochnerDualMap,
      norm_toLp_eq]

variable (s) in
/-- The dual embedding is the density pairing with the dual-valued argument. -/
@[simp]
theorem toDualₗᵢ_apply (w : H^{-s, q}(E, StrongDual ℂ F)) (u : H^{s, p}(E, F)) :
    toDualₗᵢ s w u =
      (ContinuousLinearMap.id ℂ (StrongDual ℂ F)).flip.besselPotentialPairing s p q u w := by rfl

/-- Evaluation of the dual embedding is the Bochner pairing of the $`L^p` parts. -/
private theorem toDualₗᵢ_apply_eq_bochnerDualMap (s : ℝ)
    (w : H^{-s, q}(E, StrongDual ℂ F)) (u : H^{s, p}(E, F)) :
    toDualₗᵢ s w u = TauCeti.bochnerDualMap ℂ F volume p q w.toLp u.toLp := by
  simpa [toDualₗᵢ_apply, ContinuousLinearMap.flip_apply] using
    congrArg (fun Λ ↦ Λ u) (flip_besselPotentialPairing_eq_comp s w)

/-- Dual-valued Bessel potentials norm the primal space, without a Radon–Nikodým
assumption on the fibre. The estimate includes both endpoint exponents. -/
theorem norm_le_of_forall_toDualₗᵢ_le {s : ℝ} (u : H^{s, p}(E, F)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w : H^{-s, q}(E, StrongDual ℂ F), ‖toDualₗᵢ s w u‖ ≤ C * ‖w‖) :
    ‖u‖ ≤ C := by
  rw [← norm_toLp_eq u]
  apply TauCeti.norm_le_of_dual_pairing_bound (𝕜 := ℂ) (q := q) _ hC
  intro g
  have hg : ‖ofLp (-s) g‖ = ‖g‖ := by rw [← norm_toLp_eq, toLp_ofLp]
  simpa only [toDualₗᵢ_apply_eq_bochnerDualMap, toLp_ofLp, hg] using hbound (ofLp (-s) g)

variable (s) in
/-- Every functional $`\Lambda` on $`H^{s,p}(E, F)` is a density pairing: $`\Lambda \circ J^{-s}` is
a functional on $`L^p(E, F)`, represented by some $`g \in L^q(E, F^\star)`, and $`\Lambda` is the
density pairing with the element of $`H^{-s,q}(E, F^\star)` whose $`L^q` part is $`g`. -/
private theorem toDualₗᵢ_surjective (hp_top : p ≠ ∞)
    (hF : TauCeti.HasRNPWith (StrongDual ℂ F) (volume : Measure E)) :
    Function.Surjective (toDualₗᵢ (E := E) (F := F) (p := p) (q := q) s) := by
  intro Λ
  set e := toLpₗᵢ E F s p
  obtain ⟨g, hg⟩ := hF.bochnerDualMap_surjective (p := p) (q := q) hp_top
    (Λ.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  refine ⟨ofLp (-s) g, ContinuousLinearMap.ext fun u ↦ ?_⟩
  rw [toDualₗᵢ_apply_eq_bochnerDualMap, toLp_ofLp, hg, ContinuousLinearMap.comp_apply]
  simp only [e, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ← toLpₗᵢ_apply, LinearIsometryEquiv.symm_apply_apply]

/-- For $`1 \le p < \infty`, the density pairing represents every continuous functional precisely
when the dual fibre has the Radon–Nikodým property with respect to Lebesgue measure. -/
theorem toDualₗᵢ_surjective_iff (s : ℝ) (hp_top : p ≠ ∞) :
    Function.Surjective (toDualₗᵢ (E := E) (F := F) (p := p) (q := q) s) ↔
      TauCeti.HasRNPWith (StrongDual ℂ F) (volume : Measure E) := by
  refine ⟨fun h ↦ ?_, toDualₗᵢ_surjective s hp_top⟩
  apply (TauCeti.bochnerDualMap_surjective_iff (p := p) (q := q) hp_top).mp
  intro Λ
  let e := toLpₗᵢ E F s p
  obtain ⟨w, hw⟩ := h (Λ.comp e.toLinearIsometry.toContinuousLinearMap)
  refine ⟨w.toLp, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have heq := congrArg (fun Ψ ↦ Ψ (e.symm f)) hw
  simpa only [toDualₗᵢ_apply_eq_bochnerDualMap, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ← toLpₗᵢ_apply, e, LinearIsometryEquiv.apply_symm_apply] using heq

/-- *Duality of the Bessel-potential spaces.* For Hölder conjugate exponents with
$`1 \le p < \infty`, the density pairing
$`\langle w, u\rangle = \int (J^{-s} w)(x)((J^s u)(x))\, dx` identifies $`H^{-s,q}(E, F^\star)`,
$`F^\star` the strong dual {name}`StrongDual` of $`F` over $`\mathbb{C}`, complex-linearly and
isometrically with the continuous dual of $`H^{s,p}(E, F)`, for every real {lean}`s` and every
complex Banach space {lean}`F` whose dual has the Radon–Nikodým property with respect to Lebesgue
measure. The endpoint $`p = 1`, $`q = \infty` is included. -/
def dualEquiv (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp_top : p ≠ ∞) (hF : TauCeti.HasRNPWith (StrongDual ℂ F) (volume : Measure E)) :
    H^{-s, q}(E, StrongDual ℂ F) ≃ₗᵢ[ℂ] StrongDual ℂ H^{s, p}(E, F) :=
  LinearIsometryEquiv.ofSurjective (toDualₗᵢ s) (toDualₗᵢ_surjective s hp_top hF)

/-- {lean}`dualEquiv s p q hp_top hF w` is the density pairing with {lean}`w`, for the evaluation
pairing of {lean}`F` with $`F^\star`. -/
theorem dualEquiv_apply {s : ℝ} (hp_top : p ≠ ∞)
    (hF : TauCeti.HasRNPWith (StrongDual ℂ F) (volume : Measure E))
    (w : H^{-s, q}(E, StrongDual ℂ F))
    (u : H^{s, p}(E, F)) :
    dualEquiv s p q hp_top hF w u =
      (ContinuousLinearMap.id ℂ (StrongDual ℂ F)).flip.besselPotentialPairing s p q u w := by
  rw [dualEquiv, LinearIsometryEquiv.coe_ofSurjective, toDualₗᵢ_apply]

/-- The integral formula for {name}`dualEquiv`: {lean}`w` acts on {lean}`u` by
$`\int (J^{-s} w)(x)((J^s u)(x))\, dx`. -/
theorem dualEquiv_apply_eq_integral {s : ℝ} (hp_top : p ≠ ∞)
    (hF : TauCeti.HasRNPWith (StrongDual ℂ F) (volume : Measure E))
    (w : H^{-s, q}(E, StrongDual ℂ F)) (u : H^{s, p}(E, F)) :
    dualEquiv s p q hp_top hF w u = ∫ x, w.toLp x (u.toLp x) := by
  simp [dualEquiv_apply, ContinuousLinearMap.besselPotentialPairing_apply]

/-- On Schwartz functions {name}`dualEquiv` is the integral of the pointwise evaluation pairing. -/
@[simp]
theorem dualEquiv_toBesselPotentialSpaceCLM {s : ℝ} (hp_top : p ≠ ∞)
    (hF : TauCeti.HasRNPWith (StrongDual ℂ F) (volume : Measure E))
    (ψ : 𝓢(E, StrongDual ℂ F)) (φ : 𝓢(E, F)) :
    dualEquiv s p q hp_top hF (SchwartzMap.toBesselPotentialSpaceCLM (-s) q ψ)
        (SchwartzMap.toBesselPotentialSpaceCLM s p φ) = ∫ x, ψ x (φ x) := by
  simp [dualEquiv_apply]

end Dual

end BesselPotentialSpace

namespace TemperedDistribution

/-- *Bounded functionals on $`H^{t,p}` are in $`H^{-t,q}`.* For Hölder conjugate exponents with
$`1 \le p < \infty`, a scalar tempered distribution {lean}`u` with
$`\|u \varphi\| \le C \|\varphi\|_{H^{t,p}}` for every Schwartz function $`\varphi` lies in
$`H^{-t,q}`: it extends to a functional on $`H^{t,p}`, which {name}`BesselPotentialSpace.dualEquiv`
writes as the density pairing with an element of $`H^{-t,q}`. -/
theorem memSobolev_neg_of_norm_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp_top : p ≠ ∞) {u : 𝓢'(E, ℂ)} {t C : ℝ}
    (hu : ∀ φ : 𝓢(E, ℂ), ‖u φ‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM t p φ‖) :
    u.MemSobolev (-t) q := by
  set A := (SchwartzMap.toBesselPotentialSpaceCLM t p : 𝓢(E, ℂ) →L[ℂ] H^{t, p}(E, ℂ)).toLinearMap
  -- Schwartz functions are dense in `H^{t,p}`, so `A φ ↦ u φ` extends to a functional `ℓ` on it.
  set ℓ := (u : 𝓢(E, ℂ) →L[ℂ] ℂ).toLinearMap.extendOfNorm A
  have hℓA (φ : 𝓢(E, ℂ)) : ℓ (A φ) = u φ :=
    LinearMap.extendOfNorm_eq (SchwartzMap.denseRange_toBesselPotentialSpaceCLM t hp_top) ⟨C, hu⟩ φ
  -- By duality, `ℓ` is the density pairing with some `w ∈ H^{-t,q}(E, ℂ⋆)`; evaluating `w` at `1`
  -- pointwise gives a scalar element `v ∈ H^{-t,q}(E, ℂ)`.
  have hF := MeasureTheory.Measure.hasRNPWith_strongDual_of_separable (𝕜 := ℂ) (X := ℂ)
    (volume : Measure E)
  set w := (BesselPotentialSpace.dualEquiv t p q hp_top hF).symm ℓ
  obtain ⟨v, hv⟩ : ∃ v : H^{-t, q}(E, ℂ), ∀ᵐ x, v.toLp x = w.toLp x 1 :=
    ⟨BesselPotentialSpace.ofLp (-t) ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compLp w.toLp),
      by simpa using (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).coeFn_compLp w.toLp⟩
  convert BesselPotentialSpace.memSobolev_toDistr v using 1
  ext φ
  have hw : BesselPotentialSpace.dualEquiv t p q hp_top hF w (A φ) = u φ := by
    rw [LinearIsometryEquiv.apply_symm_apply, hℓA]
  rw [← hw, BesselPotentialSpace.dualEquiv_apply_eq_integral,
    BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing (q := p),
    ContinuousLinearMap.besselPotentialPairing_apply, neg_neg]
  refine integral_congr_ae (hv.mono fun x hx ↦ ?_)
  simp [A, hx]

end TemperedDistribution

namespace SchwartzMap

section L2Pairing

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *The $`L^2` pairing of $`H^{-r}` and $`H^r`.* For Schwartz functions {lean}`a` and {lean}`b`,
the $`L^2` inner product of the $`L^2` parts of $`a \in H^{-r}` and $`b \in H^r` is
$`\int \langle a, b\rangle`, for every real {lean}`r`. -/
theorem inner_toLp_toBesselPotentialSpaceCLM_neg (r : ℝ) (a b : 𝓢(E, F)) :
    ⟪(toBesselPotentialSpaceCLM (-r) 2 a).toLp, (toBesselPotentialSpaceCLM r 2 b).toLp⟫_ℂ =
      ∫ x, ⟪a x, b x⟫_ℂ := by
  -- The weights `⟨ξ⟩ ^ (-r)` and `⟨ξ⟩ ^ r` are reciprocal.
  rw [toLp_toBesselPotentialSpaceCLM, toLp_toBesselPotentialSpaceCLM,
    inner_toL2_toL2_eq _ _ volume, ← integral_inner_fourier_fourier,
    integral_inner_eq_integral_inner_smul_fourier
      (fun ξ ↦ (mul_comm _ _).trans (TauCeti.one_add_norm_sq_rpow_neg_mul_rpow ξ r)) a b]
  congr 1
  funext ξ
  simp only [fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  rw [smulLeftCLM_apply_apply (by fun_prop), smulLeftCLM_apply_apply (by fun_prop)]

/-- *Duality of $`H^{-r}` and $`H^r` under the $`L^2` pairing*:
$`|\int \langle a, b\rangle| \le \|a\|_{H^{-r}} \|b\|_{H^r}` for Schwartz functions {lean}`a` and
{lean}`b`. -/
theorem norm_integral_inner_le_norm_toBesselPotentialSpaceCLM_mul_norm (r : ℝ)
    (a b : 𝓢(E, F)) :
    ‖∫ x, ⟪a x, b x⟫_ℂ‖ ≤
      ‖toBesselPotentialSpaceCLM (-r) 2 a‖ * ‖toBesselPotentialSpaceCLM r 2 b‖ := by
  rw [← inner_toLp_toBesselPotentialSpaceCLM_neg r, ← BesselPotentialSpace.norm_toLp_eq,
    ← BesselPotentialSpace.norm_toLp_eq (toBesselPotentialSpaceCLM r 2 b)]
  exact norm_inner_le_norm _ _

/-- *The $`H^{-r}` norm by duality.* If $`\|\int \langle a, v\rangle\| \le C \|v\|_{H^r}` for every
Schwartz function $`v`, then $`\|a\|_{H^{-r}} \le C`: the bound is attained, since the weights
$`\langle\xi\rangle^{-r}` and $`\langle\xi\rangle^r` are reciprocal
({name}`SchwartzMap.eLpNorm_smul_fourier_le_of_forall_norm_integral_inner_le`). -/
theorem norm_toBesselPotentialSpaceCLM_neg_le_of_forall (r : ℝ) (a : 𝓢(E, F)) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ v : 𝓢(E, F), ‖∫ x, ⟪a x, v x⟫_ℂ‖ ≤ C * ‖toBesselPotentialSpaceCLM r 2 v‖) :
    ‖toBesselPotentialSpaceCLM (-r) 2 a‖ ≤ C := by
  simp only [norm_toBesselPotentialSpaceCLM] at h ⊢
  refine eLpNorm_smul_fourier_le_of_forall_norm_integral_inner_le (by fun_prop)
    (TauCeti.one_add_norm_sq_rpow_neg_mul_rpow · r) hC fun v ↦ ?_
  -- `∫ ⟪v, a⟫` is the conjugate of `∫ ⟪a, v⟫`.
  rw [← integral_inner_conj_symm, RCLike.norm_conj]
  exact h v

/-- *$`H^{-r}` is the dual of $`H^r` for the $`L^2` pairing.* For $`C \ge 0`, a Schwartz function
{lean}`a` has $`\|a\|_{H^{-r}} \le C` exactly when $`\|\int \langle a, v\rangle\| \le C \|v\|_{H^r}`
for every Schwartz function $`v`. -/
theorem norm_toBesselPotentialSpaceCLM_neg_le_iff (r : ℝ) (a : 𝓢(E, F)) {C : ℝ} (hC : 0 ≤ C) :
    ‖toBesselPotentialSpaceCLM (-r) 2 a‖ ≤ C ↔
      ∀ v : 𝓢(E, F), ‖∫ x, ⟪a x, v x⟫_ℂ‖ ≤ C * ‖toBesselPotentialSpaceCLM r 2 v‖ :=
  ⟨fun h v ↦ (norm_integral_inner_le_norm_toBesselPotentialSpaceCLM_mul_norm r a v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    norm_toBesselPotentialSpaceCLM_neg_le_of_forall r a hC⟩

/-- Bessel potentials of real order are symmetric for the $`L^2` inner product of Schwartz
functions: $`\langle J^a X, Y\rangle_{L^2} = \langle X, J^a Y\rangle_{L^2}`. -/
theorem inner_toLp_besselPotentialCLM_left (a : ℝ) (X Y : 𝓢(E, F)) :
    ⟪(besselPotentialCLM (a : ℂ) X).toLp 2, Y.toLp 2⟫_ℂ =
      ⟪X.toLp 2, (besselPotentialCLM (a : ℂ) Y).toLp 2⟫_ℂ := by
  -- Both sides are `∫ ⟪J^a X, Y⟫`, read in the `H^0`–`H^0` and the `H^{-a}`–`H^a` pairings.
  have h0 := inner_toLp_toBesselPotentialSpaceCLM_neg 0 (besselPotentialCLM (a : ℂ) X) Y
  have ha := inner_toLp_toBesselPotentialSpaceCLM_neg a (besselPotentialCLM (a : ℂ) X) Y
  simp only [toLp_toBesselPotentialSpaceCLM_eq_besselPotentialCLM,
    besselPotentialCLM_besselPotentialCLM_apply, Complex.ofReal_neg, neg_zero, Complex.ofReal_zero,
    add_neg_cancel, besselPotentialCLM_zero, ContinuousLinearMap.id_apply] at h0 ha
  rw [h0, ha]

end L2Pairing

end SchwartzMap

namespace BesselPotentialSpace

section Inclusion

open SchwartzMap
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- For $`Y \in H^r` and $`m \le r`, the $`H^m` inner product of {lean}`Y` with a Schwartz function
{lean}`φ` is the $`H^r` inner product of {lean}`Y` with $`J^{2 (m - r)} \varphi`. -/
theorem inner_inclusion_toBesselPotentialSpaceCLM {m r : ℝ} (h : m ≤ r) (Y : H^{r}(E, F))
    (φ : 𝓢(E, F)) :
    ⟪inclusion h Y, toBesselPotentialSpaceCLM m 2 φ⟫_ℂ =
      ⟪Y, toBesselPotentialSpaceCLM r 2 (besselPotentialCLM ((2 * (m - r) : ℝ) : ℂ) φ)⟫_ℂ := by
  refine (denseRange_toBesselPotentialSpaceCLM (p := 2) r ENNReal.ofNat_ne_top).induction_on Y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ ?_
  -- Write `J^m ψ = J^{m - r} (J^r ψ)` and move `J^{m - r}` to the other side.
  have hψ : besselPotentialCLM (m : ℂ) ψ =
      besselPotentialCLM ((m - r : ℝ) : ℂ) (besselPotentialCLM (r : ℂ) ψ) := by
    simp
  rw [inclusion_toBesselPotentialSpaceCLM, ← inner_toLp_toLp, ← inner_toLp_toLp]
  simp only [toLp_toBesselPotentialSpaceCLM_eq_besselPotentialCLM]
  rw [hψ, inner_toLp_besselPotentialCLM_left, besselPotentialCLM_besselPotentialCLM_apply,
    besselPotentialCLM_besselPotentialCLM_apply,
    show (m : ℂ) + ((m - r : ℝ) : ℂ) = ((2 * (m - r) : ℝ) : ℂ) + r by push_cast; ring]

/-- *$`H^{-r}` separates the points of $`H^r` under the $`L^2` pairing.* An element {lean}`x` of
$`H^r` whose $`L^2` part is orthogonal to the $`L^2` parts of all Schwartz functions read in
$`H^{-r}` is zero. Indeed these are dense in $`L^2`, and {lean}`x` is determined by its $`L^2` part.
-/
theorem eq_zero_of_forall_inner_toLp_eq_zero {r : ℝ} (x : H^{r}(E, F))
    (hx : ∀ b : 𝓢(E, F), ⟪(toBesselPotentialSpaceCLM (-r) 2 b).toLp, x.toLp⟫_ℂ = 0) : x = 0 := by
  have hdense : DenseRange (toLpₗᵢ E F (-r) 2 ∘ toBesselPotentialSpaceCLM (-r) 2) :=
    (toLpₗᵢ E F (-r) 2).surjective.denseRange.comp
      (denseRange_toBesselPotentialSpaceCLM (-r) ENNReal.ofNat_ne_top)
      (toLpₗᵢ E F (-r) 2).continuous
  have h : x.toLp = 0 := hdense.eq_zero_of_inner_right ℂ fun b ↦ by simpa using hx b
  rw [← norm_eq_zero, ← norm_toLp_eq, h, norm_zero]

/-- For $`x \in H^s` and $`m \le s`, the $`H^m` inner product of a Schwartz function {lean}`φ` with
{lean}`x` is bounded by $`\|\varphi\|_{H^{2m - s}} \|x\|_{H^s}`. -/
theorem norm_inner_inclusion_le {m s : ℝ} (h : m ≤ s) (φ : 𝓢(E, F)) (x : H^{s}(E, F)) :
    ‖⟪toBesselPotentialSpaceCLM m 2 φ, inclusion h x⟫_ℂ‖ ≤
      ‖toBesselPotentialSpaceCLM (2 * m - s) 2 φ‖ * ‖x‖ := by
  rw [norm_inner_symm, inner_inclusion_toBesselPotentialSpaceCLM]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_toBesselPotentialSpaceCLM_besselPotentialCLM, Complex.ofReal_re,
    show s + 2 * (m - s) = 2 * m - s by ring, mul_comm]

/-- *A duality criterion for $`H^r`.* Let $`m \le r` and $`M \ge 0`. If the $`H^m` inner products of
$`y \in H^m` with Schwartz functions $`\varphi` are bounded by $`M \|\varphi\|_{H^{2m - r}}`, then
{lean}`y` lies in $`H^r`, with norm at most {lean}`M`. -/
theorem exists_inclusion_eq_and_norm_le {m r M : ℝ} (hmr : m ≤ r) (hM : 0 ≤ M)
    (y : H^{m}(E, F))
    (hy : ∀ φ : 𝓢(E, F), ‖⟪toBesselPotentialSpaceCLM m 2 φ, y⟫_ℂ‖ ≤
      M * ‖toBesselPotentialSpaceCLM (2 * m - r) 2 φ‖) :
    ∃ Y : H^{r}(E, F), inclusion hmr Y = y ∧ ‖Y‖ ≤ M := by
  -- The functional `χ ↦ ⟪y, J^{2 (r - m)} χ⟫_{H^m}` is bounded in the `H^r` norm.
  let L : 𝓢(E, F) →ₗ[ℂ] ℂ :=
    { toFun χ := ⟪y, toBesselPotentialSpaceCLM m 2
        (besselPotentialCLM ((2 * (r - m) : ℝ) : ℂ) χ)⟫_ℂ
      map_add' χ χ' := by simp [inner_add_right]
      map_smul' a χ := by simp [inner_smul_right] }
  have hL (χ : 𝓢(E, F)) : ‖L χ‖ ≤ M * ‖toBesselPotentialSpaceCLM r 2 χ‖ := by
    -- `L χ` is by definition the inner product `⟪y, J^{2 (r - m)} χ⟫_{H^m}`.
    change ‖⟪y, _⟫_ℂ‖ ≤ _
    rw [norm_inner_symm]
    refine (hy _).trans_eq ?_
    rw [norm_toBesselPotentialSpaceCLM_besselPotentialCLM, Complex.ofReal_re,
      show 2 * m - r + 2 * (r - m) = r by ring]
  have hdense := denseRange_toBesselPotentialSpaceCLM (E := E) (F := F) (p := 2) r
    ENNReal.ofNat_ne_top
  set Λ := L.extendOfNorm (toBesselPotentialSpaceCLM r 2).toLinearMap
  have hΛ (χ : 𝓢(E, F)) : Λ (toBesselPotentialSpaceCLM r 2 χ) = L χ :=
    LinearMap.extendOfNorm_eq hdense ⟨M, hL⟩ χ
  -- By the Riesz representation theorem in `H^r`, `Λ` is the inner product with some `Y`.
  set Y := (InnerProductSpace.toDual ℂ H^{r}(E, F)).symm Λ
  refine ⟨Y, ?_, ?_⟩
  · have hd (w : H^{m}(E, F)) : ⟪inclusion hmr Y - y, w⟫_ℂ = 0 := by
      refine (denseRange_toBesselPotentialSpaceCLM (p := 2) m ENNReal.ofNat_ne_top).induction_on
        w (isClosed_eq (by fun_prop) continuous_const) fun φ ↦ ?_
      rw [inner_sub_left, inner_inclusion_toBesselPotentialSpaceCLM,
        InnerProductSpace.toDual_symm_apply, hΛ]
      -- Unfold `L`; the two Bessel potentials then cancel.
      change ⟪y, toBesselPotentialSpaceCLM m 2 (besselPotentialCLM ((2 * (r - m) : ℝ) : ℂ)
        (besselPotentialCLM ((2 * (m - r) : ℝ) : ℂ) φ))⟫_ℂ - _ = 0
      rw [besselPotentialCLM_besselPotentialCLM_apply, ← Complex.ofReal_add,
        show 2 * (m - r) + 2 * (r - m) = 0 by ring, Complex.ofReal_zero, besselPotentialCLM_zero,
        ContinuousLinearMap.id_apply, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 (hd _))
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hdense hM hL

end Inclusion

end BesselPotentialSpace
