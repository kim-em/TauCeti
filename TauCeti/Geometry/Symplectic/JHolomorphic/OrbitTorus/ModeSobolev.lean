/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit-torus operator on the nonconstant modes along the circle factor

Let $`\gamma` be a closed orbit of the suspension flow of a surface diffeomorphism and
$`C = S^1 \times \gamma` its orbit torus in $`S^1 \times Y_{\varphi}`. In a unitary trivialization
of the normal bundle, the normal operator of $`C` is independent of the circle coordinate $`s`,

$`D u = \partial s u + A u`,  $`A \zeta = J_0 (\zeta' - S \zeta)`,

where the asymptotic operator $`A` acts on loops in the coordinate $`t` of period $`T`, $`J_0` is
the complex structure of the fibre $`F` (multiplication by $`I`) and $`S` is a loop of real-linear
maps. In the convention $`J_0 \partial t + S_0(t)` of
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.NormalOperator")}`TauCeti.orbitTorusOperator`,
$`A` is the operator of the loop $`S = J_0 S_0`, and $`S` is infinitesimally symplectic for
$`\operatorname{Im} \langle \cdot, \cdot \rangle` exactly when $`S_0` is symmetric; then $`A` is
symmetric ({name}`TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm`). The four real sign
characters of the torus twist $`D`. For the two twisted along the circle factor, $`D` acts on maps
antiperiodic of antiperiod $`\mathcal{l}` in $`s`; for the two untwisted along it, on maps periodic
of period $`\mathcal{l}` in $`s`. This file realizes $`D`, on maps periodic in $`t`, on the modes of
nonzero frequency along $`s`, on Sobolev spaces, and proves that it is invertible there, along the
whole path to the complex-linear operator $`\partial s + J_0 \partial t`. This covers the maps
antiperiodic in $`s`, and the part of the maps periodic in $`s` orthogonal to the $`s`-independent
mode, which is treated in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodicSobolev`.

*The spaces.* Such a map expands in the modes $`\cos(\omega_k(s))` and $`\sin(\omega_k(s))`,
$`k \in \mathbb{N}`: $`u = \sum_k \cos(\omega_k s) a_k + \sin(\omega_k s) b_k`, with $`a_k, b_k`
loops in $`t`. The frequencies are $`\omega_k = (2k + 1)\pi/\mathcal{l}` for maps antiperiodic in
$`s` and $`\omega_k = 2(k + 1)\pi/\mathcal{l}` for the nonconstant modes of maps periodic in $`s`;
all that is used is a positive lower bound $`\omega_0 \le |\omega_k|`. The Sobolev space $`H^1` is
{forward}`TauCeti.torusModeSobolev` (of $`F` and $`\omega`): pairs $`(x_1, x_2)` of
square-summable sequences with $`x_1 k = (a_k, b_k)` in $`H^1(F)^2` and
$`x_2 k = \omega_k (a_k, b_k)` in $`H^0(F)^2`, so that the norm is equivalent to
$`\left(\sum_k \|a_k\|_{H^1}^2 + \|b_k\|_{H^1}^2 + \omega_k^2 (\|a_k\|_{H^0}^2 + \|b_k\|_{H^0}^2)\right)^{1/2}`.
The loop spaces $`H^s(F)` are the Fourier-coefficient Sobolev spaces {name}`TauCeti.CircleSobolev`.
The target is the $`L^2` space of mode sequences in $`H^0(F)^2`. Both carry the complex structure of
$`F`.

*The operator.* Since $`\partial s \cos(\omega s) = -\omega \sin(\omega s)` and
$`\partial s \sin(\omega s) = \omega \cos(\omega s)`, the operator acts on the mode $`k` by
$`(a_k, b_k) \mapsto (A a_k + \omega_k b_k, A b_k - \omega_k a_k)`
({forward}`TauCeti.torusModeOperator`, {forward}`TauCeti.torusModeOperator_apply_apply_eq`). It
depends continuously on $`S` ({forward}`TauCeti.continuous_torusModeOperator`), and for $`S = 0` it
is complex linear ({forward}`TauCeti.torusModeOperator_zero_apply_smul`,
{forward}`TauCeti.exists_restrictScalars_eq_torusModeOperator_zero`), as it is for every loop whose
loop operator is complex linear ({forward}`TauCeti.torusModeOperator_apply_smul`).

*The estimate.* By the symmetry of $`A` the cross terms cancel and each mode satisfies
$`\|A a + \omega b\|^2 + \|A b - \omega a\|^2 = \|A a\|^2 + \|A b\|^2 + \omega^2 (\|a\|^2 + \|b\|^2)`,
the operator counterpart of $`D^* D = -\partial s^2 + A^2`. Since $`|\omega_k| \ge \omega_0`, this
controls the $`H^0` norms, then the $`H^1` norms through the estimate
$`\|a\|_{H^1} \lesssim \|A a\| + \|a\|_{H^0}` for $`A`. So $`\|x\| \le C \|D x\|` with a constant
depending only on $`T`, $`\omega_0` and a bound for $`S`
({forward}`TauCeti.exists_forall_norm_le_mul_norm_torusModeOperator`).

*Invertibility.* For $`S = 0` each mode decouples, in the variables $`a \pm J_0 b`, into the
operators $`J_0 (\zeta' \mp \omega \zeta)`, which are bijections $`H^1 \to H^0`; so
$`\partial s + J_0 \partial t` is onto ({forward}`TauCeti.surjective_torusModeOperator_zero`). Along
$`\tau \mapsto \partial s + J_0 (\partial t - \tau S)`, $`\tau \in [0, 1]`, every loop $`\tau S` is
infinitesimally symplectic and bounded by $`S`, so the estimate is uniform and the method of
continuity makes every operator of the path invertible
({forward}`TauCeti.isInvertible_torusModeOperator`). For maps antiperiodic in $`s` this is the
invertible homotopy to a complex-linear reference operator along which the determinant line of an
anti-$`s` twisted orbit-torus operator is oriented
({forward}`TauCeti.isInvertible_torusModeOperator_antiperiodic`); for maps periodic in $`s` it
splits off the nonconstant modes as an invertible summand
({forward}`TauCeti.isInvertible_torusModeOperator_periodic`).

The twist along $`\gamma` by the sign $`-1` needs no separate operator on the torus of period $`T`:
a map antiperiodic in $`t` of period $`T` is $`\exp(J_0(\pi, t) / T)` times a periodic one, and the
corresponding loop operator is that of the loop
{name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.Antiperiodic")}`TauCeti.CircleSobolev.antiperiodicGaugeLoop`
of $`T` and $`S`, which is infinitesimally symplectic with $`S`, so the results here apply to it
(for maps periodic in $`s`, see
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.OrbitTwistSobolev`).
Finite covers of the torus are treated in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Cover` and
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SkewCover`, the latter using
the rotation {forward}`TauCeti.rotateMode` of this file.

## Main definitions

* {forward}`TauCeti.torusModeSobolev`: the Sobolev space $`H^1` of maps to $`F` with the
  frequencies $`\omega` along $`s`, in modes.
* {forward}`TauCeti.torusModeOperator`: the operator $`\partial s + J_0 (\partial t - S)` on it,
  for the period $`T` in $`t` and the loop $`S`.
* {forward_lean}`TauCeti.antiperiodicModeFrequency ℓ`,
  {forward_lean}`TauCeti.periodicModeFrequency ℓ`: the frequencies $`(2k + 1)\pi/\mathcal{l}` of the
  maps antiperiodic of antiperiod $`\mathcal{l}` in $`s` and $`2(k + 1)\pi/\mathcal{l}` of the maps
  periodic of period $`\mathcal{l}` in $`s` with no $`s`-independent part.
* {forward}`TauCeti.rotateMode`: the rotation by $`\theta` of every mode, with which the
  operator commutes for a loop invariant under that rotation
  ({forward}`TauCeti.torusModeOperator_rotateMode`).
* {forward}`TauCeti.restrictTorusModeOperator`: the restriction of the operator to a subspace
  $`V` it maps into a subspace $`W`, continuous in the loop
  ({forward}`TauCeti.continuous_restrictTorusModeOperator`) and invertible when the operator is and
  its inverse maps $`W` into $`V` ({forward}`TauCeti.isInvertible_restrictTorusModeOperator`).

## Main results

* {forward}`TauCeti.exists_forall_norm_le_mul_norm_torusModeOperator`: the a priori estimate.
* {forward}`TauCeti.surjective_torusModeOperator_zero`,
  {forward}`TauCeti.torusModeOperator_zero_apply_smul`,
  {forward}`TauCeti.exists_restrictScalars_eq_torusModeOperator_zero`: the reference operator
  $`\partial s + J_0 \partial t` is onto and complex linear.
* {forward}`TauCeti.continuous_torusModeOperator`: continuity in the loop.
* {forward}`TauCeti.isInvertible_torusModeOperator`: invertibility for every infinitesimally
  symplectic loop, with its cases {forward}`TauCeti.isInvertible_torusModeOperator_antiperiodic` and
  {forward}`TauCeti.isInvertible_torusModeOperator_periodic`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* D. Salamon, _Lectures on Floer homology_, in Symplectic Geometry and Topology, IAS/Park City Math.
  Ser. 7 (1999), Section 2, for the operator $`\partial s + A` with $`A` self-adjoint.
* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 5.2, for the method of continuity.
-/

public section

noncomputable section

open Complex
open scoped Real ENNReal lp

namespace TauCeti

open CircleSobolev

/-- The product of the two mode spaces carrying `TauCeti.torusModeSobolev`. -/
local notation "𝕏[" F "]" => ℓ²(ℕ, WithLp 2 (CircleSobolev 1 F × CircleSobolev 1 F)) ×
  ℓ²(ℕ, WithLp 2 (CircleSobolev 0 F × CircleSobolev 0 F))

/-- The `L²` space of mode sequences, the target of `TauCeti.torusModeOperator`. -/
local notation "𝕐[" F "]" => ℓ²(ℕ, WithLp 2 (CircleSobolev 0 F × CircleSobolev 0 F))

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- The Sobolev space $`H^1` of maps $`u(s, t)` periodic in $`t` with the frequencies {lean}`ω`
along $`s`, written in the modes $`u = \sum_k \cos(\omega_k s) a_k(t) + \sin(\omega_k s) b_k(t)`. An
element is a pair $`(x_1, x_2)` of square-summable sequences, $`x_1 k = (a_k, b_k)` in $`H^1(F)^2`
and $`x_2 k = \omega_k (a_k, b_k)` in $`H^0(F)^2`, so that its norm is equivalent to
$`\left(\sum_k \|a_k\|_{H^1}^2 + \|b_k\|_{H^1}^2 + \omega_k^2 (\|a_k\|_{H^0}^2 + \|b_k\|_{H^0}^2)\right)^{1/2}`,
the Fourier-series form of the $`H^1` norm of $`u` on the torus. For
$`\omega_k = (2k + 1)\pi/\mathcal{l}` these are the maps antiperiodic of antiperiod $`\mathcal{l}`
in $`s`; for $`\omega_k = 2(k + 1)\pi/\mathcal{l}`, the maps periodic of period $`\mathcal{l}` in
$`s` with no $`s`-independent part. -/
def torusModeSobolev (ω : ℕ → ℝ) : Submodule ℂ 𝕏[F] where
  carrier := {x | ∀ k : ℕ, x.2 k = ω k •
    (inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one) (x.1 k)}
  add_mem' {x y} hx hy k := by
    simp only [Prod.fst_add, Prod.snd_add, FunLike.coe_add, Pi.add_apply, map_add, smul_add, hx k,
      hy k]
  zero_mem' k := by
    simp only [Prod.fst_zero, Prod.snd_zero, FunLike.coe_zero, Pi.zero_apply, map_zero, smul_zero]
  smul_mem' c x hx k := by
    simp only [Prod.smul_fst, Prod.smul_snd, FunLike.coe_smul, Pi.smul_apply, map_smul, hx k]
    exact smul_comm _ _ _

/-- Membership in {name}`TauCeti.torusModeSobolev`: the second component is $`\omega_k` times the
first, read in $`H^0(F)^2`. -/
theorem mem_torusModeSobolev_iff {ω : ℕ → ℝ} {x : 𝕏[F]} :
    x ∈ torusModeSobolev F ω ↔ ∀ k : ℕ, x.2 k = ω k •
      (inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one) (x.1 k) :=
  Iff.rfl

/-- The first component of the mode {lean}`k` of the second sequence of an element of
{name}`TauCeti.torusModeSobolev` is $`\omega_k a_k`, read in $`H^0(F)`. -/
theorem fst_snd_apply_of_mem_torusModeSobolev {ω : ℕ → ℝ} {x : 𝕏[F]}
    (hx : x ∈ torusModeSobolev F ω) (k : ℕ) :
    (x.2 k).fst = ω k • inclusion zero_le_one (x.1 k).fst := by
  simpa using congrArg WithLp.fst (hx k)

/-- The second component of the mode {lean}`k` of the second sequence of an element of
{name}`TauCeti.torusModeSobolev` is $`\omega_k b_k`, read in $`H^0(F)`. -/
theorem snd_snd_apply_of_mem_torusModeSobolev {ω : ℕ → ℝ} {x : 𝕏[F]}
    (hx : x ∈ torusModeSobolev F ω) (k : ℕ) :
    (x.2 k).snd = ω k • inclusion zero_le_one (x.1 k).snd := by
  simpa using congrArg WithLp.snd (hx k)

/-- {name}`TauCeti.torusModeSobolev` is closed, as an intersection of equalizers of continuous maps.
-/
theorem isClosed_torusModeSobolev (ω : ℕ → ℝ) :
    IsClosed (torusModeSobolev F ω : Set 𝕏[F]) := by
  have : (torusModeSobolev F ω : Set 𝕏[F]) = ⋂ k : ℕ, {x | x.2 k = ω k •
      (inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one) (x.1 k)} := by
    ext x
    simp [mem_torusModeSobolev_iff]
  rw [this]
  exact isClosed_iInter fun k ↦ isClosed_eq
    ((lp.evalCLM ℂ _ 2 k).continuous.comp continuous_snd)
    ((continuous_const_smul _).comp
      (((inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one)).continuous.comp
        ((lp.evalCLM ℂ _ 2 k).continuous.comp continuous_fst)))

/-- The Sobolev space $`H^1` of maps with the frequencies {lean}`ω` along $`s` is complete. -/
instance [CompleteSpace F] (ω : ℕ → ℝ) : CompleteSpace (torusModeSobolev F ω) :=
  (isClosed_torusModeSobolev ω).completeSpace_coe

end Space

/-! ### Rotations of the modes -/

section Rotation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {T : ℝ}

/-- The rotation {name}`TauCeti.CircleSobolev.rotate` by {lean}`θ` of both loops of a mode. -/
def rotatePair (s : ℝ) (θ : AddCircle T) :
    WithLp 2 (CircleSobolev s F × CircleSobolev s F) →L[ℂ]
      WithLp 2 (CircleSobolev s F × CircleSobolev s F) :=
  let r : CircleSobolev s F →L[ℂ] CircleSobolev s F :=
    (rotate θ).toLinearIsometry.toContinuousLinearMap
  r.withLpProdMap 2 r

@[simp]
theorem rotatePair_apply (s : ℝ) (θ : AddCircle T)
    (y : WithLp 2 (CircleSobolev s F × CircleSobolev s F)) :
    rotatePair s θ y = WithLp.toLp 2 (rotate θ y.fst, rotate θ y.snd) := by
  simp [rotatePair]

/-- The rotation of a mode commutes with the inclusions $`H^1(F)^2 \to H^0(F)^2` relating the two
sequences of {name}`TauCeti.torusModeSobolev`, scaled by a real frequency. -/
theorem rotatePair_smul_withLpProdMap_inclusion (θ : AddCircle T) (c : ℝ)
    (y : WithLp 2 (CircleSobolev 1 F × CircleSobolev 1 F)) :
    rotatePair 0 θ (c • (inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one) y) =
      c • (inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one) (rotatePair 1 θ y) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [← Complex.coe_smul]

/-- The rotation by {lean}`θ` of every mode of an element of {lean}`TauCeti.torusModeSobolev F ω`:
the translation $`u(s, t) \mapsto u(s, t + \theta)` in the second factor. -/
def rotateMode {ω : ℕ → ℝ} (θ : AddCircle T) (x : torusModeSobolev F ω) : torusModeSobolev F ω :=
  ⟨(lp.ampliation ℕ 2 (rotatePair 1 θ) (x : 𝕏[F]).1,
      lp.ampliation ℕ 2 (rotatePair 0 θ) (x : 𝕏[F]).2), mem_torusModeSobolev_iff.2 fun k ↦ by
    rw [lp.ampliation_apply_apply, lp.ampliation_apply_apply,
      mem_torusModeSobolev_iff.1 x.property k, rotatePair_smul_withLpProdMap_inclusion]⟩

@[simp]
theorem rotateMode_fst_apply {ω : ℕ → ℝ} (θ : AddCircle T) (x : torusModeSobolev F ω) (k : ℕ) :
    (rotateMode θ x : 𝕏[F]).1 k = rotatePair 1 θ ((x : 𝕏[F]).1 k) :=
  lp.ampliation_apply_apply _ _ _

@[simp]
theorem rotateMode_snd_apply {ω : ℕ → ℝ} (θ : AddCircle T) (x : torusModeSobolev F ω) (k : ℕ) :
    (rotateMode θ x : 𝕏[F]).2 k = rotatePair 0 θ ((x : 𝕏[F]).2 k) :=
  lp.ampliation_apply_apply _ _ _

end Rotation

section Operator

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- The orbit-torus operator $`\partial s + A` on maps with the frequencies {lean}`ω` along $`s`,
for the asymptotic operator $`A \zeta = J_0 (\zeta' - S \zeta)` of a loop {lean}`S`, as a bounded
real-linear map from the Sobolev space $`H^1` of these maps ({name}`TauCeti.torusModeSobolev`) to
the corresponding $`L^2` space of mode sequences in $`H^0(F)^2`. On the mode
$`\cos(\omega_k(s), a_k) + \sin(\omega_k(s), b_k)` it acts by
$`(a_k, b_k) \mapsto (A a_k + \omega_k b_k, A b_k - \omega_k a_k)`
({forward}`TauCeti.torusModeOperator_apply_apply_eq`). -/
def torusModeOperator (ω : ℕ → ℝ) (S : C(AddCircle T, F →L[ℝ] F)) :
    torusModeSobolev F ω →L[ℝ] 𝕐[F] :=
  (lp.ampliation ℕ 2 ((I • loopOperator T S).withLpProdMap 2 (I • loopOperator T S)) ∘L
      ContinuousLinearMap.fst ℝ _ _ +
    lp.ampliation ℕ 2 ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
      ((WithLp.sndL 2 ℝ (CircleSobolev 0 F) (CircleSobolev 0 F)).prod
        (-WithLp.fstL 2 ℝ (CircleSobolev 0 F) (CircleSobolev 0 F)))) ∘L
      ContinuousLinearMap.snd ℝ _ _) ∘L
    (torusModeSobolev F ω).subtypeL.restrictScalars ℝ

/-- The operator acts on the mode {lean}`k` by
$`((a, b), (y_1, y_2)) \mapsto (A a + y_2, A b - y_1)`, where $`(y_1, y_2) = \omega_k (a, b)` in
{name}`TauCeti.torusModeSobolev`. -/
@[simp]
theorem torusModeOperator_apply_apply (ω : ℕ → ℝ) (S : C(AddCircle T, F →L[ℝ] F))
    (x : torusModeSobolev F ω) (k : ℕ) :
    torusModeOperator T ω S x k =
      WithLp.toLp 2 (I • loopOperator T S ((x : 𝕏[F]).1 k).fst + ((x : 𝕏[F]).2 k).snd,
        I • loopOperator T S ((x : 𝕏[F]).1 k).snd - ((x : 𝕏[F]).2 k).fst) := by
  simp [torusModeOperator, sub_eq_add_neg, ← WithLp.toLp_add]

/-- The operator acts on the mode {lean}`k` by
$`(a_k, b_k) \mapsto (A a_k + \omega_k b_k, A b_k - \omega_k a_k)`, where $`(a_k, b_k)` is the mode
{lean}`k` of the first sequence of {name}`TauCeti.torusModeSobolev`. -/
theorem torusModeOperator_apply_apply_eq (ω : ℕ → ℝ) (S : C(AddCircle T, F →L[ℝ] F))
    (x : torusModeSobolev F ω) (k : ℕ) :
    torusModeOperator T ω S x k = WithLp.toLp 2
      (I • loopOperator T S ((x : 𝕏[F]).1 k).fst + ω k • inclusion zero_le_one ((x : 𝕏[F]).1 k).snd,
        I • loopOperator T S ((x : 𝕏[F]).1 k).snd -
          ω k • inclusion zero_le_one ((x : 𝕏[F]).1 k).fst) := by
  rw [torusModeOperator_apply_apply, fst_snd_apply_of_mem_torusModeSobolev x.property,
    snd_snd_apply_of_mem_torusModeSobolev x.property]

/-- *Complex linearity.* If the loop operator $`L_S` commutes with multiplication by complex
scalars, as for a constant complex scalar loop, so does the operator $`\partial s + A` on the modes,
the complex structure of $`H^1` and $`L^2` acting by $`J_0`. -/
theorem torusModeOperator_apply_smul (ω : ℕ → ℝ) {S : C(AddCircle T, F →L[ℝ] F)}
    (hS : ∀ (c : ℂ) (a : CircleSobolev 1 F), loopOperator T S (c • a) = c • loopOperator T S a)
    (c : ℂ) (x : torusModeSobolev F ω) :
    torusModeOperator T ω S (c • x) = c • torusModeOperator T ω S x := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [FunLike.coe_smul, Pi.smul_apply, torusModeOperator_apply_apply,
    torusModeOperator_apply_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [hS, smul_comm c I, smul_add, smul_sub]

/-- *The reference operator is complex linear.* For $`S = 0` the operator
$`\partial s + J_0 \partial t` commutes with multiplication by complex scalars, the complex
structure of $`H^1` and $`L^2` acting by $`J_0`. -/
theorem torusModeOperator_zero_apply_smul (ω : ℕ → ℝ) (c : ℂ) (x : torusModeSobolev F ω) :
    torusModeOperator T ω 0 (c • x) = c • torusModeOperator T ω 0 x :=
  torusModeOperator_apply_smul T ω (fun c a ↦ by simp) c x

/-- *The reference operator as a complex-linear map.* For $`S = 0` the operator
$`\partial s + J_0 \partial t` is the restriction of scalars of a bounded complex-linear map, for
the complex structures of $`H^1` and $`L^2` given by $`J_0`. -/
theorem exists_restrictScalars_eq_torusModeOperator_zero (ω : ℕ → ℝ) :
    ∃ L : torusModeSobolev F ω →L[ℂ] 𝕐[F], L.restrictScalars ℝ = torusModeOperator T ω 0 :=
  ⟨{ toFun := torusModeOperator T ω 0
     map_add' := map_add _
     map_smul' := torusModeOperator_zero_apply_smul T ω
     cont := (torusModeOperator T ω 0).continuous }, rfl⟩

/-- *Continuous dependence on the loop.* The operator $`\partial s + A` on maps with the frequencies
{lean}`ω` along $`s` depends continuously, in operator norm, on the loop $`S` with its uniform norm.
-/
theorem continuous_torusModeOperator (ω : ℕ → ℝ) :
    Continuous (torusModeOperator (F := F) T ω) := by
  have hpair : Continuous fun S : C(AddCircle T, F →L[ℝ] F) ↦
      (I • loopOperator T S).withLpProdMap 2 (I • loopOperator T S) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1)
      (f := fun f : CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F ↦ f.withLpProdMap 2 f)
      fun f g ↦ ?_).continuous.comp ((continuous_loopOperator T).const_smul I)
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.withLpProdMap_sub,
      ContinuousLinearMap.norm_withLpProdMap, max_self, NNReal.coe_one, one_mul]
  exact ((((lp.ampliation ℕ 2).continuous.comp hpair).clm_comp continuous_const).add
    continuous_const).clm_comp continuous_const

/-- *Rotation equivariance.* For a loop {lean}`S` invariant under the rotation by {lean}`θ`, the
orbit-torus operator commutes with the rotation by {lean}`θ` of every mode
({name}`TauCeti.rotateMode`). -/
theorem torusModeOperator_rotateMode {ω : ℕ → ℝ} {θ : AddCircle T}
    {S : C(AddCircle T, F →L[ℝ] F)} (hS : ∀ t, S (t + θ) = S t) (x : torusModeSobolev F ω)
    (k : ℕ) :
    torusModeOperator T ω S (rotateMode θ x) k = rotatePair 0 θ (torusModeOperator T ω S x k) := by
  rw [torusModeOperator_apply_apply_eq, torusModeOperator_apply_apply_eq]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [← Complex.coe_smul, loopOperator_rotate_of_invariant T hS]

/-- The inclusion of a subspace {lean}`V ≤ TauCeti.torusModeSobolev F ω` of the ambient space of
pairs of mode sequences into {lean}`TauCeti.torusModeSobolev F ω`. -/
private def inclusionTorusModeSobolev {ω : ℕ → ℝ} {V : Submodule ℂ 𝕏[F]}
    (hV : V ≤ torusModeSobolev F ω) : V →L[ℂ] torusModeSobolev F ω :=
  V.subtypeL.codRestrict _ fun x ↦ hV x.property

omit hT [FiniteDimensional ℂ F] in
@[simp]
private theorem inclusionTorusModeSobolev_apply {ω : ℕ → ℝ} {V : Submodule ℂ 𝕏[F]}
    (hV : V ≤ torusModeSobolev F ω) (x : V) :
    inclusionTorusModeSobolev hV x = Submodule.inclusion hV x :=
  (rfl)

/-- *The orbit-torus operator on an invariant subspace.* The restriction of
{lean}`TauCeti.torusModeOperator T ω S` to a subspace {lean}`V ≤ TauCeti.torusModeSobolev F ω` of
the ambient space of pairs of mode sequences, with values in a subspace {lean}`W` of the $`L^2` mode
sequences, given that the operator maps {lean}`V` into {lean}`W`. The skew-cover operators
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SkewCover")}`TauCeti.skewTorusModeOperator`)
are such restrictions. -/
def restrictTorusModeOperator {ω : ℕ → ℝ} {V : Submodule ℂ 𝕏[F]}
    (hV : V ≤ torusModeSobolev F ω) (W : Submodule ℂ 𝕐[F]) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ x : V, torusModeOperator T ω S (Submodule.inclusion hV x) ∈ W) : V →L[ℝ] W :=
  (torusModeOperator T ω S ∘L (inclusionTorusModeSobolev hV).restrictScalars ℝ).codRestrictOfTower
    hS

@[simp]
theorem coe_restrictTorusModeOperator_apply {ω : ℕ → ℝ} {V : Submodule ℂ 𝕏[F]}
    (hV : V ≤ torusModeSobolev F ω) (W : Submodule ℂ 𝕐[F]) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ x : V, torusModeOperator T ω S (Submodule.inclusion hV x) ∈ W) (x : V) :
    (restrictTorusModeOperator T hV W S hS x : 𝕐[F]) =
      torusModeOperator T ω S (Submodule.inclusion hV x) :=
  ContinuousLinearMap.coe_codRestrictOfTower_apply _ _ x

/-- *Continuous dependence on the loop.* Among the loops $`S` satisfying a condition {lean}`P` on
$`S` under which the operator maps {lean}`V` into {lean}`W`, the restriction of the orbit-torus
operator depends continuously, in operator norm, on the loop with its uniform norm. -/
theorem continuous_restrictTorusModeOperator {ω : ℕ → ℝ} {V : Submodule ℂ 𝕏[F]}
    (hV : V ≤ torusModeSobolev F ω) (W : Submodule ℂ 𝕐[F])
    {P : C(AddCircle T, F →L[ℝ] F) → Prop}
    (hP : ∀ S, P S → ∀ x : V, torusModeOperator T ω S (Submodule.inclusion hV x) ∈ W) :
    Continuous fun S : {S // P S} ↦
      restrictTorusModeOperator T hV W S.val (hP S.val S.property) := by
  -- Composed with the inclusion of the target into `L²`, which induces the topology of the
  -- operators, the operator is `∂s + A` composed with the inclusion of the domain.
  refine (ContinuousLinearMap.isInducing_postcomp (E := V) (σ := RingHom.id ℝ)
    (W.subtypeL.restrictScalars ℝ) Topology.IsInducing.subtypeVal).continuous_iff.2 ?_
  have h : (fun S : {S // P S} ↦ (W.subtypeL.restrictScalars ℝ).comp
      (restrictTorusModeOperator T hV W S.val (hP S.val S.property))) = fun S ↦
      (torusModeOperator T ω S.val).comp ((inclusionTorusModeSobolev hV).restrictScalars ℝ) :=
    funext fun S ↦ ContinuousLinearMap.ext fun x ↦ by simp
  rw [Function.comp_def, h]
  exact (ContinuousLinearMap.precomp _
    ((inclusionTorusModeSobolev hV).restrictScalars ℝ)).continuous.comp
      ((continuous_torusModeOperator T ω).comp continuous_subtypeVal)

/-- *Invertibility of the restriction.* If the orbit-torus operator is invertible and every $`x` it
maps into {lean}`W` lies in {lean}`V`, its restriction to {lean}`V` with values in {lean}`W` is
invertible: its inverse maps {lean}`W` into {lean}`V`. -/
theorem isInvertible_restrictTorusModeOperator {ω : ℕ → ℝ} {V : Submodule ℂ 𝕏[F]}
    (hV : V ≤ torusModeSobolev F ω) (W : Submodule ℂ 𝕐[F]) {S : C(AddCircle T, F →L[ℝ] F)}
    (hS : ∀ x : V, torusModeOperator T ω S (Submodule.inclusion hV x) ∈ W)
    (hD : (torusModeOperator T ω S).IsInvertible)
    (hW : ∀ x, torusModeOperator T ω S x ∈ W → (x : 𝕏[F]) ∈ V) :
    (restrictTorusModeOperator T hV W S hS).IsInvertible :=
  hD.codRestrictOfTower_comp (fun _ ↦ rfl) _ hW

end Operator

section Inner

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-! ### One mode -/

/-- *The energy identity of one mode.* For an infinitesimally symplectic loop {lean}`S`, the
asymptotic operator $`A = J_0 (d/dt - S)` is symmetric, so the cross terms cancel in
$`\|A a + \omega b\|^2 + \|A b - \omega a\|^2 = \|A a\|^2 + \|A b\|^2 + \omega^2 (\|a\|^2 + \|b\|^2)`,
the norms of $`a, b` being taken in $`H^0`. -/
private theorem norm_sq_add_norm_sq_mode (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) (ω : ℝ)
    (a b : CircleSobolev 1 F) :
    ‖I • loopOperator T S a + ω • inclusion zero_le_one b‖ ^ 2 +
        ‖I • loopOperator T S b - ω • inclusion zero_le_one a‖ ^ 2 =
      ‖loopOperator T S a‖ ^ 2 + ‖loopOperator T S b‖ ^ 2 +
        ω ^ 2 * (‖inclusion (E := F) zero_le_one a‖ ^ 2 +
          ‖inclusion (E := F) zero_le_one b‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (inclusion zero_le_one a), ← real_inner_I_smul_loopOperator_comm T S hS a b,
    norm_smul, norm_smul, norm_smul, norm_smul, norm_I]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- *The estimate of one mode.* If $`\|S t\| \le M` for every $`t` and $`\omega_0 \le |\omega|` with
$`\omega_0 > 0`, the $`H^1` norms of $`a, b` are bounded by the mode
$`(A a + \omega b, A b - \omega a)` of the operator, with a constant depending only on {lean}`T`,
{lean}`M` and {lean}`ω₀`. -/
private theorem norm_sq_add_norm_sq_le_mode (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {M ω₀ ω : ℝ}
    (hM : ∀ t, ‖S t‖ ≤ M) (hω₀ : 0 < ω₀) (hω : ω₀ ≤ |ω|) (a b : CircleSobolev 1 F) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ((2 + 4 * (T / (2 * π)) ^ 2 * M ^ 2) / ω₀ ^ 2 + 4 * (T / (2 * π)) ^ 2) *
      (‖I • loopOperator T S a + ω • inclusion zero_le_one b‖ ^ 2 +
        ‖I • loopOperator T S b - ω • inclusion zero_le_one a‖ ^ 2) := by
  rw [norm_sq_add_norm_sq_mode T S hS]
  set c := T / (2 * π) with hc
  set p := ‖inclusion (E := F) zero_le_one a‖ ^ 2 + ‖inclusion (E := F) zero_le_one b‖ ^ 2
  set q := ‖loopOperator T S a‖ ^ 2 + ‖loopOperator T S b‖ ^ 2
  -- Each `H¹` norm is controlled by `A` and the `H⁰` norm.
  have hab (d : CircleSobolev 1 F) : ‖d‖ ^ 2 ≤ (2 + 4 * c ^ 2 * M ^ 2) *
      ‖inclusion (E := F) zero_le_one d‖ ^ 2 + 4 * c ^ 2 * ‖loopOperator T S d‖ ^ 2 := by
    have h := norm_sq_le_of_loopOperator T hM d
    rw [← hc] at h
    set ι := ‖inclusion (E := F) zero_le_one d‖
    set L := ‖loopOperator T S d‖
    have h1 : (L + M * ι) ^ 2 ≤ 2 * L ^ 2 + 2 * M ^ 2 * ι ^ 2 := by
      nlinarith [sq_nonneg (L - M * ι)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * c ^ 2 by positivity)
    linarith
  have hp : p ≤ (q + ω ^ 2 * p) / ω₀ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : ω₀ ^ 2 ≤ ω ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ hω₀.le hω 2
    nlinarith [show 0 ≤ p by positivity, show 0 ≤ q by positivity]
  have hq : q ≤ q + ω ^ 2 * p := le_add_of_nonneg_right (by positivity)
  calc ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (2 + 4 * c ^ 2 * M ^ 2) * p + 4 * c ^ 2 * q := by
        linarith [hab a, hab b]
    _ ≤ (2 + 4 * c ^ 2 * M ^ 2) * ((q + ω ^ 2 * p) / ω₀ ^ 2) + 4 * c ^ 2 * (q + ω ^ 2 * p) := by
        gcongr
    _ = _ := by ring

/-! ### The a priori estimate -/

/-- The constant of the a priori estimate of {name}`TauCeti.torusModeOperator` on a mode, for
frequencies of absolute value at least {lean}`ω₀` and loops of uniform norm at most {lean}`M`. -/
private def modeConstant (ω₀ M : ℝ) : ℝ :=
  (2 + 4 * (T / (2 * π)) ^ 2 * M ^ 2) / ω₀ ^ 2 + 4 * (T / (2 * π)) ^ 2

/-- The a priori estimate of one mode $`y = (a, b)` of frequency {lean}`ω`,
$`\omega_0 \le |\omega|`: both {lean}`y` in $`H^1(F)^2` and $`\omega y` in $`H^0(F)^2` are bounded
by the mode $`z = (A a + \omega b, A b - \omega a)` of the operator. -/
private theorem norm_le_mode {ω₀ : ℝ} (hω₀ : 0 < ω₀) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {M ω : ℝ}
    (hM : ∀ t, ‖S t‖ ≤ M) (hω : ω₀ ≤ |ω|)
    {y : WithLp 2 (CircleSobolev 1 F × CircleSobolev 1 F)}
    {z : WithLp 2 (CircleSobolev 0 F × CircleSobolev 0 F)}
    (hz₁ : I • loopOperator T S y.fst + ω • inclusion zero_le_one y.snd = z.fst)
    (hz₂ : I • loopOperator T S y.snd - ω • inclusion zero_le_one y.fst = z.snd) :
    ‖y‖ ≤ √(modeConstant T ω₀ M) * ‖z‖ ∧
      ‖ω • (inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one) y‖ ≤ ‖z‖ := by
  have hz : ‖z‖ ^ 2 = ‖I • loopOperator T S y.fst + ω • inclusion zero_le_one y.snd‖ ^ 2 +
      ‖I • loopOperator T S y.snd - ω • inclusion zero_le_one y.fst‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, hz₁, hz₂]
  have hK : 0 ≤ modeConstant T ω₀ M := by unfold modeConstant; positivity
  constructor
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hK, hz, WithLp.prod_norm_sq_eq_of_L2]
    unfold modeConstant
    exact norm_sq_add_norm_sq_le_mode T S hS hM hω₀ hω _ _
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hz, norm_sq_add_norm_sq_mode T S hS, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [ContinuousLinearMap.withLpProdMap_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [sq_nonneg ‖loopOperator T S y.fst‖, sq_nonneg ‖loopOperator T S y.snd‖]

/-- The a priori estimate of {name}`TauCeti.torusModeOperator`, mode by mode. -/
private theorem norm_apply_le_mode {ω : ℕ → ℝ} {ω₀ : ℝ} (hω₀ : 0 < ω₀) (hω : ∀ k, ω₀ ≤ |ω k|)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {M : ℝ}
    (hM : ∀ t, ‖S t‖ ≤ M) (x : torusModeSobolev F ω) (k : ℕ) :
    ‖(x : 𝕏[F]).1 k‖ ≤ √(modeConstant T ω₀ M) * ‖torusModeOperator T ω S x k‖ ∧
      ‖(x : 𝕏[F]).2 k‖ ≤ ‖torusModeOperator T ω S x k‖ := by
  have hD := torusModeOperator_apply_apply_eq T ω S x k
  rw [mem_torusModeSobolev_iff.1 x.property k]
  exact norm_le_mode T hω₀ S hS hM (hω k) (congrArg WithLp.fst hD).symm
    (congrArg WithLp.snd hD).symm

/-- *The a priori estimate.* Let the frequencies satisfy $`\omega_0 \le |\omega_k|` for some
$`\omega_0 > 0`. For a bound {lean}`M`, there is a constant $`C` such that
$`\|x\| \le C \|(\partial s + A) x\|` for every $`x` in the Sobolev space $`H^1` of maps with the
frequencies {lean}`ω` along $`s`, for the asymptotic operator $`A` of every infinitesimally
symplectic loop $`S` with $`\|S t\| \le M` for all $`t`. In particular $`\partial s + A` is
injective with closed range. -/
theorem exists_forall_norm_le_mul_norm_torusModeOperator {ω : ℕ → ℝ} {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hω : ∀ k, ω₀ ≤ |ω k|) (M : ℝ) :
    ∃ C, ∀ S : C(AddCircle T, F →L[ℝ] F),
      (∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) → (∀ t, ‖S t‖ ≤ M) →
        ∀ x, ‖x‖ ≤ C * ‖torusModeOperator T ω S x‖ := by
  refine ⟨√(modeConstant T ω₀ M) + 1, fun S hS hM x ↦ ?_⟩
  have hx₁ : ‖(x : 𝕏[F]).1‖ ≤ √(modeConstant T ω₀ M) * ‖torusModeOperator T ω S x‖ := by
    rw [← abs_of_nonneg (Real.sqrt_nonneg (modeConstant T ω₀ M)), ← Real.norm_eq_abs, ← norm_smul]
    refine lp.norm_mono two_ne_zero fun k ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (norm_apply_le_mode T hω₀ hω S hS hM x k).1
  have hx₂ : ‖(x : 𝕏[F]).2‖ ≤ ‖torusModeOperator T ω S x‖ :=
    lp.norm_mono two_ne_zero fun k ↦ (norm_apply_le_mode T hω₀ hω S hS hM x k).2
  rw [← Submodule.norm_coe, Prod.norm_def, add_mul, one_mul]
  exact max_le (hx₁.trans (le_add_of_nonneg_right (norm_nonneg _)))
    (hx₂.trans (le_add_of_nonneg_left (by positivity)))

/-! ### The complex-linear reference operator -/

/-- *The modes of the reference operator are onto.* For $`S = 0` and $`\omega \ne 0` every pair
$`(z_1, z_2)` in $`H^0(F)^2` is $`(J_0 a' + \omega b, J_0 b' - \omega a)` for some
$`a, b \in H^1(F)`: in the variables $`u = a + J_0 b` and $`v = a - J_0 b` the equations decouple
into $`J_0 (u' - \omega u) = z_1 + J_0 z_2` and $`J_0 (v' + \omega v) = z_1 - J_0 z_2`, and
$`\zeta \mapsto \zeta' \pm \omega \zeta` is a bijection $`H^1 \to H^0`. -/
private theorem exists_mode_eq_of_zero {ω : ℝ} (hω : ω ≠ 0) (z₁ z₂ : CircleSobolev 0 F) :
    ∃ a b : CircleSobolev 1 F, I • loopOperator T 0 a + ω • inclusion zero_le_one b = z₁ ∧
      I • loopOperator T 0 b - ω • inclusion zero_le_one a = z₂ := by
  obtain ⟨u, hu⟩ := (bijective_derivative_add_smul_inclusion (E := F) T
    (show (0 : ℝ) + 1 = 1 by norm_num) (c := ((-ω : ℝ) : ℂ)) (by simpa using hω)).2
      ((-I) • (z₁ + I • z₂))
  obtain ⟨v, hv⟩ := (bijective_derivative_add_smul_inclusion (E := F) T
    (show (0 : ℝ) + 1 = 1 by norm_num) (c := (ω : ℂ)) (by simpa using hω)).2
      ((-I) • (z₁ - I • z₂))
  simp only [add_apply, smul_apply] at hu hv
  refine ⟨(1 / 2 : ℂ) • (u + v), (I / 2) • (v - u), ?_, ?_⟩ <;>
  · simp only [loopOperator_zero, ContinuousLinearMap.coe_restrictScalars', map_add, map_sub,
      map_smul, ← Complex.coe_smul]
    rw [eq_sub_of_add_eq hu, eq_sub_of_add_eq hv]
    -- Compare the coefficients of `z₁`, `z₂`, `u` and `v`, which agree since `I ^ 2 = -1`.
    match_scalars <;> grind [I_sq]

/-- *The reference operator is onto.* Let the frequencies satisfy $`\omega_0 \le |\omega_k|` for
some $`\omega_0 > 0`. For $`S = 0` the operator $`\partial s + J_0 \partial t` maps the Sobolev
space $`H^1` of maps with the frequencies {lean}`ω` along $`s` onto the corresponding $`L^2` space.
-/
theorem surjective_torusModeOperator_zero {ω : ℕ → ℝ} {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hω : ∀ k, ω₀ ≤ |ω k|) :
    Function.Surjective (torusModeOperator (F := F) T ω 0) := by
  intro z
  choose a b hab using fun k : ℕ ↦
    exists_mode_eq_of_zero T (abs_pos.1 (hω₀.trans_le (hω k))) (z k).fst (z k).snd
  have hzero : ∀ t v w, (inner ℂ ((0 : C(AddCircle T, F →L[ℝ] F)) t v) w).im +
      (inner ℂ v ((0 : C(AddCircle T, F →L[ℝ] F)) t w)).im = 0 := by simp
  -- The mode estimate for `S = 0` puts the solutions in `H¹`, with square-summable norms.
  have hmode (k : ℕ) := norm_le_mode T hω₀ 0 hzero (M := 0) (fun _ ↦ by simp)
    (hω k) (y := WithLp.toLp 2 (a k, b k)) (hab k).1 (hab k).2
  have h₁ (k : ℕ) : ‖WithLp.toLp 2 (a k, b k)‖ ≤ ‖(√(modeConstant T ω₀ 0) • ⇑z) k‖ := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (hmode k).1
  set x₁ : ℓ²(ℕ, WithLp 2 (CircleSobolev 1 F × CircleSobolev 1 F)) :=
    ⟨fun k ↦ WithLp.toLp 2 (a k, b k), ((lp.memℓp z).const_smul _).mono' h₁⟩
  have h₂ (k : ℕ) : ‖ω k •
      (inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one) (x₁ k)‖ ≤ ‖z k‖ :=
    (hmode k).2
  set x₂ : ℓ²(ℕ, WithLp 2 (CircleSobolev 0 F × CircleSobolev 0 F)) :=
    ⟨fun k ↦ ω k • (inclusion zero_le_one).withLpProdMap 2 (inclusion zero_le_one) (x₁ k),
      (lp.memℓp z).mono' h₂⟩
  refine ⟨⟨(x₁, x₂), fun k ↦ rfl⟩, lp.ext (funext fun k ↦ ?_)⟩
  rw [torusModeOperator_apply_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simpa [x₁, x₂] using (hab k).1
  · simpa [x₁, x₂] using (hab k).2

/-! ### Invertibility -/

/-- *Invertibility along the homotopy to the complex-linear reference.* Let the frequencies satisfy
$`\omega_0 \le |\omega_k|` for some $`\omega_0 > 0`. For every infinitesimally symplectic loop
{lean}`S`, the orbit-torus operator $`\partial s + A`, $`A \zeta = J_0 (\zeta' - S \zeta)`, is
invertible from the Sobolev space $`H^1` of maps with the frequencies {lean}`ω` along $`s` onto the
corresponding $`L^2` space. Since $`\tau \cdot S` is again infinitesimally symplectic, every
operator of the path $`\tau \mapsto \partial s + J_0 (\partial t - \tau S)`, $`\tau \in [0, 1]`, is
invertible; the path is continuous ({name}`TauCeti.continuous_torusModeOperator`) and starts at the
complex-linear operator $`\partial s + J_0 \partial t`
({name}`TauCeti.torusModeOperator_zero_apply_smul`). -/
theorem isInvertible_torusModeOperator {ω : ℕ → ℝ} {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hω : ∀ k, ω₀ ≤ |ω k|) (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (torusModeOperator T ω S).IsInvertible := by
  -- The method of continuity along `τ ↦ τ • S`, from the a priori estimate, uniform along the
  -- path, and surjectivity at `τ = 0`.
  obtain ⟨C, hC⟩ := exists_forall_norm_le_mul_norm_torusModeOperator (F := F) T hω₀ hω ‖S‖
  have hL : ContinuousOn (fun τ : ℝ ↦ torusModeOperator T ω (τ • S)) (Set.Icc 0 1) :=
    ((continuous_torusModeOperator T ω).comp (continuous_id.smul continuous_const)).continuousOn
  have hτ (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (t : AddCircle T) : ‖(τ • S) t‖ ≤ ‖S‖ := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩) (S.norm_coe_le_norm t)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h0 : Function.Surjective (torusModeOperator T ω ((0 : ℝ) • S)) := by
    rw [zero_smul ℝ S]
    exact surjective_torusModeOperator_zero T hω₀ hω
  have h := isPreconnected_Icc.isInvertible_of_forall_norm_le hL
    (fun τ hτ' x ↦ hC (τ • S) (inner_smul_apply_im_add_inner_smul_apply_im_eq_zero T S hS τ)
      (hτ τ hτ') x)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) h0
  rwa [one_smul ℝ S] at h

/-! ### Maps antiperiodic or periodic along the circle factor -/

/-- The frequencies $`\omega_k = (2k + 1)\pi/\mathcal{l}` along $`s` of the modes of maps
antiperiodic of antiperiod {lean}`ℓ` in $`s`. -/
def antiperiodicModeFrequency (ℓ : ℝ) (k : ℕ) : ℝ :=
  (2 * k + 1) * π / ℓ

@[simp]
theorem antiperiodicModeFrequency_apply (ℓ : ℝ) (k : ℕ) :
    antiperiodicModeFrequency ℓ k = (2 * k + 1) * π / ℓ :=
  (rfl)

theorem antiperiodicModeFrequency_def (ℓ : ℝ) :
    antiperiodicModeFrequency ℓ = fun k : ℕ ↦ (2 * k + 1) * π / ℓ :=
  (rfl)

/-- The frequencies $`\omega_k = 2(k + 1)\pi/\mathcal{l}` along $`s` of the modes of maps periodic
of period {lean}`ℓ` in $`s` with no $`s`-independent part. -/
-- Named sequences: with an anonymous function such as `fun k ↦ 2 * (k + 1) * π / ℓ` in the types
-- of the determinant lines of the operators on invariant subspaces, as for
-- `TauCeti.skewTorusOperator`, elaboration unfolds the invariant subspaces and times out.
def periodicModeFrequency (ℓ : ℝ) (k : ℕ) : ℝ :=
  2 * (k + 1) * π / ℓ

@[simp]
theorem periodicModeFrequency_apply (ℓ : ℝ) (k : ℕ) :
    periodicModeFrequency ℓ k = 2 * (k + 1) * π / ℓ :=
  (rfl)

theorem periodicModeFrequency_def (ℓ : ℝ) :
    periodicModeFrequency ℓ = fun k : ℕ ↦ 2 * (k + 1) * π / ℓ :=
  (rfl)

/-- The frequency $`\pi / |\mathcal{l}|` bounds every frequency $`c \pi / \mathcal{l}` with
$`1 \le c`, in particular the antiperiodic frequencies $`(2k + 1)\pi/\mathcal{l}` and the nonzero
periodic frequencies $`2(k + 1)\pi/\mathcal{l}`. -/
private theorem div_le_abs_mul_div {ℓ : ℝ} (hℓ : ℓ ≠ 0) {c : ℝ} (hc : 1 ≤ c) :
    π / |ℓ| ≤ |c * π / ℓ| := by
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * π)]
  have := abs_pos.2 hℓ
  gcongr
  nlinarith [Real.pi_pos]

/-- *The orbit-torus operator on maps antiperiodic in $`s`.* For $`\mathcal{l} \ne 0` and every
infinitesimally symplectic loop {lean}`S`, the operator $`\partial s + A` on the maps antiperiodic
of antiperiod {lean}`ℓ` in $`s`, whose frequencies are $`\omega_k = (2k + 1)\pi/\mathcal{l}`
({lean}`TauCeti.antiperiodicModeFrequency ℓ`), is invertible. This holds along the whole path
$`\tau \mapsto \partial s + J_0 (\partial t - \tau S)` to the complex-linear operator
$`\partial s + J_0 \partial t`, which is the reference for the orientation of the determinant lines
of the two orbit-torus operators twisted along the circle factor. -/
theorem isInvertible_torusModeOperator_antiperiodic {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (torusModeOperator T (antiperiodicModeFrequency ℓ) S).IsInvertible :=
  isInvertible_torusModeOperator T (div_pos Real.pi_pos (abs_pos.2 hℓ))
    (fun k ↦ by
      rw [antiperiodicModeFrequency_apply]
      exact div_le_abs_mul_div hℓ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) S hS

/-- *The orbit-torus operator on the nonconstant modes of maps periodic in $`s`.* For
$`\mathcal{l} \ne 0` and every infinitesimally symplectic loop {lean}`S`, the operator
$`\partial s + A` on the maps periodic of period {lean}`ℓ` in $`s` with no $`s`-independent part,
whose frequencies are $`\omega_k = 2(k + 1)\pi/\mathcal{l}`
({lean}`TauCeti.periodicModeFrequency ℓ`), is invertible. So on maps periodic in $`s` the operator
is determined, up to an invertible summand, by the asymptotic operator $`A` acting on the
$`s`-independent mode. -/
theorem isInvertible_torusModeOperator_periodic {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (S : C(AddCircle T, F →L[ℝ] F))
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    (torusModeOperator T (periodicModeFrequency ℓ) S).IsInvertible :=
  isInvertible_torusModeOperator T (div_pos Real.pi_pos (abs_pos.2 hℓ))
    (fun k ↦ by
      rw [periodicModeFrequency_apply]
      exact div_le_abs_mul_div hℓ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) S hS

end Inner

end TauCeti
