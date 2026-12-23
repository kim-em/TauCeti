/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The rank-one quadratic endomorphism of the Seiberg–Witten equations

For a vector $`\psi` of a complex inner product space $`E`, set
$`Q_0(\psi) = \psi\psi^* - (\|\psi\|^2 / 2) \operatorname{Id}`, where $`\psi\psi^*` is
{name}`InnerProductSpace.rankOne` over ℂ applied to ψ and ψ, the map
$`v \mapsto \langle \psi, v \rangle \psi`. When $`E` has complex dimension two (a fibre of the
positive half-spinor bundle of a $`\mathrm{Spin}^c` four-manifold), $`Q_0(\psi)` is the trace-free
part of $`\psi\psi^*`, and the Seiberg–Witten curvature equation reads $`C(F_A^+) = Q_0(\psi)`,
where $`C` is Clifford multiplication by self-dual two-forms.

This file proves the pointwise algebra and calculus of $`Q_0` needed by the nonlinear analysis of
the equations. The map $`Q_0` is real-quadratic but not complex-linear, so its polarization and its
derivative are only real-linear.

## Main definitions

* {forward}`TauCeti.SeibergWitten.quadraticEnd` ψ: the endomorphism
  $`Q_0(\psi) = \psi\psi^* - (\|\psi\|^2 / 2) \operatorname{Id}`.
* {forward}`TauCeti.SeibergWitten.quadraticEndPolar`: its real polarization
  $`B(\psi, \varphi) = \varphi\psi^* + \psi\varphi^* - \operatorname{Re}\langle \psi, \varphi \rangle \operatorname{Id}`,
  as a continuous real-bilinear map.

## Main results

* {forward (full := TauCeti.SeibergWitten.trace_quadraticEnd)}`trace_quadraticEnd`: $`Q_0(\psi)` is
  trace free when $`E` has complex dimension two.
* {forward (full := TauCeti.SeibergWitten.isSelfAdjoint_quadraticEnd)}`isSelfAdjoint_quadraticEnd`:
  $`Q_0(\psi)` is self-adjoint.
* {forward (full := TauCeti.SeibergWitten.quadraticEnd_apply_self)}`quadraticEnd_apply_self`:
  $`Q_0(\psi) \psi = (\|\psi\|^2 / 2) \psi`.
* {forward (full := TauCeti.SeibergWitten.quadraticEnd_smul)}`quadraticEnd_smul`,
  {forward (full := TauCeti.SeibergWitten.quadraticEnd_smul_of_norm_eq_one)}`quadraticEnd_smul_of_norm_eq_one`:
  $`Q_0(c \psi) = |c|^2 Q_0(\psi)`; in particular $`Q_0` is invariant under unit phases.
* {forward (full := TauCeti.SeibergWitten.quadraticEnd_linearIsometryEquiv_apply)}`quadraticEnd_linearIsometryEquiv_apply`:
  $`Q_0(U \psi) = U Q_0(\psi) U^{-1}` for a unitary isomorphism $`U`.
* {forward (full := TauCeti.SeibergWitten.quadraticEnd_add)}`quadraticEnd_add`:
  $`Q_0(\psi + \varphi) = Q_0(\psi) + Q_0(\varphi) + B(\psi, \varphi)`.
* {forward (full := TauCeti.SeibergWitten.trace_quadraticEndPolar)}`trace_quadraticEndPolar`,
  {forward (full := TauCeti.SeibergWitten.isSelfAdjoint_quadraticEndPolar)}`isSelfAdjoint_quadraticEndPolar`:
  like $`Q_0(\psi)`, every $`B(\psi, \varphi)` is trace free in complex dimension two and
  self-adjoint.
* {forward (full := TauCeti.SeibergWitten.norm_quadraticEnd_apply)}`norm_quadraticEnd_apply`,
  {forward (full := TauCeti.SeibergWitten.norm_quadraticEnd)}`norm_quadraticEnd`: $`Q_0(\psi)` is
  $`\|\psi\|^2 / 2` times an isometry, so its operator norm is $`\|\psi\|^2 / 2`; in particular
  $`Q_0(\psi) = 0` only for $`\psi = 0`.
* {forward (full := TauCeti.SeibergWitten.norm_quadraticEndPolar_le)}`norm_quadraticEndPolar_le`,
  {forward (full := TauCeti.SeibergWitten.norm_quadraticEnd_sub_le)}`norm_quadraticEnd_sub_le`:
  $`\|B(\psi, \varphi)\| \le \|\psi\| \|\varphi\|` and
  $`\|Q_0(\psi) - Q_0(\varphi)\| \le \|\psi - \varphi\| (\|\psi\| + \|\varphi\|) / 2`.
* {forward (full := TauCeti.SeibergWitten.hasFDerivAt_quadraticEnd)}`hasFDerivAt_quadraticEnd`: the
  real Fréchet derivative of $`Q_0` at $`\psi` is $`B(\psi, \cdot)`, that is
  $`DQ_0|_\psi(\varphi) = \varphi\psi^* + \psi\varphi^* - \operatorname{Re}\langle \psi, \varphi \rangle \operatorname{Id}`.
* {forward (full := TauCeti.SeibergWitten.quadraticEndPolar_smul_self)}`quadraticEndPolar_smul_self`:
  $`B(\psi, c \psi) = 2 \operatorname{Re}(c) Q_0(\psi)`, so the derivative kills the infinitesimal
  gauge directions $`\xi \psi` with $`\xi` imaginary.
* {forward (full := TauCeti.SeibergWitten.quadraticEndPolar_I_smul_left)}`quadraticEndPolar_I_smul_left`:
  $`B(i \psi, \varphi) = -B(\psi, i \varphi)`.

## References

* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The rank-one quadratic endomorphism
$`Q_0(\psi) = \psi\psi^* - (\|\psi\|^2 / 2) \operatorname{Id}` of a complex inner product space. In
complex dimension two this is the trace-free part of $`\psi\psi^*`. -/
def quadraticEnd (ψ : E) : E →L[ℂ] E :=
  rankOne ℂ ψ ψ - ((‖ψ‖ : ℂ) ^ 2 / 2) • ContinuousLinearMap.id ℂ E

/-- Unfolding lemma for {name}`quadraticEnd`. -/
theorem quadraticEnd_def (ψ : E) :
    quadraticEnd ψ = rankOne ℂ ψ ψ - ((‖ψ‖ : ℂ) ^ 2 / 2) • ContinuousLinearMap.id ℂ E :=
  (rfl)

/-- $`Q_0(\psi) v = \langle \psi, v \rangle \psi - (\|\psi\|^2 / 2) v`. -/
@[simp]
theorem quadraticEnd_apply (ψ v : E) :
    quadraticEnd ψ v = ⟪ψ, v⟫_ℂ • ψ - ((‖ψ‖ : ℂ) ^ 2 / 2) • v := by
  simp [quadraticEnd]

/-- $`Q_0(0) = 0`. -/
@[simp]
theorem quadraticEnd_zero : quadraticEnd (0 : E) = 0 := by
  ext; simp

/-- $`Q_0(\psi)` maps {lean}`ψ` to $`(\|\psi\|^2 / 2) \psi`; in particular a nonzero {lean}`ψ` is an
eigenvector of $`Q_0(\psi)` with eigenvalue $`\|\psi\|^2 / 2`. As a simp lemma it takes priority
over {name}`quadraticEnd_apply`, which would leave $`Q_0(\psi) \psi` as an unreduced difference. -/
@[simp high]
theorem quadraticEnd_apply_self (ψ : E) :
    quadraticEnd ψ ψ = ((‖ψ‖ : ℂ) ^ 2 / 2) • ψ := by
  simp
  module

/-- $`Q_0` is homogeneous of degree two for the real structure: $`Q_0(c \psi) = |c|^2 Q_0(\psi)`. -/
theorem quadraticEnd_smul (c : ℂ) (ψ : E) :
    quadraticEnd (c • ψ) = ‖c‖ ^ 2 • quadraticEnd ψ := by
  simp only [quadraticEnd_def, map_smul, map_smulₛₗ, smul_apply, smul_smul, Complex.conj_mul',
    norm_smul]
  push_cast
  module

/-- $`Q_0` is invariant under unit phases: $`Q_0(u \psi) = Q_0(\psi)` when $`|u| = 1`. -/
theorem quadraticEnd_smul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (ψ : E) :
    quadraticEnd (u • ψ) = quadraticEnd ψ := by
  simp [quadraticEnd_smul, hu]

/-- $`Q_0(-\psi) = Q_0(\psi)`. -/
@[simp]
theorem quadraticEnd_neg (ψ : E) : quadraticEnd (-ψ) = quadraticEnd ψ := by
  simpa using quadraticEnd_smul_of_norm_eq_one (u := -1) (by simp) ψ

/-- *$`Q_0` is natural under unitary isomorphisms*: $`Q_0(U \psi) = U Q_0(\psi) U^{-1}`. This is
what lets $`Q_0` be computed in any unitary frame of a Hermitian vector bundle. -/
theorem quadraticEnd_linearIsometryEquiv_apply {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] (U : E ≃ₗᵢ[ℂ] E') (ψ : E) :
    quadraticEnd (U ψ) = U.toContinuousLinearEquiv.conjContinuousAlgEquiv (quadraticEnd ψ) := by
  ext φ
  simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- In complex dimension two, $`Q_0(\psi)` is trace free. -/
theorem trace_quadraticEnd [FiniteDimensional ℂ E] (h₂ : Module.finrank ℂ E = 2) (ψ : E) :
    LinearMap.trace ℂ E (quadraticEnd ψ) = 0 := by
  simp [quadraticEnd_def, trace_rankOne, h₂, inner_self_eq_norm_sq_to_K]

/-- $`Q_0(\psi)` is self-adjoint. -/
theorem isSelfAdjoint_quadraticEnd [CompleteSpace E] (ψ : E) :
    IsSelfAdjoint (quadraticEnd ψ) := by
  simp [IsSelfAdjoint, quadraticEnd, star_eq_adjoint, adjoint_id]

/-- $`Q_0(\psi)` scales the norm of every vector by exactly $`\|\psi\|^2 / 2`: for $`\psi \ne 0` it
is $`\|\psi\|^2 / 2` times the reflection fixing {lean}`ψ` and negating its orthogonal complement.
-/
theorem norm_quadraticEnd_apply (ψ v : E) :
    ‖quadraticEnd ψ v‖ = ‖ψ‖ ^ 2 / 2 * ‖v‖ := by
  -- Write `Q₀(ψ) v = x - r v` with `x = ⟪ψ, v⟫ ψ` and `r = ‖ψ‖² / 2`. Since
  -- `‖x‖² = |⟪ψ, v⟫|² ‖ψ‖² = 2 r Re⟪x, v⟫`, the cross terms cancel in `‖x - r v‖²`.
  set r : ℝ := ‖ψ‖ ^ 2 / 2 with hr
  have hQ : quadraticEnd ψ v = ⟪ψ, v⟫_ℂ • ψ - r • v := by simp [hr, ← Complex.coe_smul]
  have hx : RCLike.re ⟪⟪ψ, v⟫_ℂ • ψ, v⟫_ℂ = ‖⟪ψ, v⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [hQ, @norm_sub_sq ℂ, inner_smul_right_eq_smul, RCLike.smul_re, hx, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  ring

/-- The operator norm of $`Q_0(\psi)` is at most $`\|\psi\|^2 / 2`. -/
theorem norm_quadraticEnd_le (ψ : E) : ‖quadraticEnd ψ‖ ≤ ‖ψ‖ ^ 2 / 2 :=
  opNorm_le_bound _ (by positivity) fun v ↦ (norm_quadraticEnd_apply ψ v).le

/-- The operator norm of $`Q_0(\psi)` is $`\|\psi\|^2 / 2`. -/
@[simp]
theorem norm_quadraticEnd (ψ : E) : ‖quadraticEnd ψ‖ = ‖ψ‖ ^ 2 / 2 := by
  refine le_antisymm (norm_quadraticEnd_le ψ) ?_
  rcases eq_or_ne ψ 0 with rfl | hψ
  · simp
  -- Test the operator norm against `ψ` itself.
  have := (quadraticEnd ψ).le_opNorm ψ
  rw [norm_quadraticEnd_apply] at this
  exact le_of_mul_le_mul_right this (norm_pos_iff.2 hψ)

/-- $`Q_0(\psi)` vanishes exactly when {lean}`ψ` does. -/
@[simp]
theorem quadraticEnd_eq_zero_iff {ψ : E} : quadraticEnd ψ = 0 ↔ ψ = 0 := by
  rw [← norm_eq_zero, norm_quadraticEnd]
  simp

/-- The real polarization
$`B(\psi, \varphi) = \varphi\psi^* + \psi\varphi^* - \operatorname{Re}\langle \psi, \varphi \rangle \operatorname{Id}`
of $`Q_0`, as a continuous real-bilinear map. It satisfies
$`Q_0(\psi + \varphi) = Q_0(\psi) + Q_0(\varphi) + B(\psi, \varphi)` and is the real Fréchet
derivative of $`Q_0` at $`\psi`. -/
def quadraticEndPolar : E →L[ℝ] E →L[ℝ] (E →L[ℂ] E) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun ψ φ ↦ rankOne ℂ φ ψ + rankOne ℂ ψ φ -
        ((Complex.re ⟪ψ, φ⟫_ℂ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E)
      (fun ψ ψ' φ ↦ by ext; simp [inner_add_left]; module)
      (fun r ψ φ ↦ by ext; simp [inner_smul_left, ← Complex.coe_smul]; module)
      (fun ψ φ φ' ↦ by ext; simp [inner_add_right]; module)
      (fun r ψ φ ↦ by ext; simp [inner_smul_right, ← Complex.coe_smul]; module))
    3 fun ψ φ ↦ by
      dsimp only [LinearMap.mk₂_apply]
      have := (Complex.abs_re_le_norm ⟪ψ, φ⟫_ℂ).trans (norm_inner_le_norm ψ φ)
      grw [norm_sub_le, norm_add_le, norm_smul, norm_id_le]
      simp only [norm_rankOne, Complex.norm_real, Real.norm_eq_abs]
      linarith [mul_comm ‖ψ‖ ‖φ‖]

/-- Unfolding lemma for {name}`quadraticEndPolar`. -/
theorem quadraticEndPolar_apply (ψ φ : E) :
    quadraticEndPolar ψ φ = rankOne ℂ φ ψ + rankOne ℂ ψ φ -
      ((Complex.re ⟪ψ, φ⟫_ℂ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E :=
  (rfl)

/-- $`B(\psi, \varphi) v = \langle \psi, v \rangle \varphi + \langle \varphi, v \rangle \psi
- \operatorname{Re}\langle \psi, \varphi \rangle v`.
-/
@[simp]
theorem quadraticEndPolar_apply_apply (ψ φ v : E) :
    quadraticEndPolar ψ φ v = ⟪ψ, v⟫_ℂ • φ + ⟪φ, v⟫_ℂ • ψ - ((Complex.re ⟪ψ, φ⟫_ℂ : ℝ) : ℂ) • v :=
  (rfl)

/-- The polarization of $`Q_0` is symmetric. -/
theorem quadraticEndPolar_comm (ψ φ : E) : quadraticEndPolar ψ φ = quadraticEndPolar φ ψ := by
  simp only [quadraticEndPolar_apply, add_comm (rankOne ℂ φ ψ), ← RCLike.re_to_complex,
    inner_re_symm ψ]

/-- $`B(\psi, c \psi) = 2 \operatorname{Re}(c) Q_0(\psi)`. In particular $`B(\psi, \xi \psi) = 0`
for imaginary $`\xi`: the derivative of $`Q_0` vanishes along the infinitesimal phase directions. -/
theorem quadraticEndPolar_smul_self (c : ℂ) (ψ : E) :
    quadraticEndPolar ψ (c • ψ) = (2 * c.re) • quadraticEnd ψ := by
  ext v
  -- The coefficient of `⟪ψ, v⟫ ψ` is `c + conj c = 2 Re(c)`.
  simp [inner_smul_left, inner_smul_right, ← Complex.ofReal_pow,
    eq_sub_of_add_eq' (Complex.add_conj c)]
  module

/-- The polarization of $`Q_0` restricts on the diagonal to $`2 Q_0`. -/
@[simp]
theorem quadraticEndPolar_self (ψ : E) : quadraticEndPolar ψ ψ = 2 • quadraticEnd ψ := by
  simpa [two_smul] using quadraticEndPolar_smul_self 1 ψ

/-- $`B(\psi, i \psi) = 0`: the derivative of $`Q_0` vanishes along the infinitesimal phase
direction $`i \psi`. -/
@[simp]
theorem quadraticEndPolar_I_smul_self (ψ : E) : quadraticEndPolar ψ (Complex.I • ψ) = 0 := by
  simp [quadraticEndPolar_smul_self]

/-- $`B(i \psi, \varphi) = -B(\psi, i \varphi)`: multiplication by $`i` is skew for the polarization
of $`Q_0`. -/
theorem quadraticEndPolar_I_smul_left (ψ φ : E) :
    quadraticEndPolar (Complex.I • ψ) φ = -quadraticEndPolar ψ (Complex.I • φ) := by
  ext v
  simp only [quadraticEndPolar_apply_apply, inner_smul_left, inner_smul_right, Complex.conj_I,
    neg_apply, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    smul_smul]
  module

/-- Real polarization of $`Q_0`:
$`Q_0(\psi + \varphi) = Q_0(\psi) + Q_0(\varphi) + B(\psi, \varphi)`. -/
theorem quadraticEnd_add (ψ φ : E) :
    quadraticEnd (ψ + φ) = quadraticEnd ψ + quadraticEnd φ + quadraticEndPolar ψ φ := by
  ext v
  simp [inner_add_left, ← Complex.ofReal_pow, norm_add_sq (𝕜 := ℂ)]
  module

/-- In complex dimension two, the polarization $`B(\psi, \varphi)` of $`Q_0` is trace free. -/
theorem trace_quadraticEndPolar [FiniteDimensional ℂ E] (h₂ : Module.finrank ℂ E = 2)
    (ψ φ : E) : LinearMap.trace ℂ E (quadraticEndPolar ψ φ) = 0 := by
  simp [eq_sub_of_add_eq' (quadraticEnd_add ψ φ).symm, trace_quadraticEnd h₂]

/-- The polarization $`B(\psi, \varphi)` of $`Q_0` is self-adjoint. -/
theorem isSelfAdjoint_quadraticEndPolar [CompleteSpace E] (ψ φ : E) :
    IsSelfAdjoint (quadraticEndPolar ψ φ) := by
  rw [eq_sub_of_add_eq' (quadraticEnd_add ψ φ).symm]
  exact (isSelfAdjoint_quadraticEnd _).sub
    ((isSelfAdjoint_quadraticEnd _).add (isSelfAdjoint_quadraticEnd _))

/-- $`B(\psi - \varphi, \psi + \varphi) = 2 (Q_0(\psi) - Q_0(\varphi))`. -/
theorem quadraticEndPolar_sub_add (ψ φ : E) :
    quadraticEndPolar (ψ - φ) (ψ + φ) = 2 • (quadraticEnd ψ - quadraticEnd φ) := by
  rw [map_sub, map_add, sub_apply, sub_apply, quadraticEndPolar_self, quadraticEndPolar_self,
    quadraticEndPolar_comm φ ψ]
  abel

/-- The polarization of $`Q_0` satisfies $`\|B(\psi, \varphi)\| \le \|\psi\| \|\varphi\|`. -/
theorem norm_quadraticEndPolar_le (ψ φ : E) : ‖quadraticEndPolar ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := by
  -- First the weaker bound `‖B(ψ, φ)‖ ≤ (‖ψ‖² + ‖φ‖²) / 2`, from the parallelogram law.
  have key : ∀ ψ φ : E, ‖quadraticEndPolar ψ φ‖ ≤ (‖ψ‖ ^ 2 + ‖φ‖ ^ 2) / 2 := by
    intro ψ φ
    have h : (2 : ℝ) • quadraticEndPolar ψ φ = quadraticEnd (ψ + φ) - quadraticEnd (ψ - φ) := by
      rw [quadraticEnd_add, sub_eq_add_neg ψ φ, quadraticEnd_add, quadraticEnd_neg, map_neg]
      module
    have hle := norm_sub_le (quadraticEnd (ψ + φ)) (quadraticEnd (ψ - φ))
    rw [← h, norm_smul, Real.norm_two] at hle
    nlinarith [norm_quadraticEnd_le (ψ + φ), norm_quadraticEnd_le (ψ - φ),
      parallelogram_law_with_norm ℂ ψ φ]
  -- Then rescale `ψ` by `t = ‖φ‖ / ‖ψ‖`, using real bilinearity.
  rcases eq_or_ne ψ 0 with rfl | hψ
  · simp
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  set t := ‖φ‖ / ‖ψ‖
  have ht : 0 < t := by positivity
  have htψ : t * ‖ψ‖ = ‖φ‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.2 hψ)
  have hkey := key (t • ψ) φ
  rw [map_smul, smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, htψ] at hkey
  have hφ2 : t * (‖ψ‖ * ‖φ‖) = ‖φ‖ ^ 2 := by rw [← mul_assoc, htψ, sq]
  refine le_of_mul_le_mul_left ?_ ht
  linarith

/-- $`Q_0` is locally Lipschitz:
$`\|Q_0(\psi) - Q_0(\varphi)\| \le \|\psi - \varphi\| (\|\psi\| + \|\varphi\|) / 2`. -/
theorem norm_quadraticEnd_sub_le (ψ φ : E) :
    ‖quadraticEnd ψ - quadraticEnd φ‖ ≤ ‖ψ - φ‖ * (‖ψ‖ + ‖φ‖) / 2 := by
  have h := norm_quadraticEndPolar_le (ψ - φ) (ψ + φ)
  rw [quadraticEndPolar_sub_add, two_nsmul, ← two_smul ℝ, norm_smul, Real.norm_two] at h
  have := norm_add_le ψ φ
  have := norm_nonneg (ψ - φ)
  nlinarith

private theorem quadraticEnd_eq_smul_quadraticEndPolar :
    (quadraticEnd : E → E →L[ℂ] E) = fun ψ ↦ (1 / 2 : ℝ) • quadraticEndPolar ψ ψ := by
  ext1 ψ
  rw [quadraticEndPolar_self]
  module

/-- The real Fréchet derivative of $`Q_0` at {lean}`ψ` is $`B(\psi, \cdot)`, that is
$`DQ_0|_\psi(\varphi) = \varphi\psi^* + \psi\varphi^* - \operatorname{Re}\langle \psi, \varphi \rangle \operatorname{Id}`;
this holds in the strict sense. -/
theorem hasStrictFDerivAt_quadraticEnd (ψ : E) :
    HasStrictFDerivAt quadraticEnd (quadraticEndPolar ψ) ψ := by
  rw [quadraticEnd_eq_smul_quadraticEndPolar]
  refine (((quadraticEndPolar (E := E)).hasStrictFDerivAt_of_bilinear (hasStrictFDerivAt_id ψ)
    (hasStrictFDerivAt_id ψ)).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  -- The derivative of `ψ ↦ B(ψ, ψ)` is `φ ↦ B(ψ, φ) + B(φ, ψ)`; symmetry of `B` finishes.
  ext φ : 1
  simp [quadraticEndPolar_comm φ ψ]
  module

/-- The real Fréchet derivative of $`Q_0` at {lean}`ψ` is $`B(\psi, \cdot)`. -/
theorem hasFDerivAt_quadraticEnd (ψ : E) :
    HasFDerivAt quadraticEnd (quadraticEndPolar ψ) ψ :=
  (hasStrictFDerivAt_quadraticEnd ψ).hasFDerivAt

/-- The real Fréchet derivative of $`Q_0` at {lean}`ψ` is $`B(\psi, \cdot)`. -/
theorem fderiv_quadraticEnd (ψ : E) :
    fderiv ℝ quadraticEnd ψ = quadraticEndPolar ψ :=
  (hasFDerivAt_quadraticEnd ψ).fderiv

/-- $`Q_0` is a smooth map of the underlying real vector space. -/
theorem contDiff_quadraticEnd {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticEnd : E → E →L[ℂ] E) := by
  rw [quadraticEnd_eq_smul_quadraticEndPolar]
  fun_prop

end TauCeti.SeibergWitten
