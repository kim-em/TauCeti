/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.SpecialFunctions.Exponential.BilinForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Conley–Zehnder index of the constant orbits of a small Hamiltonian on a manifold

Let $`\sigma` be a nondegenerate two-form on a boundaryless manifold $`M` of dimension $`2n`, for
instance the symplectic form of a closed symplectic manifold, and $`F : M \to \mathbb{R}` a $`C^3`
function with a nondegenerate critical point $`p`. The point $`p` is a zero of the Hamiltonian
vector field of $`\varepsilon F` for every $`\varepsilon`, so it is a constant orbit of the
autonomous Hamiltonian $`\varepsilon F`, and the differentials $`\Psi(t) = d\varphi_{0,t}(p)` of its
flow maps are operators on the single tangent space $`T_p M`. This file computes the Conley–Zehnder
index of the path $`t \mapsto \Psi(t)`, $`t \in [0, 1]`, of linear symplectic maps of
$`(T_p M, \sigma_p)` ({name}`TauCeti.SymplecticForm.conleyZehnderIndex` for the tangent-space
symplectic form {name}`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt`): for small
$`\varepsilon > 0` it is $`\operatorname{ind}_p(F) - n`, where $`\operatorname{ind}_p(F)` is the
Morse index {name}`TauCeti.manifoldMorseIndex`. It is the manifold form of
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.ConleyZehnder")}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_morseIndex_sub_card`.

A constant orbit has the constant disc as a cap, and along the constant disc the tangent bundle is
framed by any fixed symplectic basis of $`T_p M`. The index of $`\Psi` in such a basis is therefore
the Conley–Zehnder grading of the constant orbit capped by the constant disc. The coordinate-free
index reads $`\Psi` in bases in which $`\sigma_p` has the matrix $`J`; in the complex coordinates of
$`\mathbb{C}^n`, in which $`\sigma_p` has the matrix $`-J`, the index changes sign and is
$`n - \operatorname{ind}_p(F)`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.ConleyZehnder")}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`).
With the convention $`\mu = -\operatorname{CZ}` of Hamiltonian Floer theory, in those complex
coordinates, the critical point $`p` thus has degree $`\mu = \operatorname{ind}_p(F) - n`, which is
the value computed here.

The computation has three steps.

* *The linearized flow is an exponential.* Let $`L` be the derivative at the chart image of $`p` of
  the coordinate expression of $`X_F` in the preferred chart at $`p`, the linearization of $`X_F` at
  its rest point $`p`. The field of $`\varepsilon F` is $`\varepsilon X_F`, whose linearization is
  $`\varepsilon L`, so by the variational equation at a rest point
  ({name}`TauCeti.hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero`)
  $`\Psi' = \varepsilon L \Psi` with $`\Psi(0) = 1`, and $`\Psi(t) = \exp(t(\varepsilon, L))`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul_eq_exp)}`mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul_eq_exp`).
* *The linearization is infinitesimally symplectic.* At a critical point the Hessian is
  $`\operatorname{Hess} F(p)(w, u) = \sigma_p(L w, u)`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.criticalHessian_apply_eq_eval₂_fderiv`). As the
  Hessian is symmetric and $`\sigma_p` antisymmetric, $`L` is skew-adjoint for $`\sigma_p`, so each
  $`\Psi(t)` preserves $`\sigma_p`; this needs no closedness of $`\sigma`.
* *The normalization.* For an endomorphism $`L` with $`\sigma_p(L w, u) = Q(w, u)` for a
  nondegenerate symmetric form $`Q`, the path $`\exp(t(\varepsilon, L))` has index
  $`\operatorname{ind}(Q) - n` for small $`\varepsilon > 0`
  ({name}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_sigNeg_sub`, the coordinate-free
  form of the signature axiom). Here $`Q` is the Hessian, whose negative index of inertia is the
  Morse index ({name}`TauCeti.manifoldMorseIndex_eq_sigNeg_criticalHessian`).

Combined with the description of the one-periodic orbits of $`\varepsilon F` for a Morse function
$`F` on a compact manifold, this grades all the generators of the Floer complex of a small Morse
Hamiltonian: for small $`\varepsilon > 0`, every one-periodic orbit $`\gamma` of $`\varepsilon F`
starts at a critical point $`q = \gamma 0`, is nondegenerate, and has index
$`\operatorname{ind}_q(F) - n`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_conleyZehnderIndex_eq_manifoldMorseIndex_sub)}`exists_pos_forall_conleyZehnderIndex_eq_manifoldMorseIndex_sub`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`).

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul_eq_exp)}`mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul_eq_exp`:
  at a critical point, the linearized flow of $`\varepsilon F` is the exponential
  $`\exp(t(\varepsilon, L))` of the linearization of $`X_F`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_fderiv_mpullbackWithin_hamiltonianVectorField_apply)}`symplecticFormAt_fderiv_mpullbackWithin_hamiltonianVectorField_apply`:
  at a critical point, $`\sigma_p(L w, u)` is the critical Hessian
  $`\operatorname{Hess} F(p)(w, u)`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.isSkewAdjoint_fderiv_mpullbackWithin_hamiltonianVectorField)}`isSkewAdjoint_fderiv_mpullbackWithin_hamiltonianVectorField`:
  at a critical point, the linearization of $`X_F` is skew-adjoint for $`\sigma_p`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul)}`symplecticFormAt_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul`:
  the linearized flow of $`\varepsilon F` at a critical point preserves $`\sigma_p`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_path_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul)}`exists_path_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul`:
  these differentials form a path starting at the identity.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.eventually_conleyZehnderIndex_eq_manifoldMorseIndex_sub)}`eventually_conleyZehnderIndex_eq_manifoldMorseIndex_sub`:
  for small $`\varepsilon > 0`, its Conley–Zehnder index is $`\operatorname{ind}_p(F) - n`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_conleyZehnderIndex_eq_manifoldMorseIndex_sub)}`exists_pos_forall_conleyZehnderIndex_eq_manifoldMorseIndex_sub`:
  for a Morse function on a compact manifold and small $`\varepsilon > 0`, every one-periodic orbit
  $`\gamma` of $`\varepsilon F` starts at a critical point $`q = \gamma 0`, is nondegenerate, and
  has index $`\operatorname{ind}_q(F) - n`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 2 (the Hamiltonian $`\varepsilon H` of a Morse function $`H`
  and the grading of its Floer complex).
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. *45* (1992), 1303–1360.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1 (the $`C^2`-small Morse Hamiltonians of the PSS
  comparison).
-/

public section

open Filter Set
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {F : M → ℝ} {p : M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The linearization of the Hamiltonian vector field of $`\varepsilon F` at a point is {lean}`ε`
times that of $`X_F`, since the field of $`\varepsilon F` is $`\varepsilon X_F`. -/
private theorem fderiv_mpullbackWithin_hamiltonianVectorField_smul (ε : ℝ) :
    fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
        (σ.hamiltonianVectorField (ε • F)) (range I)) (extChartAt I p p) =
      ε • fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
        (σ.hamiltonianVectorField F) (range I)) (extChartAt I p p) := by
  have hX : σ.hamiltonianVectorField (ε • F) = ε • σ.hamiltonianVectorField F :=
    funext (hamiltonianVectorField_const_smul ε)
  rw [hX, VectorField.mpullbackWithin_const_smul]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := (VectorField.mpullbackWithin 𝓘(ℝ, E) I
    (extChartAt I p).symm (σ.hamiltonianVectorField F) (range I) : E → E)) ε) _

variable [T2Space M]

/-- *The linearized flow at a critical point is an exponential.* Let {lean}`σ` be a nondegenerate
two-form, {lean}`F` a $`C^3` function and {lean}`p` a critical point of {lean}`F`, and let $`L` be
the derivative at the chart image of {lean}`p` of the coordinate expression of $`X_F` in the
preferred chart at {lean}`p`. For all {lean}`ε` and {lean}`t`, the differential at {lean}`p` of the
flow of the autonomous Hamiltonian $`\varepsilon F` from time $`0` to time {lean}`t` is
$`\exp(t(\varepsilon, L))`. -/
theorem mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul_eq_exp (h : σ.IsNondegenerate)
    (hF : ContMDiff I 𝓘(ℝ) 3 F) (hcrit : mvfderiv I F p = 0) (ε t : ℝ) :
    (mfderiv I I (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 t) p :
        E →L[ℝ] E) =
      NormedSpace.exp ((t * ε) • fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I
        (extChartAt I p).symm (σ.hamiltonianVectorField F) (range I)) (extChartAt I p p)) := by
  set L := fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
    (σ.hamiltonianVectorField F) (range I)) (extChartAt I p p)
  -- The time-independent field `X_{ε F}` is jointly `C²` and vanishes at `p`.
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun q : ℝ × M ↦ (⟨q.2, σ.hamiltonianVectorField (ε • F) q.2⟩ : TangentBundle I M)) :=
    (h.contMDiff_hamiltonianVectorField (n := 2) (by simp)
      ((contDiff_const_smul ε).contMDiff.comp hF)).comp contMDiff_snd
  have hp : ∀ _ : ℝ, σ.hamiltonianVectorField (ε • F) p = 0 := fun _ ↦ by
    rw [hamiltonianVectorField_const_smul, h.hamiltonianVectorField_eq_zero_iff.2 hcrit,
      smul_zero]
  -- Name the differentials as endomorphisms of the model space `E`.
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → E →L[ℝ] E, Ψ = fun u ↦
      mfderiv I I (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 u) p :=
    ⟨_, rfl⟩
  -- By the variational equation, `Ψ' = (ε L) Ψ`.
  have hD (u : ℝ) : HasDerivAt Ψ ((ε • L) * Ψ u) u := by
    have := hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero hX hp 0 u
    rw [fderiv_mpullbackWithin_hamiltonianVectorField_smul] at this
    subst hΨ
    exact this
  -- The solution starting at the identity is the exponential.
  have hΨ0 : Ψ 0 = 1 := by
    subst hΨ
    exact mfderiv_timeDependentFlowOf_self _ 0 p
  have hsol := eq_dysonSeriesLeft_mul continuous_const hD t
  rw [dysonSeriesLeft_const, hΨ0, mul_one, smul_smul] at hsol
  subst hΨ
  exact hsol

omit [T2Space M] in
/-- *The linearization at a critical point contracts with $`\sigma_p` to the Hessian.* For a
nondegenerate two-form {lean}`σ`, a $`C^2` function {lean}`F` and a critical point {lean}`p` of
{lean}`F`, let $`L` be the derivative at the chart image of {lean}`p` of the coordinate expression
of $`X_F` in the preferred chart at {lean}`p`. Then
$`\sigma_p(L w, u) = \operatorname{Hess} F(p)(w, u)`. -/
theorem symplecticFormAt_fderiv_mpullbackWithin_hamiltonianVectorField_apply
    (h : σ.IsNondegenerate) (hF : ContMDiff I 𝓘(ℝ) 2 F) (hcrit : mvfderiv I F p = 0) (w u : E) :
    h.symplecticFormAt p (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
        (σ.hamiltonianVectorField F) (range I)) (extChartAt I p p) w) u =
      criticalHessian I F p w u :=
  (h.symplecticFormAt_apply p _ u).trans (criticalHessian_apply_eq_eval₂_fderiv h hF hcrit w u).symm

omit [T2Space M] in
/-- *The linearization at a critical point is infinitesimally symplectic.* For a nondegenerate
two-form {lean}`σ`, a $`C^2` function {lean}`F` and a critical point {lean}`p` of {lean}`F`, the
derivative at the chart image of {lean}`p` of the coordinate expression of $`X_F` in the preferred
chart at {lean}`p` is skew-adjoint for the symplectic form $`\sigma_p` of $`T_p M`. -/
theorem isSkewAdjoint_fderiv_mpullbackWithin_hamiltonianVectorField (h : σ.IsNondegenerate)
    (hF : ContMDiff I 𝓘(ℝ) 2 F) (hcrit : mvfderiv I F p = 0) :
    (h.symplecticFormAt p).toBilinForm.IsSkewAdjoint
      (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
        (σ.hamiltonianVectorField F) (range I)) (extChartAt I p p)) := by
  set L := fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
    (σ.hamiltonianVectorField F) (range I)) (extChartAt I p p)
  intro w u
  -- `σ_p (L w, u)` is the Hessian, which is symmetric, while `σ_p` is antisymmetric.
  have h1 := symplecticFormAt_fderiv_mpullbackWithin_hamiltonianVectorField_apply h hF hcrit w u
  have h2 := symplecticFormAt_fderiv_mpullbackWithin_hamiltonianVectorField_apply h hF hcrit u w
  have h3 : (h.symplecticFormAt p).toBilinForm w (-(L u)) =
      -(h.symplecticFormAt p).toBilinForm w (L u) :=
    map_neg _ _
  exact (h1.trans ((criticalHessian_apply_swap (hF p) w u).trans h2.symm)).trans
    (((h.symplecticFormAt p).neg_eq w (L u)).symm.trans h3.symm)

/-- *The linearized flow at a critical point is symplectic.* For a nondegenerate two-form {lean}`σ`,
a $`C^3` function {lean}`F` and a critical point {lean}`p` of {lean}`F`, the differential at
{lean}`p` of the flow of $`\varepsilon F` from time $`0` to time {lean}`t` preserves the symplectic
form $`\sigma_p` of $`T_p M`. No closedness of {lean}`σ` is needed. -/
theorem symplecticFormAt_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul
    (h : σ.IsNondegenerate) (hF : ContMDiff I 𝓘(ℝ) 3 F) (hcrit : mvfderiv I F p = 0)
    (ε t : ℝ) (u v : E) :
    h.symplecticFormAt p
        ((mfderiv I I (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 t) p :
          E →L[ℝ] E) u)
        ((mfderiv I I (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 t) p :
          E →L[ℝ] E) v) =
      h.symplecticFormAt p u v := by
  set L := fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
    (σ.hamiltonianVectorField F) (range I)) (extChartAt I p p)
  -- A multiple of a skew-adjoint operator is skew-adjoint.
  have hL := isSkewAdjoint_fderiv_mpullbackWithin_hamiltonianVectorField h
    (hF.of_le (by norm_num)) hcrit
  have hskew : (h.symplecticFormAt p).toBilinForm.IsSkewAdjoint ((t * ε) • L) := fun x y ↦
    (hL.smul (t * ε) x y).trans
      (congrArg ((h.symplecticFormAt p).toBilinForm x) (smul_neg (t * ε) (L y)))
  rw [mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul_eq_exp h hF hcrit ε t]
  exact LinearMap.IsSkewAdjoint.apply_exp_apply_exp (V := E) hskew u v

attribute [local instance] TauCeti.normedAlgebraRatOfReal in
/-- *The path of linearized flows.* For a nondegenerate two-form {lean}`σ`, a $`C^3` function
{lean}`F` with a critical point {lean}`p` and every {lean}`ε`, the differentials at {lean}`p` of the
flow maps of $`\varepsilon F` from time $`0` to the times $`t \in [0, 1]`, as operators of the model
space {lean}`E` of $`T_p M`, form a path starting at the identity. -/
theorem exists_path_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul
    (h : σ.IsNondegenerate) (hF : ContMDiff I 𝓘(ℝ) 3 F) (hcrit : mvfderiv I F p = 0) (ε : ℝ) :
    ∃ (B : E →L[ℝ] E) (Ψ : Path 1 B), ∀ t : unitInterval, Ψ t =
      (mfderiv I I (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 t) p :
        E →L[ℝ] E) := by
  set L := fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
    (σ.hamiltonianVectorField F) (range I)) (extChartAt I p p)
  let Ψ : Path (1 : E →L[ℝ] E) (NormedSpace.exp ((1 * ε) • L)) :=
    { toFun := fun t ↦ NormedSpace.exp (((t : ℝ) * ε) • L)
      continuous_toFun := NormedSpace.exp_continuous.comp
        ((continuous_subtypeVal.mul continuous_const).smul continuous_const)
      source' := by simp
      target' := by simp }
  exact ⟨_, Ψ, fun t ↦
    (mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul_eq_exp h hF hcrit ε t).symm⟩

/-- *The Conley–Zehnder index of the constant orbits of a small Hamiltonian on a manifold.* Let
{lean}`σ` be a nondegenerate two-form on a boundaryless manifold of dimension $`2n` and {lean}`p` a
nondegenerate critical point of a $`C^3` function {lean}`F`. For every small $`\varepsilon > 0`, the
path $`t \mapsto d\varphi_{0,t}(p)`, $`t \in [0, 1]`, of the differentials at {lean}`p` of the flow
maps of $`\varepsilon F`, a path of linear symplectic maps of $`(T_p M, \sigma_p)`, has
Conley–Zehnder index $`\operatorname{ind}_p(F) - n`. The index is taken on the model space {lean}`E`
of $`T_p M`, which carries the norm. Such paths exist by
{name}`exists_path_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul`, and preserve
$`\sigma_p` by {name}`symplecticFormAt_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul`. -/
theorem eventually_conleyZehnderIndex_eq_manifoldMorseIndex_sub (h : σ.IsNondegenerate)
    (hF : ContMDiff I 𝓘(ℝ) 3 F) (hp : IsManifoldNondegenerateCriticalPoint I F p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {A B : E →L[ℝ] E} (Ψ : Path A B)
      (hΨ : ∀ t u v, h.symplecticFormAt p (Ψ t u) (Ψ t v) = h.symplecticFormAt p u v),
      (∀ t : unitInterval, Ψ t = (mfderiv I I
        (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 t) p : E →L[ℝ] E)) →
      SymplecticForm.conleyZehnderIndex (V := E) (h.symplecticFormAt p) Ψ hΨ =
        manifoldMorseIndex I F p - (Module.finrank ℝ E : ℝ) / 2 := by
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.of_le (by norm_num)
  have hcrit := (isManifoldNondegenerateCriticalPoint_iff_criticalHessian.1 hp).2.1
  -- `σ_p (L w, u)` is the critical Hessian, which is symmetric and nondegenerate.
  have hQnd : (criticalHessian I F p).toBilinForm.Nondegenerate :=
    ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.1
      hp.isInvertible_criticalHessian
  -- The linearized flow is `exp (t ε L)`, so the coordinate-free normalization applies.
  filter_upwards [SymplecticForm.eventually_conleyZehnderIndex_eq_sigNeg_sub (V := E)
    (h.symplecticFormAt p)
    (symplecticFormAt_fderiv_mpullbackWithin_hamiltonianVectorField_apply h hF2 hcrit)
    (isSymm_toBilinForm_criticalHessian (hF2 p)) hQnd]
    with ε hε A B Ψ hΨ hΨt
  rw [hε Ψ hΨ fun t ↦ (hΨt t).trans
      (mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul_eq_exp h hF hcrit ε t),
    manifoldMorseIndex_eq_sigNeg_criticalHessian]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I p`.
  rfl

/-- *The grading of the generators of the Floer complex of a small Morse Hamiltonian.* Let {lean}`σ`
be a nondegenerate two-form on a compact boundaryless manifold of dimension $`2n` and {lean}`F` a
Morse function. There is $`\varepsilon_0 > 0` such that for $`0 < \varepsilon \le \varepsilon_0`
every one-periodic orbit $`\gamma` of the autonomous Hamiltonian $`\varepsilon F` starts at a
critical point $`\gamma 0` of {lean}`F`, is nondegenerate, and the path of the differentials at
$`\gamma 0` of the flow maps of $`\varepsilon F` from time $`0` to the times $`t \in [0, 1]` has
Conley–Zehnder index $`\operatorname{ind}_{\gamma 0}(F) - n`. -/
theorem exists_pos_forall_conleyZehnderIndex_eq_manifoldMorseIndex_sub [CompactSpace M]
    (h : σ.IsNondegenerate) (hF : IsMorse I F) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ γ ∈ periodicSolutions (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 1,
        γ 0 ∈ criticalPoints I F ∧
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 1) (γ 0) ∧
        ∀ {A B : E →L[ℝ] E} (Ψ : Path A B)
          (hΨ : ∀ t u v, h.symplecticFormAt (γ 0) (Ψ t u) (Ψ t v) =
            h.symplecticFormAt (γ 0) u v),
          (∀ t : unitInterval, Ψ t = (mfderiv I I
            (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 t) (γ 0) :
              E →L[ℝ] E)) →
          SymplecticForm.conleyZehnderIndex (V := E) (h.symplecticFormAt (γ 0)) Ψ hΨ =
            manifoldMorseIndex I F (γ 0) - (Module.finrank ℝ E : ℝ) / 2 := by
  have hF3 : ContMDiff I 𝓘(ℝ) 3 F := hF.contMDiff.of_le (by norm_num)
  obtain ⟨ε₀, hε₀, hper⟩ :=
    h.exists_pos_forall_periodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints
      (hF3.of_le (by norm_num))
  obtain ⟨ε₁, hε₁, hnd⟩ := h.exists_pos_forall_isNondegenerateFixedPt_timeDependentFlowOf_smul hF
  -- Each of the finitely many critical points has the index `ind - n` for all small `ε > 0`.
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ criticalPoints I F,
      ∀ {A B : E →L[ℝ] E} (Ψ : Path A B)
        (hΨ : ∀ t u v, h.symplecticFormAt q (Ψ t u) (Ψ t v) = h.symplecticFormAt q u v),
        (∀ t : unitInterval, Ψ t = (mfderiv I I
          (timeDependentFlowOf (fun _ ↦ σ.hamiltonianVectorField (ε • F)) 0 t) q : E →L[ℝ] E)) →
        SymplecticForm.conleyZehnderIndex (V := E) (h.symplecticFormAt q) Ψ hΨ =
          manifoldMorseIndex I F q - (Module.finrank ℝ E : ℝ) / 2 :=
    hF.finite_criticalPoints.eventually_all.2 fun q hq ↦
      eventually_conleyZehnderIndex_eq_manifoldMorseIndex_sub h hF3
        (hF.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hq)
  obtain ⟨ε₂, hε₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨min (min ε₀ ε₁) (ε₂ / 2), lt_min (lt_min hε₀ hε₁) (half_pos hε₂),
    fun ε hε hεle γ hγ ↦ ?_⟩
  have hεε₀ : ε ≤ ε₀ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₁ : ε ≤ ε₁ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεε₂ : ε < ε₂ := by linarith [min_le_right (min ε₀ ε₁) (ε₂ / 2)]
  -- The orbit is the constant orbit at a critical point.
  have hcrit : γ 0 ∈ criticalPoints I F := by
    rw [hper ε hε hεε₀] at hγ
    obtain ⟨q, hq, rfl⟩ := hγ
    exact hq
  exact ⟨hcrit, hnd ε hε hεε₁ γ hγ, hsub ⟨hε, hεε₂⟩ (γ 0) hcrit⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
