/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linearization
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
import scripts.DocRoles

set_option doc.verso true

/-!
# Hessians of moment map components

Let $`\mu : M \to \mathfrak{g}^*` be a moment map of an infinitesimal action $`Z \mapsto Z_M` for a
closed two-form $`\sigma`. At a critical point $`x` of a component $`\mu^X = \langle\mu, X\rangle`,
differentiating $`d\mu^X(Y_M) = \sigma(X_M, Y_M)`, which differs from $`\mu^{[X, Y]}` by a locally
constant function, gives the Hessian of $`\mu^X` against a generator:

$`\operatorname{Hess} \mu^X(x)(v, Y_M x) = \sigma_x([X, Y]_M x, v)`

({forward}`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_eval₂_lie`). Where $`\mu` is
moreover infinitesimally equivariant, $`\sigma(Z_M, Y_M) = \mu([Z, Y])`, this reads
$`\operatorname{Hess} \mu^X(x)(Z_M x, Y_M x) = \mu(x)([[X, Y], Z])`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_apply_eq_lie_lie`); on a
coadjoint orbit, where the generators span every tangent space, this determines the Hessian.

For the rest of the file, let a Lie group $`G` act smoothly on a manifold $`M` with a nondegenerate
two-form $`\sigma`, with moment map $`\mu : M \to \mathfrak{g}^*`, so that the component
$`\mu^{\xi} = \langle\mu, \xi\rangle` has Hamiltonian vector field the fundamental vector field
$`\xi_M`. The critical points of $`\mu^{\xi}` are the zeros of $`\xi_M`, the points fixed by the
closure $`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.criticalPoints_eq_fixedPoints`). This file computes the
Hessian of $`\mu^{\xi}` at such a point $`p` from the isotropy representation of $`T_{\xi}` on
$`T_p M`.

Every $`\exp(t(\xi))` fixes $`p`, so its differential $`d(\exp (t \xi))_p` is an operator on
$`T_p M`; let $`A_{\xi}` be the derivative of $`t \mapsto d(\exp(t \xi))_p` at $`t = 0`, the
infinitesimal isotropy action of $`\xi` at $`p`. At a zero of a Hamiltonian vector field the Hessian
of the Hamiltonian is $`\sigma_p` applied to the linearization of the field, and the linearization
of $`\xi_M` at $`p` is $`A_{\xi}` ({name}`TauCeti.hasDerivAt_mfderiv_mulInvariantExp_smul_smul`).
Hence

$`\operatorname{Hess} \mu^{\xi}(p)(v, w) = \sigma_p(A_{\xi} v, w)`

({forward}`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_eval₂_deriv`). So the Hessian
quadratic form $`v \mapsto \sigma_p(A_{\xi} v, v)` is twice the quadratic Hamiltonian of the linear
isotropy action of $`\xi` on $`(T_p M, \sigma_p)`; in particular it depends only on the isotropy
representation of the one-parameter subgroup on $`T_p M`.

Since $`\sigma_p` is nondegenerate, the null space of the Hessian is the kernel of $`A_{\xi}`, which
consists of the tangent vectors fixed by the differential at $`p` of every element of $`T_{\xi}`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_zero_iff`): the null space is
the fixed space $`(T_p M)^{T_{\xi}}` of the isotropy representation. That this fixed space is the
tangent space at $`p` of the critical set $`M^{T_{\xi}}`, the Morse–Bott property, is not proved
here. In particular $`p` is a nondegenerate critical point of $`\mu^{\xi}` exactly when no nonzero
tangent vector at $`p` is fixed by $`T_{\xi}`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isManifoldNondegenerateCriticalPoint_iff`).

When $`T_{\xi}` is the whole group, for instance for a generic $`\xi` in the Lie algebra of a torus,
the critical points of $`\mu^{\xi}` are the fixed points of $`G`. So $`\mu^{\xi}` is a Morse
function exactly when at each fixed point the isotropy representation has no nonzero invariant
vector ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMorse_iff_of_eq_top`). For a compact connected
abelian group acting with this property at every fixed point, the $`\xi` for which $`\mu^{\xi}` is a
Morse function are therefore dense in the Lie algebra
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.dense_setOf_isMorse`).

For these fixed-point results neither closedness of $`\sigma`, equivariance of $`\mu` nor
compactness of $`M` is used.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_eval₂_lie)}`criticalHessian_apply_eq_eval₂_lie`:
  for a closed form, at a critical point of $`\mu^X`, the Hessian of $`\mu^X` against $`Y_M x` is
  $`\sigma_x([X, Y]_M x, \cdot)`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_apply_eq_lie_lie)}`criticalHessian_apply_apply_eq_lie_lie`:
  where moreover the cocycle of $`\mu` vanishes, the Hessian on generators is
  $`\mu(x)([[X, Y], Z])`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_eval₂_deriv)}`criticalHessian_apply_eq_eval₂_deriv`:
  at a zero $`p` of $`\xi_M`, the Hessian of $`\mu^{\xi}` is $`\sigma_p(A_{\xi} v, w)`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_eval₂_isotropyLinearization)}`criticalHessian_apply_eq_eval₂_isotropyLinearization`:
  the same, for $`\xi` in the isotropy algebra of $`p` and the linearized isotropy action
  {name}`TauCeti.isotropyLinearization`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_apply_eq_of_invariant)}`criticalHessian_apply_apply_eq_of_invariant`:
  an almost complex structure preserving $`\sigma` and commuting with the action preserves the
  Hessian of $`\mu^{\xi}` at its critical points.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_eq_zero_iff)}`criticalHessian_apply_eq_zero_iff`:
  its null space consists of the vectors fixed by the differential at $`p` of every element of
  $`T_{\xi}`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isManifoldNondegenerateCriticalPoint_iff)}`isManifoldNondegenerateCriticalPoint_iff`:
  $`p` is a nondegenerate critical point of $`\mu^{\xi}` exactly when $`T_{\xi}` fixes no nonzero
  tangent vector at $`p`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isMorse_iff_of_eq_top)}`isMorse_iff_of_eq_top`:
  if $`T_{\xi} = G`, then $`\mu^{\xi}` is a Morse function exactly when at every fixed point of $`G`
  no nonzero tangent vector is fixed by $`G`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.dense_setOf_isMorse)}`dense_setOf_isMorse`:
  for a compact connected abelian group with this property at every fixed point, the $`\xi` with
  $`\mu^{\xi}` Morse are dense.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (the components of the moment map are Morse–Bott functions, with Hessian given by the
  isotropy weights).
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513, § 3.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, § 27.1 (Morse–Bott property of moment map components).
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsMomentMap

section Lie

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤} {X : 𝔤}
  {x : M}

/-- *The Hessian of a moment map component against a generator.* For a closed form, at a critical
point {lean}`x` of the component $`\mu^X`, the Hessian of $`\mu^X` pairs a tangent vector {lean}`v`
with the generator $`Y_M x` to $`\sigma_x([X, Y]_M x, v)`, the derivative of $`\mu^{[X, Y]}` along
{lean}`v`. Indeed $`d\mu^X(Y_M) = \sigma(X_M, Y_M)`, which differs from $`\mu^{[X, Y]}` by a locally
constant function. -/
theorem criticalHessian_apply_eq_eval₂_lie (h : σ.IsMomentMap a μ) (hσ : σ.IsClosed)
    (hx : x ∈ criticalPoints I fun y ↦ μ y X) (v : TangentSpace I x) (Y : 𝔤) :
    criticalHessian I (fun y ↦ μ y X) x v (a Y x) = SmoothBundleForm.eval₂ σ x (a ⁅X, Y⁆ x) v := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  have : IsManifold I 2 M := IsManifold.of_le h2
  have hY : (fun y ↦ mvfderiv I (fun z ↦ μ z X) y (a Y y)) =
      fun y ↦ SmoothBundleForm.eval₂ σ y (a X y) (a Y y) :=
    funext fun y ↦ (h.eval₂_apply X y _).symm
  rw [criticalHessian_apply_eq_mvfderiv ((h.contMDiff X).of_le h2 x)
      (mem_criticalPoints.1 hx) ((a.contMDiff Y x).mdifferentiableAt (by simp)), hY,
    h.mvfderiv_eval₂ hσ, h.eval₂_apply]

/-- *The Hessian of a moment map component on generators.* For a closed form, at a critical point
{lean}`x` of the component $`\mu^X` at which the moment map is infinitesimally equivariant, the
Hessian of $`\mu^X` pairs the generators $`Z_M x` and $`Y_M x` to $`\mu(x)([[X, Y], Z])`. -/
theorem criticalHessian_apply_apply_eq_lie_lie (h : σ.IsMomentMap a μ) (hσ : σ.IsClosed)
    (hx : x ∈ criticalPoints I fun y ↦ μ y X) (hc : σ.momentCocycle a μ x = 0) (Z Y : 𝔤) :
    criticalHessian I (fun y ↦ μ y X) x (a Z x) (a Y x) = μ x ⁅⁅X, Y⁆, Z⁆ := by
  rw [h.criticalHessian_apply_eq_eval₂_lie hσ hx, momentCocycle_eq_zero_iff.1 hc]

end Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G} {p : M}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [T2Space G] [IsTopologicalGroup G] [I'.Boundaryless] [T2Space M] in
/-- A zero of the fundamental vector field $`\xi_M` is a critical point of $`\mu^{\xi}`, at which
the Hamiltonian vector field of $`\mu^{\xi}` is $`\xi_M`. -/
private theorem mvfderiv_eq_zero_and_hamiltonianVectorField_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hp : fundamentalVectorField I' ξ p = 0) :
    mvfderiv I' (fun y ↦ μ y ξ) p = 0 ∧
      σ.hamiltonianVectorField (fun y ↦ μ y ξ) = fundamentalVectorField I' ξ := by
  rw [h.hamiltonianVectorField_eq hσ, InfinitesimalAction.fundamental_apply,
    ← mem_criticalPoints, h.mem_criticalPoints_iff (hσ.nondegenerate_bilinFormAt p),
    InfinitesimalAction.fundamental_apply]
  exact ⟨hp, rfl⟩

omit [IsTopologicalGroup G] in
/-- *The Hessian of a moment map component at a fixed point.* Let {lean}`p` be a zero of the
fundamental vector field $`\xi_M`, so that every $`\exp(t(\xi))` fixes {lean}`p`. Then the Hessian
of the component $`\mu^{\xi}` at {lean}`p` is $`\sigma_p(A_{\xi} v, w)`, where $`A_{\xi}` is the
derivative at $`t = 0` of the differentials $`d(\exp (t \xi))_p`, operators on $`T_p M`. -/
theorem criticalHessian_apply_eq_eval₂_deriv
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hp : fundamentalVectorField I' ξ p = 0) (v w : TangentSpace I' p) :
    criticalHessian I' (fun y ↦ μ y ξ) p v w = SmoothBundleForm.eval₂ σ p
      (deriv (F := E' →L[ℝ] E') (fun t : ℝ ↦
        mfderiv I' I' (fun y : M ↦ mulInvariantExp (t • ξ) • y) p) 0 v) w := by
  obtain ⟨hcrit, hX⟩ := h.mvfderiv_eq_zero_and_hamiltonianVectorField_eq hσ hp
  rw [hσ.criticalHessian_apply_eq_eval₂_fderiv ((h.contMDiff ξ).of_le (by simp)) hcrit, hX,
    (hasDerivAt_mfderiv_mulInvariantExp_smul_smul hp).deriv]

omit [IsTopologicalGroup G] in
/-- *The Hessian of a moment map component through the linearized isotropy action.* For {lean}`ξ` in
the isotropy algebra of {lean}`p`, the Hessian of $`\mu^{\xi}` at its critical point {lean}`p` is
$`\sigma_p(A_{\xi} v, w)`, for the linearized isotropy action $`A_{\xi}` of
{name}`TauCeti.isotropyLinearization`. -/
theorem criticalHessian_apply_eq_eval₂_isotropyLinearization [CompleteSpace E] [CompleteSpace E']
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) (v w : TangentSpace I' p) :
    criticalHessian I' (fun y ↦ μ y ξ) p v w =
      SmoothBundleForm.eval₂ σ p (isotropyLinearization I' p ξ v) w := by
  have hp : fundamentalVectorField I' (ξ : GroupLieAlgebra I G) p = 0 := by
    rw [← InfinitesimalAction.fundamental_apply]
    exact (InfinitesimalAction.mem_isotropy_iff _ p).1 ξ.property
  rw [h.criticalHessian_apply_eq_eval₂_deriv hσ hp,
    (hasDerivAt_mfderiv_mulInvariantExp_smul_smul_isotropyLinearization ξ).deriv]

omit [IsTopologicalGroup G] in
/-- *Equivariant almost complex structures preserve the Hessians of moment map components.* Let
{lean}`K` be an almost complex structure preserving {lean}`σ` and commuting with the differentials
of the action, $`d(a \cdot) \circ K = K \circ d(a \cdot)`. Then at every critical point {lean}`p` of
$`\mu^{\xi}`,
$`\operatorname{Hess} \mu^{\xi}(p)(K u, K v) = \operatorname{Hess} \mu^{\xi}(p)(u, v)`. -/
theorem criticalHessian_apply_apply_eq_of_invariant
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {K : SmoothAlmostComplexStructure I' M} (hKσ : σ.Invariant K)
    (hKG : ∀ (a : G) (x : M) (v : TangentSpace I' x),
      mfderiv I' I' (a • ·) x (K x v) = K (a • x) (mfderiv I' I' (a • ·) x v))
    {p : M} (hp : p ∈ criticalPoints I' fun y ↦ μ y ξ) (u v : TangentSpace I' p) :
    criticalHessian I' (fun y ↦ μ y ξ) p (K p u) (K p v) =
      criticalHessian I' (fun y ↦ μ y ξ) p u v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  -- At the critical point `p`, `ξ` lies in the isotropy algebra and acts on `T_p M` by `A_ξ`.
  have hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy p :=
    (h.mem_criticalPoints_iff_mem_isotropy (hσ.nondegenerate_bilinFormAt p) ξ).1 hp
  -- `A_ξ` commutes with `K_p`, since every element of the stabilizer of `p` does.
  have hA : isotropyLinearization I' p ⟨ξ, hξ⟩ (K p u) =
      K p (isotropyLinearization I' p ⟨ξ, hξ⟩ u) :=
    isotropyLinearization_apply_apply_eq_of_forall_mem_stabilizer ⟨ξ, hξ⟩ (K.toEndomorphism p)
      (fun g hg w ↦ by
        have := hKG g p w
        rwa [hg] at this) u
  rw [h.criticalHessian_apply_eq_eval₂_isotropyLinearization hσ ⟨ξ, hξ⟩,
    h.criticalHessian_apply_eq_eval₂_isotropyLinearization hσ ⟨ξ, hξ⟩, hA]
  exact hKσ.apply p _ v

/-- *The null space of the Hessian of a moment map component.* At a zero {lean}`p` of the
fundamental vector field $`\xi_M`, a tangent vector lies in the null space of the Hessian of
$`\mu^{\xi}` exactly when it is fixed by the differential at {lean}`p` of every element of the
closure $`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}`. -/
theorem criticalHessian_apply_eq_zero_iff
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hp : fundamentalVectorField I' ξ p = 0) (v : TangentSpace I' p) :
    criticalHessian I' (fun y ↦ μ y ξ) p v = 0 ↔
      ∀ g ∈ Lie.closedOneParameterSubgroup ξ, mfderiv I' I' (fun y : M ↦ g • y) p v = v := by
  obtain ⟨hcrit, hX⟩ := h.mvfderiv_eq_zero_and_hamiltonianVectorField_eq hσ hp
  rw [hσ.criticalHessian_apply_eq_zero_iff ((h.contMDiff ξ).of_le (by simp)) hcrit, hX,
    fderiv_mpullbackWithin_fundamentalVectorField_apply_eq_zero_iff hp,
    forall_mem_closedOneParameterSubgroup_mfderiv_smul_apply_eq_iff
      ((mulInvariantExp_smul_smul_eq_iff (I' := I')).2 hp)]

/-- *Nondegenerate critical points of a moment map component.* A zero {lean}`p` of the fundamental
vector field $`\xi_M` is a nondegenerate critical point of $`\mu^{\xi}` exactly when no nonzero
tangent vector at {lean}`p` is fixed by the differential at {lean}`p` of every element of the
closure $`T_{\xi}` of $`\{\exp(t \xi) \mid t \in \mathbb{R}\}`. -/
theorem isManifoldNondegenerateCriticalPoint_iff
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hp : fundamentalVectorField I' ξ p = 0) :
    IsManifoldNondegenerateCriticalPoint I' (fun y ↦ μ y ξ) p ↔
      ∀ v : TangentSpace I' p,
        (∀ g ∈ Lie.closedOneParameterSubgroup ξ, mfderiv I' I' (fun y : M ↦ g • y) p v = v) →
          v = 0 := by
  have hF : ContMDiff I' 𝓘(ℝ) 2 fun y ↦ μ y ξ := (h.contMDiff ξ).of_le (by simp)
  have hcrit := (h.mvfderiv_eq_zero_and_hamiltonianVectorField_eq hσ hp).1
  rw [← hσ.injective_fderiv_mpullbackWithin_hamiltonianVectorField_iff hF hcrit,
    injective_iff_map_eq_zero]
  exact forall_congr' fun v ↦ imp_congr_left
    ((hσ.criticalHessian_apply_eq_zero_iff hF hcrit v).symm.trans
      (h.criticalHessian_apply_eq_zero_iff hσ hp v))

/-- *Morse components of a moment map.* If the closure $`T_{\xi}` of
$`\{\exp(t \xi) \mid t \in \mathbb{R}\}` is the whole group, then the component $`\mu^{\xi}` is a
Morse function exactly when, at every point fixed by {lean}`G`, no nonzero tangent vector is fixed
by the differential of every element of {lean}`G`.
-/
theorem isMorse_iff_of_eq_top
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hξ : Lie.closedOneParameterSubgroup ξ = ⊤) :
    IsMorse I' (fun y ↦ μ y ξ) ↔
      ∀ p ∈ MulAction.fixedPoints G M, ∀ v : TangentSpace I' p,
        (∀ g : G, mfderiv I' I' (fun y : M ↦ g • y) p v = v) → v = 0 := by
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints,
    h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]
  simp only [contMDiffOn_univ, h.contMDiff ξ, true_and, mem_univ, true_imp_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [h.isManifoldNondegenerateCriticalPoint_iff hσ
    (fundamentalVectorField_eq_zero_of_forall_smul_eq hp ξ), hξ]
  simp only [Subgroup.mem_top, true_imp_iff]

variable (G) in
/-- *Generic components are Morse when fixed points are infinitesimally isolated.* Let a compact
connected abelian Lie group {lean}`G` act with a moment map {lean}`μ` such that at every fixed point
of {lean}`G` no nonzero tangent vector is fixed by the differential of every element of {lean}`G`.
Then the elements $`\xi` of the Lie algebra for which $`\mu^{\xi}` is a Morse function form a dense
subset. -/
theorem dense_setOf_isMorse [IsMulCommutative G] [CompactSpace G] [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hfix : ∀ p ∈ MulAction.fixedPoints G M, ∀ v : TangentSpace I' p,
      (∀ g : G, mfderiv I' I' (fun y : M ↦ g • y) p v = v) → v = 0) :
    Dense {ξ : GroupLieAlgebra I G | IsMorse I' fun y ↦ μ y ξ} :=
  (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).mono fun _ hξ ↦
    (h.isMorse_iff_of_eq_top hσ hξ).2 hfix

end TauCeti.SmoothTwoForm.IsMomentMap
