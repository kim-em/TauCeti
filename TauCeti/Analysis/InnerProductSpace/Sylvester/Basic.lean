/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OpNormDefect
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sylvester operator: dimension-free bounds and the finite-dimensional equation

For bounded operators $`A`, a continuous $`\mathbb{k}`-linear map from $`E` to $`E`, and $`B`, a
continuous $`\mathbb{k}`-linear map from $`F` to $`F`,, the _Sylvester operator_
{forward}`ContinuousLinearMap.sylvester` of $`A` and $`B` sends $`X`, a continuous
$`\mathbb{k}`-linear map from $`F` to $`E`, to $`A \circ X - X \circ B`. The Sylvester equation
$`A X - X B = C` is the linear equation through which spectral gaps control the motion of spectral
subspaces under perturbation (Davis–Kahan, Bhatia–Davis–McIntosh).

Quadratic-form separation bounds solutions in operator norm, in every dimension. If
$`\operatorname{re} \langle A x, x \rangle \ge \alpha \|x\|^2` and
$`\operatorname{re} \langle B y, y \rangle \ge \beta \|y\|^2`, then
$`(\alpha + \beta) \|X\| \le \|A X + X B\|`; this needs neither symmetry, completeness nor finite
dimension. Taking $`\alpha = \beta = \delta > 0` gives the Lyapunov bound
$`\|X\| \le \|A X + X B\| / (2 \delta)`. Replacing $`B` by $`-B` gives the separated Sylvester
bound: if the form of $`A` is at least $`c + g` and that of $`B` at most $`c`, then
$`g \|X\| \le \|A X - X B\|`. The reverse orientation follows in the same way. The proof evaluates
the equation on unit vectors $`v` with $`\|X v\|` close to $`\|X\|`. For such $`v`, the
Cauchy–Schwarz inequality for the positive semidefinite form
$`\|X\|^2 \langle \cdot, \cdot \rangle - \langle X \cdot, X \cdot \rangle`
({name}`ContinuousLinearMap.sq_mul_re_inner_sub_re_inner_sq_le_of_opNorm_le`) makes
$`\operatorname{re} \langle X(B v), X v \rangle` close to
$`\|X\|^2 \operatorname{re} \langle B v, v \rangle`.

When $`A` is symmetric, the equation diagonalises on eigenvectors: if $`A u = \alpha u` and
$`B v = \beta v` with $`\alpha` real and $`\beta : \mathbb{k}`, then
$`\langle u, (A X - X B) v \rangle = (\alpha - \beta) \langle u, X v \rangle`. Only $`E` needs an
inner product for this identity. Dually, when $`B` is symmetric, the rank-one operator formed from
eigenvectors of $`A` and $`B` has Sylvester eigenvalue $`\alpha - \beta`; here only $`F` needs an
inner product, and $`\alpha : \mathbb{k}` may be arbitrary. In finite dimension, choosing
orthonormal eigenbases $`(u_i)` of $`A` and $`(v_j)` of $`B` turns the equation into the scalar
equations $`(\alpha_i - \beta_j) X_{ij} = C_{ij}` on the matrix coefficients
$`X_{ij} = \langle u_i, X v_j \rangle`. If no eigenvalue of $`A` is an eigenvalue of $`B`, every
$`\alpha_i - \beta_j` is nonzero, so the Sylvester operator is bijective and the unique solution is
obtained by dividing each coefficient of $`C` by the corresponding eigenvalue difference.

The spectral hypothesis is phrased as disjointness of the real point spectra
{name}`Module.End.restrictedPointSpectrum` of $`A` on $`\top` and of $`B` on $`\top`. A positive
separation {name}`Module.End.PointSpectraSeparated` of $`A`, $`\top`, $`B`, $`\top` and δ with
$`0 < \delta` supplies it through {name}`Module.End.PointSpectraSeparated.disjoint`.

## Main definitions

* {forward}`ContinuousLinearMap.sylvester` of $`A` and $`B`: the continuous linear map
  $`X \mapsto A \circ X - X \circ B` on the continuous $`\mathbb{k}`-linear maps from $`F` to $`E`.

## Main statements

* {forward}`ContinuousLinearMap.mul_sub_mul_eq_sylvester`: multiplication form
  $`A * X - X * B = \operatorname{sylvester}(A, B)(X)` for endomorphisms.
* {forward}`ContinuousLinearMap.sub_smul_one_sylvester_sub_smul_one`: the Sylvester operator is
  unchanged when $`A` and $`B` are shifted by the same scalar.
* {forward}`ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp`: if the forms of $`A` and $`B`
  are bounded below by $`\alpha` and $`\beta`, then $`(\alpha + \beta) \|X\| \le \|A X + X B\|`.
* {forward}`ContinuousLinearMap.mul_norm_le_norm_sylvester_apply_of_le_re_inner_of_re_inner_le`,
  {forward}`ContinuousLinearMap.mul_norm_le_norm_sylvester_apply_of_re_inner_le_of_le_re_inner`: if
  the forms of $`A` and $`B` are separated by $`g`, in either order, then
  $`g \|X\| \le \|A X - X B\|`.
* {forward}`ContinuousLinearMap.inner_sylvester_apply_of_apply_eq_smul`: for symmetric $`A` and
  eigenvectors $`A u = \alpha u`, $`B v = \beta v`,
  $`\langle u, \operatorname{sylvester}(A, B)(X)(v) \rangle = (\alpha - \beta) \langle u, X v \rangle`.
* {forward}`ContinuousLinearMap.sylvester_rankOne_of_apply_eq_smul`: for symmetric $`B` and
  eigenvectors $`A u = \alpha u`, $`B v = \beta v`, the Sylvester operator acts on
  $`\operatorname{rankOne}(\mathbb{k}, u, v)` as the scalar $`\alpha - \beta`.
* {forward}`ContinuousLinearMap.inner_sylvester_apply_eigenvectorBasis`: the same identity on the
  matrix coefficients in ordered eigenbases.
* {forward}`ContinuousLinearMap.sylvester_injective`: for symmetric $`B` on a finite-dimensional
  space and $`A` with point spectrum disjoint from that of $`B`, the Sylvester operator is
  injective.
* {forward}`ContinuousLinearMap.sylvester_sum_eigenvectorBasis`: for symmetric $`A` and $`B` with
  disjoint point spectra, dividing the eigenbasis coefficients of $`C` by the eigenvalue differences
  gives a solution of $`A X - X B = C`.
* {forward}`ContinuousLinearMap.sylvester_bijective`,
  {forward}`ContinuousLinearMap.sylvester_apply_eq_iff`: the Sylvester operator is bijective
  (already for symmetric $`B` alone), and that coefficient formula gives the unique solution.

## References

* J. J. Sylvester, _Sur l'équation en matrices $`px = xq`_, C. R. Acad. Sci. Paris *99* (1884).
* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997), §VII.2.
* R. Bhatia, C. Davis, A. McIntosh, *Perturbation of spectral subspaces and solution of linear
  operator equations*, Linear Algebra Appl. *52/53* (1983), 45–67.
-/

public section

open InnerProductSpace Module
open scoped InnerProductSpace


namespace ContinuousLinearMap

section Normed

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The _Sylvester operator_ of {lean}`A : E →L[𝕜] E` and {lean}`B : F →L[𝕜] F`: the continuous
linear map $`X \mapsto A \circ X - X \circ B` on {lean}`F →L[𝕜] E`. Its equation
$`\operatorname{sylvester}(A, B)(X) = C` is the Sylvester equation $`A X - X B = C`, and its kernel
consists of the intertwiners $`A X = X B`. -/
noncomputable def sylvester (A : E →L[𝕜] E) (B : F →L[𝕜] F) : (F →L[𝕜] E) →L[𝕜] F →L[𝕜] E :=
  compL 𝕜 F E E A - (compL 𝕜 F F E).flip B

@[simp]
theorem sylvester_apply (A : E →L[𝕜] E) (B : F →L[𝕜] F) (X : F →L[𝕜] E) :
    A.sylvester B X = A ∘L X - X ∘L B := by
  simp [sylvester]

/-- Multiplication form of {name}`ContinuousLinearMap.sylvester_apply` for endomorphisms on a
seminormed space. -/
theorem mul_sub_mul_eq_sylvester (A B X : E →L[𝕜] E) :
    A * X - X * B = A.sylvester B X := by
  rw [mul_def, mul_def, sylvester_apply]

/-- The Sylvester operator is unchanged when both operators are shifted by the same scalar:
$`(A - c) X - X (B - c) = A X - X B`. -/
@[simp]
theorem sub_smul_one_sylvester_sub_smul_one (A : E →L[𝕜] E) (B : F →L[𝕜] F) (c : 𝕜) :
    (A - c • 1).sylvester (B - c • 1) = A.sylvester B := by
  ext X y
  simp [sub_comp, comp_sub]

end Normed

section Bounds

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {A : E →L[𝕜] E} {B : F →L[𝕜] F}

/-- *The coercivity bound for $`A X + X B`.* If the real parts of the quadratic forms of {lean}`A`
and {lean}`B` are bounded below by {lean}`α` and {lean}`β`, then
$`(\alpha + \beta) \|X\| \le \|A X + X B\|` for every bounded operator {lean}`X`. Neither symmetry
of {lean}`A` and {lean}`B`, completeness, nor finite dimension is assumed, and {lean}`α`, {lean}`β`
may have any sign. The codomain {lean}`E` may be seminormed. For $`\alpha = \beta = \delta > 0` this
is the Lyapunov bound: every solution of $`A X + X B = Y` satisfies $`\|X\| \le \|Y\| / (2 \delta)`.
-/
theorem add_mul_norm_le_norm_comp_add_comp {α β : ℝ}
    (hA : ∀ x, α * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜) (hB : ∀ y, β * ‖y‖ ^ 2 ≤ RCLike.re ⟪B y, y⟫_𝕜)
    (X : F →L[𝕜] E) : (α + β) * ‖X‖ ≤ ‖A ∘L X + X ∘L B‖ := by
  set Y := A ∘L X + X ∘L B
  rcases (norm_nonneg X).eq_or_lt with hX | hX
  · rw [← hX, mul_zero]
    exact norm_nonneg _
  -- For a unit vector `v`, the defect `‖X‖ - ‖X v‖` controls how far the inequality can fail.
  have key (v : F) (hv : ‖v‖ = 1) :
      α * ‖X v‖ ^ 2 + β * ‖X‖ ^ 2 - ‖Y‖ * ‖X v‖ ≤ ‖B‖ * ‖X‖ * √(‖X‖ ^ 2 - ‖X v‖ ^ 2) := by
    have hXv : ‖X v‖ ≤ ‖X‖ := by simpa [hv] using X.le_opNorm v
    have hBv : ‖B v‖ ≤ ‖B‖ := by simpa [hv] using B.le_opNorm v
    have hY : RCLike.re ⟪Y v, X v⟫_𝕜 ≤ ‖Y‖ * ‖X v‖ :=
      (re_inner_le_norm _ _).trans (by gcongr; simpa [hv] using Y.le_opNorm v)
    have hYv : RCLike.re ⟪Y v, X v⟫_𝕜 =
        RCLike.re ⟪A (X v), X v⟫_𝕜 + RCLike.re ⟪X (B v), X v⟫_𝕜 := by
      simp [Y, inner_add_left]
    have hCS := X.sq_mul_re_inner_sub_re_inner_sq_le_of_opNorm_le le_rfl (B v) v
    rw [hv, one_pow, mul_one] at hCS
    have hD : ‖X‖ ^ 2 * RCLike.re ⟪B v, v⟫_𝕜 - RCLike.re ⟪X (B v), X v⟫_𝕜 ≤
        ‖B‖ * ‖X‖ * √(‖X‖ ^ 2 - ‖X v‖ ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖B‖ * ‖X‖), ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le (hCS.trans (mul_le_mul_of_nonneg_right ?_ ?_))
      · have : ‖B v‖ ^ 2 ≤ ‖B‖ ^ 2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖X‖), sq_nonneg ‖X (B v)‖]
      · nlinarith [norm_nonneg (X v)]
    have := hA (X v)
    have := hB v
    rw [hv] at this
    nlinarith
  -- `‖X‖` is a limit of values `‖X v‖` on the unit sphere, where `key` holds.
  set S := (fun v ↦ ‖X v‖) '' Metric.sphere (0 : F) 1
  have hSup : sSup S = ‖X‖ := X.sSup_sphere_eq_norm
  have hne : S.Nonempty := by
    refine Set.ne_empty_iff_nonempty.mp fun h ↦ hX.ne ?_
    rw [← hSup, h, Real.sSup_empty]
  have hbdd : BddAbove S := by
    refine ⟨‖X‖, ?_⟩
    rintro - ⟨v, hv, rfl⟩
    simpa [mem_sphere_zero_iff_norm.1 hv] using X.le_opNorm v
  have hlim : ‖X‖ ∈ {r : ℝ | α * r ^ 2 + β * ‖X‖ ^ 2 - ‖Y‖ * r ≤
      ‖B‖ * ‖X‖ * √(‖X‖ ^ 2 - r ^ 2)} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop))
      (hSup ▸ csSup_mem_closure hne hbdd)
    rintro - ⟨v, hv, rfl⟩
    exact key v (mem_sphere_zero_iff_norm.1 hv)
  simp only [Set.mem_ofPred_eq, sub_self, Real.sqrt_zero, mul_zero] at hlim
  exact le_of_mul_le_mul_right (by linarith) hX

/-- *The separated Sylvester bound.* If the real part of the quadratic form of {lean}`A` is at least
$`c + g` and that of {lean}`B` is at most {lean}`c`, then $`g \|X\| \le \|A X - X B\|` for every
bounded operator {lean}`X`. For $`g > 0`, every solution of $`A X - X B = Y` therefore satisfies
$`\|X\| \le \|Y\| / g`. -/
theorem mul_norm_le_norm_sylvester_apply_of_le_re_inner_of_re_inner_le {c g : ℝ}
    (hA : ∀ x, (c + g) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜)
    (hB : ∀ y, RCLike.re ⟪B y, y⟫_𝕜 ≤ c * ‖y‖ ^ 2) (X : F →L[𝕜] E) :
    g * ‖X‖ ≤ ‖A.sylvester B X‖ := by
  have hB' (y : F) : -c * ‖y‖ ^ 2 ≤ RCLike.re ⟪(-B) y, y⟫_𝕜 := by
    simpa [inner_neg_left] using hB y
  simpa [sub_eq_add_neg] using add_mul_norm_le_norm_comp_add_comp hA hB' X

/-- *The reverse separated Sylvester bound.* If the real part of the quadratic form of {lean}`A` is
at most {lean}`c` and that of {lean}`B` is at least $`c + g`, then $`g \|X\| \le \|A X - X B\|` for
every bounded operator {lean}`X`. For $`g > 0`, every solution of $`A X - X B = Y` therefore
satisfies $`\|X\| \le \|Y\| / g`. -/
theorem mul_norm_le_norm_sylvester_apply_of_re_inner_le_of_le_re_inner {c g : ℝ}
    (hA : ∀ x, RCLike.re ⟪A x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2)
    (hB : ∀ y, (c + g) * ‖y‖ ^ 2 ≤ RCLike.re ⟪B y, y⟫_𝕜) (X : F →L[𝕜] E) :
    g * ‖X‖ ≤ ‖A.sylvester B X‖ := by
  have hA' (x : E) : -c * ‖x‖ ^ 2 ≤ RCLike.re ⟪(-A) x, x⟫_𝕜 := by
    simpa [inner_neg_left] using hA x
  calc
    g * ‖X‖ ≤ ‖(-A) ∘L X + X ∘L B‖ := by
      simpa only [neg_add_cancel_left] using add_mul_norm_le_norm_comp_add_comp hA' hB X
    _ = ‖A.sylvester B X‖ := by
      rw [sylvester_apply, neg_comp, neg_add_eq_sub, norm_sub_rev]

end Bounds

section Eigenvectors

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- *The Sylvester equation on eigenvectors.* If {lean}`A` is symmetric, $`A u = \alpha u` and
$`B v = \beta v` with {lean}`α` real and $`\beta : \mathbb{k}`, then the coefficient of $`A X - X B`
between {lean}`v` and {lean}`u` is $`\alpha - \beta` times that of {lean}`X`. Only the space
containing {lean}`u` needs an inner product. -/
theorem inner_sylvester_apply_of_apply_eq_smul [InnerProductSpace 𝕜 E] [NormedSpace 𝕜 F]
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (X : F →L[𝕜] E) {α : ℝ} {β : 𝕜} {u : E} {v : F} (hu : A u = (α : 𝕜) • u)
    (hv : B v = β • v) :
    ⟪u, A.sylvester B X v⟫_𝕜 = ((α : 𝕜) - β) * ⟪u, X v⟫_𝕜 := by
  have hAu : ⟪u, A (X v)⟫_𝕜 = (α : 𝕜) * ⟪u, X v⟫_𝕜 := by
    rw [← hA.apply_clm u (X v), hu, inner_smul_left, RCLike.conj_ofReal]
  simp [hAu, hv, inner_sub_right, inner_smul_right, sub_mul]

/-- *The Sylvester operator on rank-one operators.* If {lean}`B` is symmetric, $`A u = \alpha u` and
$`B v = \beta v` with $`\alpha : \mathbb{k}` and {lean}`β` real, then the Sylvester operator acts on
{lean}`rankOne 𝕜 u v`, the map $`x \mapsto \langle v, x \rangle u`, as the scalar $`\alpha - \beta`.
Only the space containing {lean}`v` needs an inner product. -/
theorem sylvester_rankOne_of_apply_eq_smul [NormedSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} (hB : (B : F →ₗ[𝕜] F).IsSymmetric) {α : 𝕜} {β : ℝ}
    {u : E} {v : F} (hu : A u = α • u) (hv : B v = (β : 𝕜) • v) :
    A.sylvester B (rankOne 𝕜 u v) = (α - (β : 𝕜)) • rankOne 𝕜 u v := by
  ext x
  have hBv : ⟪v, B x⟫_𝕜 = (β : 𝕜) * ⟪v, x⟫_𝕜 := by
    rw [← hB.apply_clm v x, hv, inner_smul_left, RCLike.conj_ofReal]
  simp [hu, hBv, smul_smul, sub_smul, mul_comm]

end Eigenvectors

section Uniqueness

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {A : E →L[𝕜] E} {B : F →L[𝕜] F}

/-- *Uniqueness for the Sylvester equation.* If {lean}`B` is symmetric on a finite-dimensional space
and no real eigenvalue of {lean}`A` is an eigenvalue of {lean}`B`, the Sylvester operator
$`X \mapsto A X - X B` is injective. -/
theorem sylvester_injective (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : Disjoint (End.restrictedPointSpectrum (A : E →ₗ[𝕜] E) ⊤)
      (End.restrictedPointSpectrum (B : F →ₗ[𝕜] F) ⊤)) :
    Function.Injective (A.sylvester B) := by
  set v := hB.eigenvectorBasis rfl
  refine (injective_iff_map_eq_zero _).mpr fun X hX ↦ ?_
  -- `X` kills every eigenvector of `B`, since the eigenvalue would otherwise be shared with `A`.
  have hv (j) : X (v j) = 0 := by
    by_contra hne
    have hAX : A (X (v j)) = ((hB.eigenvalues rfl j : ℝ) : 𝕜) • X (v j) := by
      have hBv : B (v j) = ((hB.eigenvalues rfl j : ℝ) : 𝕜) • v j :=
        hB.apply_eigenvectorBasis rfl j
      have := congr($hX (v j))
      rw [sylvester_apply] at this
      simpa [sub_eq_zero, hBv] using this
    refine Set.disjoint_left.mp h (End.mem_restrictedPointSpectrum Submodule.mem_top hne hAX) ?_
    rw [End.restrictedPointSpectrum_top]
    exact hB.hasEigenvalue_eigenvalues rfl j
  exact ContinuousLinearMap.coe_injective (v.toBasis.ext fun j ↦ by simpa using hv j)

/-- *Bijectivity of the Sylvester operator.* In finite dimension, if {lean}`B` is symmetric and no
real eigenvalue of {lean}`A` is an eigenvalue of {lean}`B`, then for every $`C` the Sylvester
equation $`A X - X B = C` has exactly one solution. -/
theorem sylvester_bijective [FiniteDimensional 𝕜 E] (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : Disjoint (End.restrictedPointSpectrum (A : E →ₗ[𝕜] E) ⊤)
      (End.restrictedPointSpectrum (B : F →ₗ[𝕜] F) ⊤)) :
    Function.Bijective (A.sylvester B) :=
  ⟨sylvester_injective hB h, (LinearMap.injective_iff_surjective
    (f := (A.sylvester B : (F →L[𝕜] E) →ₗ[𝕜] F →L[𝕜] E))).mp (sylvester_injective hB h)⟩

end Uniqueness

section FiniteDimensional

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {A : E →L[𝕜] E} {B : F →L[𝕜] F} [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {n m : ℕ}

/-- *The Sylvester equation in eigenbases.* For symmetric {lean}`A` and {lean}`B` with ordered
orthonormal eigenbases $`(u_i)`, $`(v_j)` and eigenvalues $`(\alpha_i)`, $`(\beta_j)`, the matrix
coefficients of $`C = A X - X B` are $`C_{ij} = (\alpha_i - \beta_j) X_{ij}`, where
$`X_{ij} = \langle u_i, X v_j \rangle`. -/
theorem inner_sylvester_apply_eigenvectorBasis (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric) (hn : finrank 𝕜 E = n) (hm : finrank 𝕜 F = m)
    (X : F →L[𝕜] E) (i : Fin n) (j : Fin m) :
    ⟪hA.eigenvectorBasis hn i, A.sylvester B X (hB.eigenvectorBasis hm j)⟫_𝕜 =
      ((hA.eigenvalues hn i - hB.eigenvalues hm j : ℝ) : 𝕜) *
        ⟪hA.eigenvectorBasis hn i, X (hB.eigenvectorBasis hm j)⟫_𝕜 := by
  simpa only [RCLike.ofReal_sub] using
    inner_sylvester_apply_of_apply_eq_smul hA X (hA.apply_eigenvectorBasis hn i)
      (hB.apply_eigenvectorBasis hm j)

/-- *The solved form of the Sylvester equation in eigenbases.* For symmetric {lean}`A` and
{lean}`B`, the matrix coefficient $`X_{ij} = \langle u_i, X v_j \rangle` is
$`(\alpha_i - \beta_j)^{-1}` times the coefficient $`C_{ij}` of $`C = A X - X B`, provided
$`\alpha_i \ne \beta_j`. -/
theorem inner_eigenvectorBasis_apply_eq_inv_mul_inner_sylvester_apply
    (hA : (A : E →ₗ[𝕜] E).IsSymmetric) (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (hn : finrank 𝕜 E = n) (hm : finrank 𝕜 F = m) (X : F →L[𝕜] E) (i : Fin n) (j : Fin m)
    (hij : hA.eigenvalues hn i - hB.eigenvalues hm j ≠ 0) :
    ⟪hA.eigenvectorBasis hn i, X (hB.eigenvectorBasis hm j)⟫_𝕜 =
      ((hA.eigenvalues hn i - hB.eigenvalues hm j)⁻¹ : ℝ) *
        ⟪hA.eigenvectorBasis hn i, A.sylvester B X (hB.eigenvectorBasis hm j)⟫_𝕜 := by
  have hij' : ((hA.eigenvalues hn i - hB.eigenvalues hm j : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr hij
  rw [inner_sylvester_apply_eigenvectorBasis hA hB hn hm X i j]
  push_cast at hij' ⊢
  field_simp

/-- *The canonical solution of the Sylvester equation.* In finite dimension, let {lean}`A` and
{lean}`B` be symmetric with ordered orthonormal eigenbases $`(u_i)`, $`(v_j)` and eigenvalues
$`(\alpha_i)`, $`(\beta_j)`, and suppose no real eigenvalue of {lean}`A` is an eigenvalue of
{lean}`B`. Then the operator whose coefficients are
$`\langle u_i, C v_j \rangle / (\alpha_i - \beta_j)`, namely the sum of
$`(\alpha_i - \beta_j)^{-1} \langle u_i, C v_j \rangle` times the rank-one operators
$`\operatorname{rankOne}(\mathbb{k}, u_i, v_j) : x \mapsto \langle v_j, x \rangle u_i`, solves
$`A X - X B = C`. -/
theorem sylvester_sum_eigenvectorBasis (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric) (hn : finrank 𝕜 E = n) (hm : finrank 𝕜 F = m)
    (h : Disjoint (End.restrictedPointSpectrum (A : E →ₗ[𝕜] E) ⊤)
      (End.restrictedPointSpectrum (B : F →ₗ[𝕜] F) ⊤)) (C : F →L[𝕜] E) :
    A.sylvester B (∑ i, ∑ j,
      ((((hA.eigenvalues hn i - hB.eigenvalues hm j)⁻¹ : ℝ) : 𝕜) *
          ⟪hA.eigenvectorBasis hn i, C (hB.eigenvectorBasis hm j)⟫_𝕜) •
        rankOne 𝕜 (hA.eigenvectorBasis hn i) (hB.eigenvectorBasis hm j)) = C := by
  conv_rhs => rw [← (hA.eigenvectorBasis hn).sum_inner_smul_rankOne (hB.eigenvectorBasis hm) C]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : (hA.eigenvalues hn i : 𝕜) - (hB.eigenvalues hm j : 𝕜) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (hA.eigenvalues_ne_eigenvalues_of_disjoint hB hn hm h i j)
  rw [sylvester_rankOne_of_apply_eq_smul hB (hA.apply_eigenvectorBasis hn i)
    (hB.apply_eigenvectorBasis hm j), smul_smul]
  congr 1
  push_cast
  field_simp

/-- *The solution of the Sylvester equation.* In finite dimension, if {lean}`A` and {lean}`B` are
symmetric and no real eigenvalue of {lean}`A` is an eigenvalue of {lean}`B`, then {lean}`X` solves
$`A X - X B = C` exactly when its coefficients in ordered orthonormal eigenbases $`(u_i)`, $`(v_j)`
of {lean}`A` and {lean}`B` are $`\langle u_i, C v_j \rangle / (\alpha_i - \beta_j)`. -/
theorem sylvester_apply_eq_iff (hA : (A : E →ₗ[𝕜] E).IsSymmetric) (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (hn : finrank 𝕜 E = n) (hm : finrank 𝕜 F = m)
    (h : Disjoint (End.restrictedPointSpectrum (A : E →ₗ[𝕜] E) ⊤)
      (End.restrictedPointSpectrum (B : F →ₗ[𝕜] F) ⊤)) {X C : F →L[𝕜] E} :
    A.sylvester B X = C ↔ X = ∑ i, ∑ j,
      ((((hA.eigenvalues hn i - hB.eigenvalues hm j)⁻¹ : ℝ) : 𝕜) *
          ⟪hA.eigenvectorBasis hn i, C (hB.eigenvectorBasis hm j)⟫_𝕜) •
        rankOne 𝕜 (hA.eigenvectorBasis hn i) (hB.eigenvectorBasis hm j) := by
  constructor
  · intro hX
    exact sylvester_injective hB h
      (hX.trans (sylvester_sum_eigenvectorBasis hA hB hn hm h C).symm)
  · rintro rfl
    exact sylvester_sum_eigenvectorBasis hA hB hn hm h C

end FiniteDimensional

end ContinuousLinearMap
