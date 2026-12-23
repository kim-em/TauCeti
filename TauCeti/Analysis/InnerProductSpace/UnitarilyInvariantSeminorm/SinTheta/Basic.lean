/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Sylvester.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Davis–Kahan $`\sin \Theta` theorems in unitarily invariant seminorms

Let $`A` be a symmetric operator on a finite-dimensional inner product space $`E` and $`U` an
$`A`-invariant subspace. This file bounds, in every unitarily invariant seminorm $`N`, how far a
second subspace sticks out of $`U`, under an interval/exterior separation of spectra. The bounds
have constant $`1`.

## The residual form

Let $`M` be a symmetric operator on a second finite-dimensional space $`F` and $`X : F \to E` any
linear map, with residual $`R = A X - X M`. If the eigenvalues of $`M` lie in $`[a, b]` and those of
$`A` on $`U^{\perp}` lie outside $`(a - \delta, b + \delta)`, then

  $`\delta N(P_{U^{\perp}} X) \le N(R)`.

The projection $`P_{U^{\perp}}` commutes with $`A`, so $`Y = P_{U^{\perp}} X` solves the Sylvester
equation $`A Y - Y M = P_{U^{\perp}} R`. Since $`Y` takes values in $`U^{\perp}`, the
interval/exterior Sylvester bound on invariant subspaces gives
$`\delta N(Y) \le N(P_{U^{\perp}} R) \le N(R)`. When $`X` is an isometry with range $`Z`,
$`P_{U^{\perp}} X` is the directed sine map from $`Z` towards $`U`; when moreover
$`M = X^{\dagger} A X` is the compression of $`A` to $`Z`, $`R` is the Ritz residual.

## The perturbation form

Let $`B` be a second symmetric operator on $`E` and $`V` a $`B`-invariant subspace. If the
eigenvalues of $`A` on $`U` lie in $`[a, b]` and those of $`B` on $`V^{\perp}` lie outside
$`(a - \delta, b + \delta)`, then the directed sine map $`P_{V^{\perp}} P_U` from $`U` towards $`V`
satisfies

  $`\delta N(P_{V^{\perp}} P_U) \le N(B - A)`,

and the same holds with the roles of the interval and its exterior exchanged. Here
$`Y = P_{V^{\perp}} P_U` takes values in $`V^{\perp}`, vanishes on $`U^{\perp}`, and solves
$`B Y - Y A = P_{V^{\perp}} (B - A) P_U`, so the interval/exterior Sylvester bound on invariant
subspaces gives $`\delta N(Y) \le N(P_{V^{\perp}} (B - A) P_U) \le N(B - A)`. The dimension-free
operator-norm form under quadratic-form separation is
{name (scope := "TauCeti.Analysis.InnerProductSpace.Projection.SinTheta")}`Submodule.mul_norm_starProjection_comp_starProjection_le_norm_sub`.

## Main results

* {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_starProjection_comp_le_map_sylvester_apply`:
  the residual $`\sin \Theta` theorem $`\delta N(P_{U^{\perp}} X) \le N(A X - X M)`.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_starProjection_comp_starProjection_le_map_sub`,
  {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_starProjection_comp_starProjection_le_map_sub_swap`:
  the perturbation $`\sin \Theta` theorem $`\delta N(P_{V^{\perp}} P_U) \le N(B - A)`, in both
  orientations of the interval/exterior separation.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.map_sylvester_starProjection_comp_starProjection_le`:
  on the directed sine map, $`N(B Y - Y A) \le N(B - A)`, which turns every Sylvester bound into a
  perturbation $`\sin \Theta` bound.

## References

* C. Davis, W. M. Kahan, _The rotation of eigenvectors by a perturbation. III_,
  SIAM J. Numer. Anal. *7* (1970), 1–46.
* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997), §VII.3.
-/

public section

open Module

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {a b δ : ℝ}

omit [FiniteDimensional 𝕜 E] in
/-- The orthogonal complement of a subspace invariant under a symmetric operator is invariant. -/
private theorem apply_mem_orthogonal_of_isSymmetric {A : E →L[𝕜] E}
    (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {U : Submodule 𝕜 E} (hU : ∀ x ∈ U, A x ∈ U) :
    ∀ x ∈ Uᗮ, A x ∈ Uᗮ := fun _ hx ↦
  hA.orthogonalComplement_mem_invtSubmodule (p := U) (fun y hy ↦ hU y hy) hx

/-- *The residual Davis–Kahan $`\sin \Theta` theorem.* Let {lean}`A` and {lean}`M` be symmetric
operators on finite-dimensional inner product spaces {lean}`E` and {lean}`F`, let {lean}`U` be
invariant under {lean}`A`, and let $`X : F \to E` be linear. If the eigenvalues of {lean}`M` lie in
$`[a, b]` and those of {lean}`A` on {lean}`Uᗮ` lie outside $`(a - \delta, b + \delta)`, then
$`\delta N(P_{U^{\perp}} X) \le N(A X - X M)` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_starProjection_comp_le_map_sylvester_apply (N : UnitarilyInvariantSeminorm 𝕜 F E)
    {A : E →L[𝕜] E} {M : F →L[𝕜] F} (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hM : (M : F →ₗ[𝕜] F).IsSymmetric) {U : Submodule 𝕜 E} (hU : ∀ x ∈ U, A x ∈ U)
    (h : End.PointIntervalExteriorGap (M : F →ₗ[𝕜] F) ⊤ (A : E →ₗ[𝕜] E) Uᗮ a b δ)
    (X : F →L[𝕜] E) :
    δ * N (Uᗮ.starProjection ∘L X) ≤ N (A.sylvester M X) := by
  have hU' := apply_mem_orthogonal_of_isSymmetric hA hU
  -- `Y = P_{Uᗮ} X` solves `A Y - Y M = P_{Uᗮ} (A X - X M)`.
  have hsyl : A.sylvester M (Uᗮ.starProjection ∘L X) = Uᗮ.starProjection ∘L A.sylvester M X := by
    have hcomm : ∀ y, Uᗮ.starProjection (A y) = A (Uᗮ.starProjection y) :=
      hA.starProjection_apply_comm fun y hy ↦ hU' y hy
    ext y
    simp only [ContinuousLinearMap.sylvester_apply, sub_apply, ContinuousLinearMap.comp_apply,
      map_sub, hcomm]
  calc δ * N (Uᗮ.starProjection ∘L X) ≤ N (A.sylvester M (Uᗮ.starProjection ∘L X)) :=
        N.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap_of_mem hA hM hU'
          (fun _ _ ↦ Submodule.mem_top) h (fun y ↦ Uᗮ.starProjection_apply_mem (X y))
          fun y hy ↦ by simp_all [Submodule.top_orthogonal_eq_bot]
    _ ≤ N (A.sylvester M X) := hsyl ▸ N.map_starProjection_comp_le Uᗮ _

/-- On the directed sine map $`P_{V^{\perp}} P_U` from an {lean}`A`-invariant subspace {lean}`U`
towards a {lean}`B`-invariant subspace {lean}`V`, the Sylvester operator $`Y \mapsto B Y - Y A` is
$`P_{V^{\perp}} (B - A) P_U`, so its unitarily invariant seminorm is at most $`N(B - A)`. -/
theorem map_sylvester_starProjection_comp_starProjection_le
    (N : UnitarilyInvariantSeminorm 𝕜 E E) {A B : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : E →ₗ[𝕜] E).IsSymmetric) {U V : Submodule 𝕜 E} (hU : ∀ x ∈ U, A x ∈ U)
    (hV : ∀ x ∈ V, B x ∈ V) :
    N (B.sylvester A (Vᗮ.starProjection ∘L U.starProjection)) ≤ N (B - A) := by
  have hcommA : ∀ y, U.starProjection (A y) = A (U.starProjection y) :=
    hA.starProjection_apply_comm fun y hy ↦ hU y hy
  have hcommB : ∀ y, Vᗮ.starProjection (B y) = B (Vᗮ.starProjection y) :=
    hB.starProjection_apply_comm fun y hy ↦ apply_mem_orthogonal_of_isSymmetric hB hV y hy
  have hsyl : B.sylvester A (Vᗮ.starProjection ∘L U.starProjection) =
      Vᗮ.starProjection ∘L (B - A) ∘L U.starProjection := by
    ext x
    simp only [ContinuousLinearMap.sylvester_apply, sub_apply, ContinuousLinearMap.comp_apply,
      map_sub, hcommA, hcommB]
  calc N (B.sylvester A (Vᗮ.starProjection ∘L U.starProjection))
      ≤ N ((B - A) ∘L U.starProjection) := hsyl ▸ N.map_starProjection_comp_le Vᗮ _
    _ ≤ N (B - A) := N.map_comp_starProjection_le U _

/-- *The perturbation Davis–Kahan $`\sin \Theta` theorem.* Let {lean}`A` and {lean}`B` be symmetric
operators on a finite-dimensional inner product space, let {lean}`U` be invariant under {lean}`A`
and {lean}`V` invariant under {lean}`B`. If the eigenvalues of {lean}`A` on {lean}`U` lie in
$`[a, b]` and those of {lean}`B` on {lean}`Vᗮ` lie outside $`(a - \delta, b + \delta)`, then the
directed sine map $`P_{V^{\perp}} P_U` from {lean}`U` towards {lean}`V` satisfies
$`\delta N(P_{V^{\perp}} P_U) \le N(B - A)` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_starProjection_comp_starProjection_le_map_sub
    (N : UnitarilyInvariantSeminorm 𝕜 E E) {A B : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : E →ₗ[𝕜] E).IsSymmetric) {U V : Submodule 𝕜 E} (hU : ∀ x ∈ U, A x ∈ U)
    (hV : ∀ x ∈ V, B x ∈ V)
    (h : End.PointIntervalExteriorGap (A : E →ₗ[𝕜] E) U (B : E →ₗ[𝕜] E) Vᗮ a b δ) :
    δ * N (Vᗮ.starProjection ∘L U.starProjection) ≤ N (B - A) :=
  calc δ * N (Vᗮ.starProjection ∘L U.starProjection)
      ≤ N (B.sylvester A (Vᗮ.starProjection ∘L U.starProjection)) :=
        N.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap_of_mem hB hA
          (apply_mem_orthogonal_of_isSymmetric hB hV) hU h (fun x ↦ Vᗮ.starProjection_apply_mem _)
          fun x hx ↦ by simp [U.starProjection_apply_eq_zero_iff.mpr hx]
    _ ≤ N (B - A) := N.map_sylvester_starProjection_comp_starProjection_le hA hB hU hV

/-- *The perturbation Davis–Kahan $`\sin \Theta` theorem, reversed orientation.* Let {lean}`A` and
{lean}`B` be symmetric operators on a finite-dimensional inner product space, let {lean}`U` be
invariant under {lean}`A` and {lean}`V` invariant under {lean}`B`. If the eigenvalues of {lean}`B`
on {lean}`Vᗮ` lie in $`[a, b]` and those of {lean}`A` on {lean}`U` lie outside
$`(a - \delta, b + \delta)`, then the directed sine map $`P_{V^{\perp}} P_U` from {lean}`U` towards
{lean}`V` satisfies $`\delta N(P_{V^{\perp}} P_U) \le N(B - A)` for every unitarily invariant
seminorm {lean}`N`.
-/
theorem mul_map_starProjection_comp_starProjection_le_map_sub_swap
    (N : UnitarilyInvariantSeminorm 𝕜 E E) {A B : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : E →ₗ[𝕜] E).IsSymmetric) {U V : Submodule 𝕜 E} (hU : ∀ x ∈ U, A x ∈ U)
    (hV : ∀ x ∈ V, B x ∈ V)
    (h : End.PointIntervalExteriorGap (B : E →ₗ[𝕜] E) Vᗮ (A : E →ₗ[𝕜] E) U a b δ) :
    δ * N (Vᗮ.starProjection ∘L U.starProjection) ≤ N (B - A) :=
  calc δ * N (Vᗮ.starProjection ∘L U.starProjection)
      ≤ N (B.sylvester A (Vᗮ.starProjection ∘L U.starProjection)) :=
        N.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_of_mem hB hA
          (apply_mem_orthogonal_of_isSymmetric hB hV) hU h (fun x ↦ Vᗮ.starProjection_apply_mem _)
          fun x hx ↦ by simp [U.starProjection_apply_eq_zero_iff.mpr hx]
    _ ≤ N (B - A) := N.map_sylvester_starProjection_comp_starProjection_le hA hB hU hV

end TauCeti.UnitarilyInvariantSeminorm
