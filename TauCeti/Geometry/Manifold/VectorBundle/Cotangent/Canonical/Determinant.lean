/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
public import TauCeti.Geometry.Manifold.VectorBundle.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical bundle is the determinant line of the cotangent bundle

Let $`M` be a manifold modelled on $`I`, a {name}`ModelWithCorners` for $`\Bbbk`, $`E` and $`H`,
with $`E` of finite dimension $`n`. Its canonical bundle $`K_M` is realised by
{name}`TauCeti.CanonicalBundle` of $`I` and $`M` as Mathlib's bundle of top-degree continuous
alternating forms on the tangent spaces, $`x \mapsto` (continuous $`\Bbbk`-valued alternating maps
on $`T_xM` in $`n` variables indexed by $`\operatorname{Fin}(n)`). The top exterior power
$`\bigwedge^n T^*M` of the cotangent bundle $`x \mapsto` (continuous $`\Bbbk`-linear maps from
$`T_xM` to $`\Bbbk`) is its determinant line the determinant bundle over 𝕜 with model fibre the
continuous 𝕜-linear forms on $`E` and fibre at $`x` the continuous 𝕜-linear forms on the tangent
space of $`I` at $`x`.

The two are the same line bundle: {forward}`TauCeti.CanonicalBundle.detCotangentDiffeomorph` is a
$`C^k` diffeomorphism of total spaces over the identity of $`M`, for every $`k`, which sends
$`dz_1 \land \cdots \land dz_n` to the form $`v \mapsto \det (dz_j (v_i))`
({forward}`TauCeti.CanonicalBundle.detCotangentDiffeomorph_ιMulti`). It is the case $`V = TM` of
{name}`TauCeti.DetBundle.dualAlternatingDiffeomorph`.

For a complex manifold, modelled on $`\mathcal{I}(\mathbb{C}, E)` at regularity $`\infty`, the
cotangent bundle is holomorphic, so is its determinant line
({name}`TauCeti.DetBundle.contMDiffVectorBundle`), and so is the canonical bundle
({name}`ContMDiffVectorBundle.continuousAlternatingMap`); taking $`k = \infty`, the identification
is a biholomorphism of total spaces.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, Section 2.2 (the
  canonical bundle $`K_X = \det \Omega_X`).
* Jean-Pierre Demailly, _Complex Analytic and Differential Geometry_, Chapter VII, (3.4).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.CanonicalBundle

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I M) in
/-- *The canonical bundle is the determinant line of the cotangent bundle.* The top exterior power
$`\bigwedge^n T^*M` of the cotangent bundle is identified with the canonical bundle $`K_M` of
top-degree forms on the tangent spaces, $`dz_1 \land \cdots \land dz_n` going to
$`v \mapsto \det (dz_j (v_i))`, by a $`C^k` diffeomorphism of total spaces over the identity of
{lean}`M`, for every {lean}`k`. On a complex manifold with $`k = \infty` it is a biholomorphism
between holomorphic line bundles. -/
def detCotangentDiffeomorph (k : ℕ∞ω) :
    TotalSpace 𝕜 (DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜))
      ≃ₘ^k⟮I.prod 𝓘(𝕜, 𝕜), I.prod 𝓘(𝕜, E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)⟯
      TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M) :=
  DetBundle.dualAlternatingDiffeomorph 𝕜 E (TangentSpace I) I k

/-- {name}`TauCeti.CanonicalBundle.detCotangentDiffeomorph` applies
{name}`TauCeti.DetBundle.dualAlternatingEquiv` in each fibre. -/
@[simp]
theorem detCotangentDiffeomorph_apply (k : ℕ∞ω)
    (p : TotalSpace 𝕜 (DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜))) :
    detCotangentDiffeomorph I M k p =
      ⟨p.proj, DetBundle.dualAlternatingEquiv 𝕜 E (TangentSpace I) p.proj p.snd⟩ :=
  DetBundle.dualAlternatingDiffeomorph_apply p

/-- The inverse of {name}`TauCeti.CanonicalBundle.detCotangentDiffeomorph` applies the inverse of
{name}`TauCeti.DetBundle.dualAlternatingEquiv` in each fibre. -/
@[simp]
theorem detCotangentDiffeomorph_symm_apply (k : ℕ∞ω)
    (p : TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M)) :
    (detCotangentDiffeomorph I M k).symm p =
      ⟨p.proj, (DetBundle.dualAlternatingEquiv 𝕜 E (TangentSpace I) p.proj).symm p.snd⟩ :=
  DetBundle.dualAlternatingDiffeomorph_symm_apply p

/-- {name}`TauCeti.CanonicalBundle.detCotangentDiffeomorph` sends $`dz_1 \land \cdots \land dz_n`
over {lean}`x` to the top-degree form $`v \mapsto \det (dz_j (v_i))` on $`T_xM`. -/
theorem detCotangentDiffeomorph_ιMulti (k : ℕ∞ω) (x : M)
    (dz : Fin (finrank 𝕜 (E →L[𝕜] 𝕜)) → TangentSpace I x →L[𝕜] 𝕜)
    (v : Fin (finrank 𝕜 E) → TangentSpace I x) :
    (detCotangentDiffeomorph I M k ⟨x, exteriorPower.ιMulti 𝕜 _ dz⟩).snd v =
      (Matrix.of fun i j ↦ dz j (v (Fin.cast ContinuousLinearMap.dual_finrank_eq i))).det := by
  rw [detCotangentDiffeomorph_apply, DetBundle.dualAlternatingEquiv_ιMulti_apply]

end TauCeti.CanonicalBundle
