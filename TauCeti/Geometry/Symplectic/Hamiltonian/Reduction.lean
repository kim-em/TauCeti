/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap

import TauCeti.Geometry.Manifold.MFDeriv.Curve
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian dynamics on reduced spaces

Symplectic reduction produces a manifold $`Z` with two smooth maps out of it, a map $`i : Z \to M`
into a manifold with a two-form $`\sigma` and a map $`p : Z \to Q` onto a manifold with a two-form
$`\eta`, such that

$`p^* \eta = i^* \sigma`.

For Marsden–Weinstein–Meyer reduction, $`Z = \mu^{-1}(c)` is a regular level of a moment map, $`i`
its inclusion, $`p : Z \to Z / G_c` the orbit projection and $`\eta` the reduced symplectic form
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Descent")}`TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq`).
This file shows that Hamiltonian dynamics descends along such data. Let $`f : M \to \mathbb{R}` and
$`F : Q \to \mathbb{R}` be related by $`f \circ i = F \circ p`, as a function invariant under the
symmetry is related to the function it induces on the reduced space.

* If a tangent vector $`Y` of $`Z` at $`z` is carried by $`\operatorname{di}` to the value at
  $`i(z)` of a Hamiltonian vector field $`X` of $`f`, then $`\operatorname{dp}(Y)` satisfies the
  Hamiltonian equation of $`F` at $`p(z)` on the image of $`\operatorname{dp}`:
  $`\eta(dp(Y), dp(v)) = \operatorname{dF}(dp(v))`
  ({forward}`TauCeti.SmoothTwoForm.eval₂_mfderiv_eq_mvfderiv_of_mpullback_eq`). Where $`\eta` is
  nondegenerate and $`\operatorname{dp}` is surjective, $`dp Y = X_F(p z)`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_eq_hamiltonianVectorField_of_mpullback_eq`).
* Hence *the bracket of reduced functions is the reduction of the bracket*: if moreover
  $`g \circ i = G \circ p` and $`X_g(i z)` is tangent to $`Z`, then
  $`\{F, G\}(p(z)) = \{f, g\}(i(z))`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_eq_of_mpullback_eq`).
* Hence *Hamiltonian flows descend*: if a differentiable curve $`\gamma` in $`Z` is carried by $`i`
  to an integral curve of $`X`, then $`p \circ \gamma` is an integral curve of $`X_F`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isMIntegralCurve_comp_of_mpullback_eq`).

None of these statements needs $`\sigma` to be closed, $`p` to be a quotient map, or $`i` to be an
immersion, and the first two are pointwise. For $`Z = M` and $`i = \operatorname{id}` they recover
the naturality of Hamiltonian vector fields under a map pulling one form back to another
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality")}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_hamiltonianVectorField_comp`).

For a level of a moment map $`\mu`, whose tangent spaces are $`\ker d\mu`, the tangency hypothesis
is *Noether's theorem*: a Hamiltonian vector field of $`f` lies in $`\ker d\mu_x` exactly when
$`df_x` vanishes on all generated vector fields $`\xi_M`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.mem_ker_differential_iff_of_isHamiltonianVectorField`). So
for infinitesimally invariant Hamiltonians the Hamiltonian vector field of the reduced function is
the projection of a lift of the original one
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mfderiv_eq_and_mfderiv_eq_hamiltonianVectorField`),
and the reduced bracket is the reduction of the bracket
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_of_mpullback_eq`).

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_eq_hamiltonianVectorField_of_mpullback_eq`:
  $`dp Y = X_F(p z)` when $`di Y = X_f(i z)`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_eq_of_mpullback_eq`:
  $`\{F, G\}(p(z)) = \{f, g\}(i(z))`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isMIntegralCurve_comp_of_mpullback_eq`: integral
  curves of $`X_f` through $`Z` project to integral curves of $`X_F`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_mfderiv_eq_and_mfderiv_eq_hamiltonianVectorField`,
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_of_mpullback_eq`: the specialization
  to invariant Hamiltonians on a level of a moment map.

## References

* J. Marsden, A. Weinstein, _Reduction of symplectic manifolds with symmetry_, Reports on
  Mathematical Physics 5 (1974), 121–130 (reduction of Hamiltonian dynamics).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction for invariant Hamiltonians).
* J. Marsden, T. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Springer, 1999,
  Section 1.2 and Chapter 10 (Poisson reduction of brackets).
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M E' H' Q E₀ H₀ Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace Z] [ChartedSpace H₀ Z] [IsManifold I₀ ∞ Z]
  {σ : SmoothTwoForm I M} {η : SmoothTwoForm J Q} {i : Z → M} {p : Z → Q}
  (hi : ContMDiff I₀ I ∞ i) (hp : ContMDiff I₀ J ∞ p)
  (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ)
  {f g : M → ℝ} {F G : Q → ℝ} {X : (x : M) → TangentSpace I x} {z : Z}

include hpi

/-- *The Hamiltonian equation descends.* Let $`p^* \eta = i^* \sigma`, let {lean}`X` be a
Hamiltonian vector field of {lean}`f` for {lean}`σ`, and let $`f \circ i = F \circ p`. If
$`\operatorname{di}(Y) = X(i(z))`, then $`\operatorname{dp}(Y)` satisfies the Hamiltonian equation
of {lean}`F` on the image of $`\operatorname{dp}`: $`\eta(dp(Y), dp(v)) = \operatorname{dF}(dp(v))`.
No nondegeneracy is needed. -/
theorem eval₂_mfderiv_eq_mvfderiv_of_mpullback_eq (hX : σ.IsHamiltonianVectorField f X)
    (hfF : f ∘ i = F ∘ p) (hf : MDifferentiableAt I 𝓘(ℝ) f (i z))
    (hF : MDifferentiableAt J 𝓘(ℝ) F (p z)) {Y : TangentSpace I₀ z}
    (hY : mfderiv I₀ I i z Y = X (i z)) (v : TangentSpace I₀ z) :
    SmoothBundleForm.eval₂ η (p z) (mfderiv I₀ J p z Y) (mfderiv I₀ J p z v) =
      mvfderiv J F (p z) (mfderiv I₀ J p z v) := by
  -- Both sides are `σ(X(i z), di v) = df(di v) = d(f ∘ i)(v) = d(F ∘ p)(v)`.
  rw [← SmoothForm.eval₂_mpullback p hp, hpi, SmoothForm.eval₂_mpullback, hY,
    isHamiltonianVectorField_iff.1 hX,
    ← mvfderiv_comp_apply z hf ((hi z).mdifferentiableAt (by simp)), hfF,
    mvfderiv_comp_apply z hF ((hp z).mdifferentiableAt (by simp))]

namespace IsNondegenerate

variable [FiniteDimensional ℝ E'] (hη : η.IsNondegenerate)
include hη

/-- *Hamiltonian vector fields descend.* Let $`p^* \eta = i^* \sigma` with {lean}`η` nondegenerate,
let {lean}`X` be a Hamiltonian vector field of {lean}`f` for {lean}`σ`, and let
$`f \circ i = F \circ p`. At a point {lean}`z` where $`\operatorname{dp}` is surjective, a tangent
vector {lean}`Y` with $`\operatorname{di}(Y) = X(i(z))` projects to the Hamiltonian vector field of
{lean}`F`: $`dp Y = X_F(p z)`. -/
theorem mfderiv_eq_hamiltonianVectorField_of_mpullback_eq (hX : σ.IsHamiltonianVectorField f X)
    (hfF : f ∘ i = F ∘ p) (hf : MDifferentiableAt I 𝓘(ℝ) f (i z))
    (hF : MDifferentiableAt J 𝓘(ℝ) F (p z)) (hsurj : Surjective (mfderiv I₀ J p z))
    {Y : TangentSpace I₀ z} (hY : mfderiv I₀ I i z Y = X (i z)) :
    mfderiv I₀ J p z Y = η.hamiltonianVectorField F (p z) := by
  refine (hη.isInvertible_flat (p z)).injective (ContinuousLinearMap.ext fun w ↦ ?_)
  obtain ⟨v, rfl⟩ := hsurj w
  rw [flat_apply, flat_apply, hη.eval₂_hamiltonianVectorField,
    eval₂_mfderiv_eq_mvfderiv_of_mpullback_eq hi hp hpi hX hfF hf hF hY]

/-- *The bracket of reduced functions is the reduction of the bracket.* Let $`p^* \eta = i^* \sigma`
with {lean}`σ` and {lean}`η` nondegenerate, and let $`f \circ i = F \circ p` and
$`g \circ i = G \circ p`. At a point {lean}`z` where $`\operatorname{dp}` is surjective and the
Hamiltonian vector field of {lean}`g` at {lean}`i z` is tangent to {lean}`Z`, that is, lies in the
image of $`\operatorname{di}`, the Poisson brackets agree: $`\{F, G\}(p(z)) = \{f, g\}(i(z))`. -/
theorem poissonBracket_eq_of_mpullback_eq [FiniteDimensional ℝ E] (hσ : σ.IsNondegenerate)
    (hfF : f ∘ i = F ∘ p) (hgG : g ∘ i = G ∘ p) (hf : MDifferentiableAt I 𝓘(ℝ) f (i z))
    (hF : MDifferentiableAt J 𝓘(ℝ) F (p z)) (hg : MDifferentiableAt I 𝓘(ℝ) g (i z))
    (hG : MDifferentiableAt J 𝓘(ℝ) G (p z)) (hsurj : Surjective (mfderiv I₀ J p z))
    (htan : σ.hamiltonianVectorField g (i z) ∈ LinearMap.range (mfderiv I₀ I i z).toLinearMap) :
    η.poissonBracket F G (p z) = σ.poissonBracket f g (i z) := by
  obtain ⟨Y, hY⟩ := htan
  -- `{F, G} = dF(X_G) = dF(dp Y) = d(F ∘ p)(Y) = d(f ∘ i)(Y) = df(X_g) = {f, g}`.
  rw [η.poissonBracket_eq_mvfderiv, σ.poissonBracket_eq_mvfderiv,
    ← hη.mfderiv_eq_hamiltonianVectorField_of_mpullback_eq hi hp hpi
      (hσ.isHamiltonianVectorField_hamiltonianVectorField g) hgG hg hG hsurj hY,
    ← mvfderiv_comp_apply z hF ((hp z).mdifferentiableAt (by simp)), ← hfF,
    mvfderiv_comp_apply z hf ((hi z).mdifferentiableAt (by simp))]
  exact congrArg _ hY

/-- *Hamiltonian flows descend.* Let $`p^* \eta = i^* \sigma` with {lean}`η` nondegenerate, let
{lean}`X` be a Hamiltonian vector field of {lean}`f` for {lean}`σ`, and let
$`f \circ i = F \circ p`. If a differentiable curve {lean}`γ` in {lean}`Z` is carried by {lean}`i`
to an integral curve of {lean}`X`, and $`\operatorname{dp}` is surjective along {lean}`γ`, then
$`p \circ \gamma` is an integral curve of the Hamiltonian vector field of {lean}`F`. -/
theorem isMIntegralCurve_comp_of_mpullback_eq (hX : σ.IsHamiltonianVectorField f X)
    (hfF : f ∘ i = F ∘ p) {γ : ℝ → Z} (hγ : ∀ t, MDifferentiableAt 𝓘(ℝ) I₀ γ t)
    (hiγ : IsMIntegralCurve (i ∘ γ) X) (hsurj : ∀ t, Surjective (mfderiv I₀ J p (γ t)))
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (i (γ t)))
    (hF : ∀ t, MDifferentiableAt J 𝓘(ℝ) F (p (γ t))) :
    IsMIntegralCurve (p ∘ γ) (η.hamiltonianVectorField F) := fun t ↦ by
  have hdi := (hi (γ t)).mdifferentiableAt (by simp)
  have hdp := (hp (γ t)).mdifferentiableAt (by simp)
  -- The velocity `Y` of `γ` is a lift of `X`, since `di Y` is the velocity of `i ∘ γ`.
  have hY : mfderiv I₀ I i (γ t) (Manifold.curveVelocity I₀ γ t) = X (i (γ t)) := by
    rw [← Manifold.curveVelocityWithin_univ, ← Manifold.curveVelocityWithin_map hdi
      uniqueDiffWithinAt_univ (hγ t).mdifferentiableWithinAt]
    exact Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt (hiγ t).hasMFDerivWithinAt
      uniqueDiffWithinAt_univ
  have hpY := hη.mfderiv_eq_hamiltonianVectorField_of_mpullback_eq hi hp hpi hX hfF (hf t) (hF t)
    (hsurj t) hY
  -- So `p ∘ γ` has velocity `dp Y = X_F`.
  have hvel := Manifold.curveVelocityWithin_map hdp uniqueDiffWithinAt_univ
    (hγ t).mdifferentiableWithinAt
  rw [Manifold.curveVelocityWithin_univ, Manifold.curveVelocityWithin_univ, hpY] at hvel
  simpa [hvel] using Manifold.hasMFDerivAt_curveVelocity (hdp.comp t (hγ t))

end IsNondegenerate

/-! ### Invariant Hamiltonians on a level of a moment map -/

namespace IsMomentMap

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {a : InfinitesimalAction 𝔤 I M}
  {μ : M → Module.Dual ℝ 𝔤} (h : σ.IsMomentMap a μ)
  (hrange : LinearMap.range (mfderiv I₀ I i z).toLinearMap = LinearMap.ker (h.differential (i z)))
include h hrange

/-- *Invariant Hamiltonians on a level.* Let $`i : Z \to M` have tangent images the kernels of the
differential of a moment map {lean}`μ`, as the inclusion of a level of {lean}`μ` does, let
$`p^* \eta = i^* \sigma` with {lean}`η` nondegenerate, and let $`f \circ i = F \circ p`. If the
derivative of {lean}`f` at {lean}`i z` vanishes along every generated vector field $`\xi_M`, then a
Hamiltonian vector field {lean}`X` of {lean}`f` lifts to a tangent vector $`Y` of {lean}`Z` at
{lean}`z`, and wherever $`\operatorname{dp}` is surjective every such lift projects to the
Hamiltonian vector field of {lean}`F`.
-/
theorem exists_mfderiv_eq_and_mfderiv_eq_hamiltonianVectorField [FiniteDimensional ℝ E']
    (hη : η.IsNondegenerate) (hX : σ.IsHamiltonianVectorField f X) (hfF : f ∘ i = F ∘ p)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (i z)) (hF : MDifferentiableAt J 𝓘(ℝ) F (p z))
    (hsurj : Surjective (mfderiv I₀ J p z)) (hinv : ∀ ξ, mvfderiv I f (i z) (a ξ (i z)) = 0) :
    ∃ Y : TangentSpace I₀ z, mfderiv I₀ I i z Y = X (i z) ∧
      mfderiv I₀ J p z Y = η.hamiltonianVectorField F (p z) := by
  obtain ⟨Y, hY⟩ : X (i z) ∈ LinearMap.range (mfderiv I₀ I i z).toLinearMap :=
    hrange ▸ (h.mem_ker_differential_iff_of_isHamiltonianVectorField hX (i z)).2 hinv
  exact ⟨Y, hY, hη.mfderiv_eq_hamiltonianVectorField_of_mpullback_eq hi hp hpi hX hfF hf hF hsurj
    hY⟩

/-- *Reduction of Poisson brackets on a level.* Let $`i : Z \to M` have tangent images the kernels
of the differential of a moment map {lean}`μ`, as the inclusion of a level of {lean}`μ` does, and
let $`p^* \eta = i^* \sigma` with {lean}`σ` and {lean}`η` nondegenerate. Let
$`f \circ i = F \circ p` and $`g \circ i = G \circ p`, where the derivative of {lean}`g` at
{lean}`i z` vanishes along every generated vector field $`\xi_M`. At a point {lean}`z` where
$`\operatorname{dp}` is surjective, $`\{F, G\}(p(z)) = \{f, g\}(i(z))`. -/
theorem poissonBracket_eq_of_mpullback_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hσ : σ.IsNondegenerate) (hη : η.IsNondegenerate) (hfF : f ∘ i = F ∘ p)
    (hgG : g ∘ i = G ∘ p) (hf : MDifferentiableAt I 𝓘(ℝ) f (i z))
    (hF : MDifferentiableAt J 𝓘(ℝ) F (p z)) (hg : MDifferentiableAt I 𝓘(ℝ) g (i z))
    (hG : MDifferentiableAt J 𝓘(ℝ) G (p z)) (hsurj : Surjective (mfderiv I₀ J p z))
    (hinv : ∀ ξ, mvfderiv I g (i z) (a ξ (i z)) = 0) :
    η.poissonBracket F G (p z) = σ.poissonBracket f g (i z) :=
  hη.poissonBracket_eq_of_mpullback_eq hi hp hpi hσ hfF hgG hf hF hg hG hsurj <| hrange ▸
    (h.mem_ker_differential_iff_of_isHamiltonianVectorField
      (hσ.isHamiltonianVectorField_hamiltonianVectorField g) (i z)).2 hinv

end IsMomentMap

end SmoothTwoForm

end TauCeti
