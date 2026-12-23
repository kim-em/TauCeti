/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.Geometry.Manifold.Degree.StiefelRotation
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.Instances.Stiefel.Projection
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Geometry.Sphere.Equator
import scripts.DocRoles

set_option doc.verso true

/-!
# The Stiefel rotation family on fundamental classes

Let $`E` be a real inner product space of dimension $`n + 2`, with unit sphere $`S^{n+1}` and unit
tangent bundle the Stiefel manifold $`V_2(E)` of orthonormal pairs. The Stiefel rotation family
({name}`TauCeti.stiefelRotationFamily`)

$`\tau : V_2(E) \times S^1 \to S^{n+1} \times S^{n+1}`,
$`\tau ((u, v), z) = (u, \operatorname{Re} z \cdot u + \operatorname{Im} z \cdot v)`,

has degree $`\pm(1 + (-1)^n)` at its regular values
({name}`TauCeti.exists_degreeAtRegularValue_stiefelRotationFamily_eq`). This file reads that degree
in singular homology: for $`n \ge 1`, $`\tau` sends every integral fundamental class of
$`V_2(E) \times S^1` to $`\pm(1 + (-1)^n)` times any integral fundamental class of
$`S^{n+1} \times S^{n+1}`
({forward}`TauCeti.exists_singularHomologyMap_stiefelRotationFamily_eq_smul`). So the image is
$`\pm2` times a fundamental class for even $`n`
({forward}`TauCeti.singularHomologyMap_stiefelRotationFamily_eq_two_smul_or_eq_neg_two_smul`), and
zero for odd $`n`.

This is the identity $`\tau_*[\Sigma_p \times S^1] = \pm 2 [S^{m-1} \times S^{m-1}]` of the proof of
Proposition 6.17 of Barraud–Damian–Humilière–Oancea, for the even-dimensional sphere $`S^m`,
$`m = n + 2`, with $`\Sigma_p = V_2(T_p S^m)`. The fundamental classes are those of
{name}`TauCeti.IsFundamentalClass`, which need no orientation datum and no chart on the products; on
a compact connected manifold $`M` with a homological orientation they are $`[M]` and $`-[M]`
({name}`TauCeti.HomologicalOrientation.isFundamentalClass_iff_eq_or_eq_neg`).

The degree is read in homology through
{name}`TauCeti.Manifold.Orientation.exists_singularHomologyMap_eq_degreeAtRegularValue_smul`, which
applies to manifolds with product models such as these, at the regular values $`(p, q)` with
$`q \ne \pm p` ({name}`TauCeti.isRegularValue_stiefelRotationFamily`). It needs $`V_2(E) \times S^1`
to be connected, which holds for $`n \ge 1` ({name}`TauCeti.pathConnectedSpace_stiefel`). For
$`n = 0` the Stiefel manifold is $`O(2)`, with two components, on which a fundamental class may
carry independent signs.

## Main results

* {forward}`TauCeti.exists_singularHomologyMap_stiefelRotationFamily_eq_smul`: for $`n \ge 1`,
  $`\tau_* \mu` is $`\pm(1 + (-1)^n) \cdot \nu` for fundamental classes $`\mu` and $`\nu`.
* {forward}`TauCeti.singularHomologyMap_stiefelRotationFamily_eq_two_smul_or_eq_neg_two_smul`: for
  even $`n \ge 2`, $`\tau_* \mu = 2 \cdot \nu` or $`\tau_* \mu = -2 \cdot \nu`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.2 (proof of Proposition 6.17).
-/

public section

noncomputable section

open Metric Module AlgebraicTopology TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1 + 1)]

/-- *The Stiefel rotation family on fundamental classes.* For $`n \ge 1`, the Stiefel rotation
family $`\tau : V_2(E) \times S^1 \to S^{n+1} \times S^{n+1}` sends any integral fundamental class
{lean}`μ` of $`V_2(E) \times S^1` to $`s \cdot (1 + (-1)^n)` times any integral fundamental class
{lean}`ν` of $`S^{n+1} \times S^{n+1}`, for a sign $`s = \pm1`. -/
theorem exists_singularHomologyMap_stiefelRotationFamily_eq_smul (hn : n ≠ 0)
    {μ : ((TopCat.toSSet.obj (TopCat.of (stiefel E 2 × sphere (0 : ℂ) 1))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * n + 1 + 1) : ModuleCat.{0} ℤ)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of (sphere (0 : E) 1 × sphere (0 : E) 1))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * n + 1 + 1) : ModuleCat.{0} ℤ)}
    (hν : IsFundamentalClass ν) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩)).hom μ =
        (s * (1 + (-1) ^ n)) • ν := by
  have hE : finrank ℝ E = n + 1 + 1 := Fact.out
  -- Both products are connected.
  have := pathConnectedSpace_stiefel (E := E) (k := 2) (by omega)
  have := connectedSpace_sphere (E := E) (n + 1)
  have := connectedSpace_sphere (E := ℂ) 1
  -- Orientations of `V₂(E) × S¹` and `Sⁿ⁺¹ × Sⁿ⁺¹`.
  let O : _root_.Orientation ℝ (Fin 2 → E) (Fin (2 * n + 4)) :=
    (finBasisOfFinrankEq ℝ (Fin 2 → E) (by
      rw [Module.finrank_pi_fintype]
      simp [hE]
      ring)).orientation
  let oE : _root_.Orientation ℝ E (Fin (n + 1 + 1)) := (finBasisOfFinrankEq ℝ E hE).orientation
  let oP := O.stiefelTwoOrientation.prod Complex.orientation.sphereOrientation
  let oN : Manifold.Orientation ((𝓡 (n + 1)).prod (𝓡 (n + 1)))
      (sphere (0 : E) 1 × sphere (0 : E) 1) (Fin (2 * n + 1 + 1)) :=
    (oE.sphereOrientation.prod oE.sphereOrientation).reindex (finCongr (by ring))
  -- The degree at a regular value `(p, q)` with `q ≠ ±p`, read in homology.
  obtain ⟨p⟩ : Nonempty (sphere (0 : E) 1) := inferInstance
  obtain ⟨q, hqp, hqp'⟩ := exists_ne_and_ne_neg_sphere (by omega : 1 < finrank ℝ E) p
  obtain ⟨s, hs, hdeg⟩ :=
    exists_degreeAtRegularValue_stiefelRotationFamily_eq O oN (y := (p, q)) hqp hqp'
  obtain ⟨s', hs', h⟩ := exists_singularHomologyMap_eq_degreeAtRegularValue_smul
    (by rw [finrank_prod, finrank_stiefelTwoModel (n := n), finrank_euclideanSpace_fin])
    (by rw [finrank_prod, finrank_euclideanSpace_fin]; ring)
    oP oN (f := ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩)
    (contMDiff_stiefelRotationFamily.of_le (by simp))
    (isRegularValue_stiefelRotationFamily (y := (p, q)) hqp hqp') hμ hν
  refine ⟨s' * s, ?_, h.trans ?_⟩
  · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
  · rw [ContinuousMap.coe_mk, hdeg, mul_assoc]

/-- *The Stiefel rotation family doubles fundamental classes* when the fibre sphere $`S^n` of the
unit tangent bundle has even dimension $`n \ge 2`: $`\tau` sends any integral fundamental class
{lean}`μ` of $`V_2(E) \times S^1` to $`2 \cdot \nu` or $`-2 \cdot \nu`, for any integral fundamental
class {lean}`ν` of $`S^{n+1} \times S^{n+1}`. This is the identity
$`\tau_*[\Sigma_p \times S^1] = \pm 2 [S^{m-1} \times S^{m-1}]` of the proof of Proposition 6.17 of
Barraud–Damian–Humilière–Oancea, for $`m = n + 2`. -/
theorem singularHomologyMap_stiefelRotationFamily_eq_two_smul_or_eq_neg_two_smul (hn : Even n)
    (hn₀ : n ≠ 0)
    {μ : ((TopCat.toSSet.obj (TopCat.of (stiefel E 2 × sphere (0 : ℂ) 1))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * n + 1 + 1) : ModuleCat.{0} ℤ)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of (sphere (0 : E) 1 × sphere (0 : E) 1))).homology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (2 * n + 1 + 1) : ModuleCat.{0} ℤ)}
    (hν : IsFundamentalClass ν) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩)).hom μ =
        (2 : ℤ) • ν ∨
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩)).hom μ =
        (-2 : ℤ) • ν := by
  obtain ⟨s, hs, h⟩ := exists_singularHomologyMap_stiefelRotationFamily_eq_smul hn₀ hμ hν
  rw [hn.neg_one_pow] at h
  rcases hs with rfl | rfl
  · exact Or.inl (h.trans (congrArg (· • ν) (by norm_num)))
  · exact Or.inr (h.trans (congrArg (· • ν) (by norm_num)))

end TauCeti
