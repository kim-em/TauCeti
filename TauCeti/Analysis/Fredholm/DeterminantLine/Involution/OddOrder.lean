/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Complex
public import TauCeti.RingTheory.RootsOfUnity.OddOrder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Canonical orientations of operators commuting with a symmetry of odd order

Let $`\sigma_E` and $`\sigma_F` be continuous linear endomorphisms of real Banach spaces $`E` and
$`F` with $`\sigma^n = 1` for an odd $`n`, commuting with almost complex structures $`J` of $`E` and
$`J'` of $`F`, and let $`B` be a compact perturbation of a Fredholm operator $`A` intertwining $`J`
and $`J'`, both intertwining $`\sigma_E` and $`\sigma_F`. On a cyclic cover of odd degree of a
torus, $`\sigma` is a generator of the deck group and $`B` the normal operator of the cover. This
file shows that the determinant sign of the canonical orientation of $`B`
({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`) is that of its restriction to the
vectors fixed by $`\sigma`, once $`A` and $`B` are bijective on the complement
({forward}`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`).

For double covers the deck transformation is an involution, and the determinant sign of $`B` is the
product of the signs of its restrictions to the two eigenspaces
({name}`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). For odd $`n`
the cyclic reflection $`\tau = 2 e(\sigma) - 1` ({name}`TauCeti.cyclicReflectionPoly`), with
$`e(\sigma)` the average of the powers of $`\sigma`, is an involution commuting with everything that
commutes with $`\sigma`. Its $`1`-eigenspace consists of the vectors fixed by $`\sigma`, and on its
$`-1`-eigenspace the polynomial $`K = f(\sigma)` of {name}`TauCeti.cyclicComplexStructurePoly` is an
almost complex structure ({name}`TauCeti.aeval_cyclicComplexStructurePoly_sq`). The restriction
$`B_-` of $`B` to the $`-1`-eigenspaces is complex linear for $`K`, and so is the whole segment from
$`A_-` to $`B_-`.

* *The general statement.* Let $`\tau_E`, $`\tau_F` be involutions commuting with the almost complex
  structures and with $`A`, $`B`, and $`K_E`, $`K_F` continuous linear maps commuting with $`\tau`,
  $`A` and $`B` and squaring to $`-1` on the $`-1`-eigenspaces of $`\tau`. If $`A_-` and $`B_-` are
  bijective, the determinant sign of the canonical orientation of $`B` is that of its restriction
  $`B_+` to the $`1`-eigenspaces
  ({forward}`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one`).
  The sign of $`B` is the product of the signs of $`B_+` and $`B_-`. The complex orientations of the
  bijective $`A_-` for $`J` and for $`K` are both the orientation given by bijectivity
  ({name}`TauCeti.IsComplexLinearMap.complexDetLineOrientation_of_bijective`), so the canonical
  orientations of $`B_-` built from $`A_-` for $`J` and for $`K` agree. Here $`K` is the almost
  complex structure {name}`TauCeti.AlmostComplexStructure.ofEigenspace`, for which $`A_-` and $`B_-`
  are complex linear ({name}`TauCeti.isComplexLinearMap_restrictEigenspace_ofEigenspace`). For $`K`
  the reference can be moved to $`B_-` itself
  ({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`), where the canonical
  orientation of the bijective $`B_-` has sign $`1`.
* *Symmetries of odd order.* With $`\tau = 2 e(\sigma) - 1` and $`K = f(\sigma)` this gives the
  statement for $`\sigma^n = 1`, $`n` odd
  ({forward}`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`).
  The cyclic reflection is an involution ({name}`TauCeti.involutive_aeval_cyclicReflectionPoly`),
  and $`K` squares to $`-1` on its $`-1`-eigenspace
  ({name}`TauCeti.aeval_cyclicComplexStructurePoly_apply_apply`). Polynomials in intertwined
  operators are intertwined ({name}`Function.Semiconj.aeval`,
  {name}`ContinuousLinearMap.comp_aeval_eq_aeval_comp`,
  {name}`TauCeti.AlmostComplexStructure.aeval_apply_comm`), so $`\tau` and $`K` commute with $`A`,
  $`B` and the almost complex structures.

The hypothesis that $`A` is bijective on the complement of the fixed vectors concerns only the
complex-linear reference, which can be changed without changing the canonical orientation of $`B`
({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). For the normal operator
$`\bar\partial + \nu + \mu \operatorname{conj}` on a cover of a torus, the natural reference is
$`\bar\partial`, whose kernel and cokernel consist of constants, which the deck transformation
fixes.

## Main results

* {forward}`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one`:
  the general statement, for an involution and a complex structure on its $`-1`-eigenspace.
* {forward}`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`:
  for a symmetry of odd order, the determinant sign of $`B` is that of its restriction to the fixed
  vectors.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893 (the determinant signs of multiply covered tori).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (orientations of determinant lines through
  the complex-linear part).
-/

public section

noncomputable section

open Module Module.End Polynomial ContinuousLinearMap Set

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F} {A B : E →L[ℝ] F}

/-- *The determinant sign on the fixed part of an involution with a complex complement.* Let
{lean}`A` be a Fredholm operator intertwining the almost complex structures {lean}`J` and
{lean}`J'`, and {lean}`B` an operator with $`B - A` compact, both intertwining the involutions
{lean}`τE` and {lean}`τF`, which commute with {lean}`J` and {lean}`J'`. Let {lean}`KE`, {lean}`KF`
be continuous linear maps commuting with {lean}`τE`, {lean}`τF`, with {lean}`A ∘ KE = KF ∘ A` and
{lean}`B ∘ KE = KF ∘ B`, which square to $`-1` on the $`-1`-eigenspaces of {lean}`τE` and
{lean}`τF`. If the restrictions of {lean}`A` and {lean}`B` to the $`-1`-eigenspaces are bijective,
for instance if {lean}`A` and {lean}`B` are bijective
({name}`ContinuousLinearMap.restrictEigenspace_bijective`), the determinant sign of the canonical
orientation of {lean}`B` is that of its restriction to the $`1`-eigenspaces, built from the
restriction of {lean}`A`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one
    {τE KE : E →L[ℝ] E} {τF KF : F →L[ℝ] F} (hτE : Function.Involutive τE)
    (hτF : Function.Involutive τF) (hJE : ∀ x, τE (J x) = J (τE x))
    (hJF : ∀ y, τF (J' y) = J' (τF y)) (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A)) (hAτ : A.comp τE = τF.comp A)
    (hBτ : B.comp τE = τF.comp B) (hKτE : KE.comp τE = τE.comp KE)
    (hKτF : KF.comp τF = τF.comp KF) (hKE : ∀ x, τE x = -x → KE (KE x) = -x)
    (hKF : ∀ y, τF y = -y → KF (KF y) = -y) (hAK : A.comp KE = KF.comp A)
    (hBK : B.comp KE = KF.comp B) (hAc : Function.Bijective (A.restrictEigenspace hAτ (-1)))
    (hBc : Function.Bijective (B.restrictEigenspace hBτ (-1))) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      ((hA.restrictEigenspace hJE hJF hAτ 1).canonicalDetLineOrientation
        (hAF.restrictEigenspace_one hτE hτF hAτ)
        (hK.restrictEigenspace_sub hAτ hBτ 1)).detLineSign := by
  rw [hA.detLineSign_canonicalDetLineOrientation_eq_mul hτE hτF hJE hJF hAF hK hAτ hBτ]
  suffices h : ((hA.restrictEigenspace hJE hJF hAτ (-1)).canonicalDetLineOrientation
      (hAF.restrictEigenspace_neg_one hτE hτF hAτ)
      (hK.restrictEigenspace_sub hAτ hBτ (-1))).detLineSign = 1 by
    rw [h, mul_one]
  -- The restrictions `A₋`, `B₋` to the `-1`-eigenspaces are complex linear for the structures
  -- `K₁`, `K₂` induced by `KE`, `KF`.
  have hKσE : ∀ x, τE (KE x) = KE (τE x) := fun x ↦ (DFunLike.congr_fun hKτE x).symm
  have hKσF : ∀ y, τF (KF y) = KF (τF y) := fun y ↦ (DFunLike.congr_fun hKτF y).symm
  have hKE' : ∀ x, τE x = (-1 : ℝ) • x → KE (KE x) = -x := fun x hx ↦ hKE x (by simpa using hx)
  have hKF' : ∀ y, τF y = (-1 : ℝ) • y → KF (KF y) = -y := fun y hy ↦ hKF y (by simpa using hy)
  let K₁ := AlmostComplexStructure.ofEigenspace (σ := (τE : End ℝ E)) (K := (KE : End ℝ E))
    hKσE (-1) hKE'
  let K₂ := AlmostComplexStructure.ofEigenspace (σ := (τF : End ℝ F)) (K := (KF : End ℝ F))
    hKσF (-1) hKF'
  have hAm : IsComplexLinearMap K₁ K₂ (A.restrictEigenspace hAτ (-1) : _ →ₗ[ℝ] _) :=
    isComplexLinearMap_restrictEigenspace_ofEigenspace hKσE hKσF (-1) hKE' hKF' hAτ hAK
  have hBm : IsComplexLinearMap K₁ K₂ (B.restrictEigenspace hBτ (-1) : _ →ₗ[ℝ] _) :=
    isComplexLinearMap_restrictEigenspace_ofEigenspace hKσE hKσF (-1) hKE' hKF' hBτ hBK
  have hAFm := hAF.restrictEigenspace_neg_one hτE hτF hAτ
  have hKm := hK.restrictEigenspace_sub hAτ hBτ (-1)
  have hBFm : (B.restrictEigenspace hBτ (-1)).IsFredholm := by
    simpa using hAFm.add_of_isCompactOperator hKm
  have := hAFm.finite_ker
  have := hAFm.finite_coker
  -- The complex orientations of the bijective `A₋` for `J` and for `K` are both the orientation
  -- given by bijectivity, so the canonical orientations of `B₋` built from them agree.
  have hcan : (hA.restrictEigenspace hJE hJF hAτ (-1)).canonicalDetLineOrientation hAFm hKm =
      hAm.canonicalDetLineOrientation hAFm hKm := by
    rw [canonicalDetLineOrientation_def, canonicalDetLineOrientation_def,
      complexDetLineOrientation_of_bijective _ hAc, complexDetLineOrientation_of_bijective _ hAc]
  -- For `K`, the reference can be moved from `A₋` to `B₋`, along which the segment is constant
  -- and bijective.
  have hK₁ : Continuous K₁ := continuous_induced_rng.2 <|
    (KE.continuous.comp continuous_subtypeVal).congr fun x ↦
      (AlmostComplexStructure.coe_ofEigenspace_apply hKσE (-1) hKE' x).symm
  have hK₀ :
      IsCompactOperator ⇑(B.restrictEigenspace hBτ (-1) - B.restrictEigenspace hBτ (-1)) := by
    rw [sub_self]
    exact isCompactOperator_zero
  rw [hcan, canonicalDetLineOrientation_congr hK₁ hAm hAFm hKm hBm hBFm hK₀]
  exact hBm.detLineSign_canonicalDetLineOrientation_of_forall_bijective hBFm hK₀ fun t _ ↦ by
    rwa [sub_self, smul_zero, add_zero]

/-- *The determinant sign under a symmetry of odd order.* Let {lean}`σE`, {lean}`σF` be continuous
linear endomorphisms with $`\sigma^n = 1` for an odd {lean}`n`, commuting with the almost complex
structures {lean}`J` and {lean}`J'`, let {lean}`A` be a Fredholm operator intertwining {lean}`J` and
{lean}`J'`, and {lean}`B` an operator with $`B - A` compact, both intertwining {lean}`σE` and
{lean}`σF`. Let $`\tau = 2 e(\sigma) - 1` be the cyclic reflection
({name}`TauCeti.cyclicReflectionPoly`), whose $`1`-eigenvectors are the vectors fixed by $`\sigma`
({name}`TauCeti.eigenspace_aeval_cyclicReflectionPoly_one`). If {lean}`A` and {lean}`B` are
bijective on the $`-1`-eigenspaces of $`\tau`, the determinant sign of the canonical orientation of
{lean}`B` is that of its restriction to the $`1`-eigenspaces of $`\tau`, built from the restriction
of {lean}`A`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one {n : ℕ}
    (hn : Odd n) {σE : E →L[ℝ] E} {σF : F →L[ℝ] F} (hσE : σE ^ n = 1) (hσF : σF ^ n = 1)
    (hJE : ∀ x, σE (J x) = J (σE x)) (hJF : ∀ y, σF (J' y) = J' (σF y))
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hAσ : A.comp σE = σF.comp A)
    (hBσ : B.comp σE = σF.comp B)
    (hAc : Function.Bijective
      (A.restrictEigenspace (comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n)) (-1)))
    (hBc : Function.Bijective
      (B.restrictEigenspace (comp_aeval_eq_aeval_comp hBσ (cyclicReflectionPoly n)) (-1))) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign =
      ((hA.restrictEigenspace (J.aeval_apply_comm hJE (cyclicReflectionPoly n))
          (J'.aeval_apply_comm hJF (cyclicReflectionPoly n))
          (comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n)) 1).canonicalDetLineOrientation
        (hAF.restrictEigenspace_one (involutive_aeval_cyclicReflectionPoly hσE)
          (involutive_aeval_cyclicReflectionPoly hσF)
          (comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n)))
        (hK.restrictEigenspace_sub (comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n))
          (comp_aeval_eq_aeval_comp hBσ (cyclicReflectionPoly n)) 1)).detLineSign := by
  -- Polynomials in `σ` commute with each other.
  exact hA.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one
    (involutive_aeval_cyclicReflectionPoly hσE)
    (involutive_aeval_cyclicReflectionPoly hσF) _ _ hAF hK _
    (comp_aeval_eq_aeval_comp hBσ (cyclicReflectionPoly n))
    ((Commute.all (cyclicComplexStructurePoly n) (cyclicReflectionPoly n)).map (aeval σE)).eq
    ((Commute.all (cyclicComplexStructurePoly n) (cyclicReflectionPoly n)).map (aeval σF)).eq
    (fun _ hx ↦ aeval_cyclicComplexStructurePoly_apply_apply hn hσE hx)
    (fun _ hy ↦ aeval_cyclicComplexStructurePoly_apply_apply hn hσF hy)
    (comp_aeval_eq_aeval_comp hAσ (cyclicComplexStructurePoly n))
    (comp_aeval_eq_aeval_comp hBσ (cyclicComplexStructurePoly n)) hAc hBc

end TauCeti
