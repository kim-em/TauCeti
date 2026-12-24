/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.AreaHom
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Area
import scripts.DocRoles

set_option doc.verso true

/-!
# The classes of genus-zero pseudoholomorphic maps have positive area

Let $`M` be a compact boundaryless manifold with an almost complex structure $`J` tamed by a closed
two-form $`\sigma`, and let $`u : \Sigma i, C i \to M` be a map from the normalization of a nodal
curve whose components are Riemann spheres, through biholomorphisms
$`e(i) : \mathbb{CP}^1 \simeq C(i)`, which is smooth and pseudoholomorphic on every component, such
as a genus-zero prestable map ({name}`TauCeti.IsPrestableMap`). Let
$`P : H_2(M; \mathbb{Z}) \to \mathbb{R}` be an area homomorphism of $`\sigma`: it takes the class
$`w_*[S^2]` of every map $`w` of the Riemann sphere, formed with the complex orientation, to the
integral of $`\sigma` over the sphere $`w`. Such a $`P` exists
({name}`TauCeti.exists_addMonoidHom_map_mapFundamentalClass_eq_sphereIntegral`). This file proves
that the class $`A = \operatorname{normalizationClass}(u)` of $`u` has positive area unless it
vanishes, which is the positivity of the realized effective classes in genus zero.

* *Nonnegativity.* $`P(A)` is the sum of the areas of the components of $`u`
  ({name}`TauCeti.map_normalizationClass_eq_sum_sphereIntegral`), each of which is nonnegative,
  being the energy of a pseudoholomorphic sphere
  ({name}`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`). So $`0 \le P(A)`
  ({forward}`TauCeti.map_normalizationClass_nonneg`).
* *Area zero.* A pseudoholomorphic sphere of area zero is constant
  ({name}`TauCeti.SmoothTwoForm.Tames.sphereIntegral_eq_zero_iff`). So $`P(A) = 0` exactly when $`u`
  is constant on every component ({forward}`TauCeti.map_normalizationClass_eq_zero_iff`), and then
  $`A = 0` ({name}`TauCeti.normalizationClass_eq_zero_of_forall_exists_eq`).
* *Positivity.* Consequently $`0 < P(A)` exactly when $`A \ne 0`
  ({forward}`TauCeti.map_normalizationClass_pos_iff`): a nonzero class represented by a genus-zero
  pseudoholomorphic map has positive area, and a nonconstant component makes the area positive.

*Vanishing in any genus.* The statements which involve no choice of $`P` hold for components of any
genus, and are proved through the curve classes of $`J`
({name}`TauCeti.SmoothAlmostComplexStructure.IsCurveClass`) and the de Rham period of $`\sigma`
instead. Let the components $`C(i)` be compact connected Riemann surfaces. Minus the class of a
component on which $`u` is not constant is a curve class
({name}`TauCeti.isCurveClass_neg_mapFundamentalClass`), on which the period of $`\sigma` is positive
({name}`TauCeti.SmoothAlmostComplexStructure.IsCurveClass.closedFormHomologyPeriod_pos`), and a
component on which $`u` is constant has class zero
({name}`TauCeti.mapFundamentalClass_comp_sigmaMk_eq_zero`). So the area {name}`TauCeti.areaHom` of
$`σ` on $`A`, which is minus the period of $`\sigma` on $`A`, is the sum of the nonnegative areas of
the components ({forward}`TauCeti.areaHom_mapFundamentalClass_comp_sigmaMk_nonneg`), and it is
positive exactly when $`u` is not constant on some component.

* *Area.* The area of $`A` is nonnegative ({forward}`TauCeti.areaHom_normalizationClass_nonneg`),
  positive exactly when $`u` is nonconstant on some component
  ({forward}`TauCeti.areaHom_normalizationClass_pos_iff`), and positive when $`A \ne 0`
  ({forward}`TauCeti.areaHom_normalizationClass_pos`).
* *Class zero.* $`A = 0` exactly when $`u` is constant on every component
  ({forward}`TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`).
* *Torsion.* A torsion class has period zero, so it is the class of such a map only if it
  vanishes ({forward}`TauCeti.normalizationClass_eq_zero_of_zsmul_eq_zero`).

This file does not compare the de Rham area {name}`TauCeti.areaHom` of $`σ` with an area
homomorphism $`P`.

The area homomorphism is pinned by the fundamental classes $`w_*[S^2]` of spheres, the classes with
which stable maps are counted; read with integer coefficients these are the Hurewicz classes of the
spheres ({name}`TauCeti.uliftIntIso_mapFundamentalClass_eq`).

The statements about $`P` treat only components of genus zero: for components of higher genus the
area of the class would be computed by integrating $`\sigma` over the fundamental classes of
surfaces.

## Main results

* {forward}`TauCeti.map_normalizationClass_nonneg`: the area of the class of a genus-zero
  pseudoholomorphic map is nonnegative.
* {forward}`TauCeti.map_normalizationClass_eq_zero_iff`: it vanishes exactly when the map is
  constant on every component.
* {forward}`TauCeti.map_normalizationClass_pos_iff`: the area is positive exactly when the class is
  nonzero.
* {forward}`TauCeti.areaHom_normalizationClass_nonneg`: in any genus, the de Rham area of the class
  of a pseudoholomorphic map is nonnegative.
* {forward}`TauCeti.areaHom_normalizationClass_pos_iff`: in any genus, it is positive exactly when
  the map is nonconstant on some component.
* {forward}`TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`: in any genus, the class of a
  pseudoholomorphic map vanishes exactly when the map is constant on every component.
* {forward}`TauCeti.normalizationClass_eq_zero_of_zsmul_eq_zero`: in any genus, a torsion class of a
  pseudoholomorphic map vanishes.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications 52 (2012), Lemma 2.2.1 (the energy of a pseudoholomorphic sphere is the area of its
  class) and §5.1 (stable maps and their classes).
-/

public section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Manifold ContDiff Topology Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

section GenusZero

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {ι : Type} [Finite ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
  {k : ℕ∞ω} [NeZero k] (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
  {u : C((Σ i, C i), M)} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : C i ↦ u ⟨i, z⟩)
  (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
    fun z : C i ↦ u ⟨i, z⟩)
  (htame : σ.Tames J) (hσ : σ.IsClosed)

variable
  {P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  (harea : ∀ w : C(OnePoint ℂ, M),
    P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of M)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
          Complex.finrank_real_complex w)) =
      sphereIntegral σ.val (w OnePoint.infty) (map w rfl ⟦riemannSphereSquare⟧))
include e hu hhol htame hσ harea

/-- *The class of a genus-zero pseudoholomorphic map has nonnegative area.* Let {lean}`u` be a map
from the normalization of a nodal curve whose components are Riemann spheres, through
biholomorphisms $`e(i)`, smooth and pseudoholomorphic on every component for an almost complex
structure tamed by a closed two-form {lean}`σ`. Then every area homomorphism {lean}`P` of {lean}`σ`
is nonnegative on the class of {lean}`u`. -/
theorem map_normalizationClass_nonneg :
    0 ≤ P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
      (TopCat.of M)).hom (normalizationClass u)) := by
  cases nonempty_fintype ι
  rw [map_normalizationClass_eq_sum_sphereIntegral harea e u]
  exact Finset.sum_nonneg fun i _ ↦ htame.sphereIntegral_nonneg hσ
    (contMDiff_comp_sigmaMk_comp e (hu i)) (isPseudoholomorphic_comp_sigmaMk_comp e (hhol i))

/-- *A genus-zero pseudoholomorphic map has a class of area zero exactly when it is constant on
every component.* Under the hypotheses of {name}`TauCeti.map_normalizationClass_nonneg`, the area
homomorphism {lean}`P` vanishes on the class of {lean}`u` exactly when {lean}`u` is constant on
every component. -/
theorem map_normalizationClass_eq_zero_iff :
    P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of M)).hom (normalizationClass u)) = 0 ↔
      ∀ i (z z' : C i), u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  cases nonempty_fintype ι
  rw [map_normalizationClass_eq_sum_sphereIntegral harea e u, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ htame.sphereIntegral_nonneg hσ (contMDiff_comp_sigmaMk_comp e (hu i))
      (isPseudoholomorphic_comp_sigmaMk_comp e (hhol i))]
  refine forall_congr' fun i ↦ ?_
  rw [htame.sphereIntegral_eq_zero_iff hσ (contMDiff_comp_sigmaMk_comp e (hu i))
    (isPseudoholomorphic_comp_sigmaMk_comp e (hhol i)), (e i).surjective.forall₂]
  exact ⟨fun h ↦ h (Finset.mem_univ i), fun h _ ↦ h⟩

/-- *A nonzero class of a genus-zero pseudoholomorphic map has positive area.* Under the hypotheses
of {name}`TauCeti.map_normalizationClass_nonneg`, the area homomorphism {lean}`P` is positive on the
class of {lean}`u` exactly when that class is nonzero. -/
theorem map_normalizationClass_pos_iff :
    0 < P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of M)).hom (normalizationClass u)) ↔
      normalizationClass u ≠ 0 := by
  refine ⟨fun h h₀ ↦ ?_, fun h ↦ (map_normalizationClass_nonneg e hu hhol htame hσ harea).lt_of_ne
    fun h₀ ↦ h (normalizationClass_eq_zero_of_forall_exists_eq u fun i ↦
      ⟨u ⟨i, e i OnePoint.infty⟩, fun z ↦
        (map_normalizationClass_eq_zero_iff e hu hhol htame hσ harea).1 h₀.symm i z _⟩)⟩
  rw [h₀, map_zero, map_zero] at h
  exact lt_irrefl 0 h

end GenusZero

section AnyGenusArea

/-! ### Areas in any genus -/

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {σ : closedForms I M 2} {J : SmoothAlmostComplexStructure I M}
  {ι : Type} {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
  [∀ i, ConnectedSpace (C i)]
  {u : C((Σ i, C i), M)} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : C i ↦ u ⟨i, z⟩)
  (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
    fun z : C i ↦ u ⟨i, z⟩)
  (htame : SmoothTwoForm.Tames σ.val J)
include hu hhol htame

/-- *Every component of a pseudoholomorphic map has nonnegative area.* Under the hypotheses of
{forward}`TauCeti.areaHom_normalizationClass_nonneg`, the class of the restriction of {lean}`u` to
the component {lean}`C i` has nonnegative area: positive if {lean}`u` is not constant on
{lean}`C i`, and zero otherwise. -/
theorem areaHom_mapFundamentalClass_comp_sigmaMk_nonneg (i : ι) :
    0 ≤ areaHom σ ((complexHomologicalOrientation (C i)).mapFundamentalClass
      Complex.finrank_real_complex (u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩)) := by
  by_cases hnc : ∃ z z', u ⟨i, z⟩ ≠ u ⟨i, z'⟩
  · exact (areaHom_mapFundamentalClass_pos htame (hu i) (hhol i) hnc).le
  push Not at hnc
  rw [mapFundamentalClass_comp_sigmaMk_eq_zero _ fun z ↦ hnc z (Classical.arbitrary _), map_zero]

/-- *Pseudoholomorphic maps have nonnegative area.* Let {lean}`u` be a map from the normalization of
a nodal curve with finitely many components, compact connected Riemann surfaces of any genus, smooth
and pseudoholomorphic on every component for an almost complex structure {lean}`J` tamed by the
closed two-form {lean}`σ`, such as a prestable map ({name}`TauCeti.IsPrestableMap`). Then the class
of {lean}`u` has nonnegative area. -/
theorem areaHom_normalizationClass_nonneg [Finite ι] : 0 ≤ areaHom σ (normalizationClass u) := by
  cases nonempty_fintype ι
  rw [normalizationClass_eq_sum, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ areaHom_mapFundamentalClass_comp_sigmaMk_nonneg hu hhol htame i

/-- *A pseudoholomorphic map has positive area exactly when it is nonconstant on some component.*
Under the hypotheses of {name}`TauCeti.areaHom_normalizationClass_nonneg`, the class of {lean}`u`
has positive area exactly when {lean}`u` is nonconstant on some component. -/
theorem areaHom_normalizationClass_pos_iff [Finite ι] :
    0 < areaHom σ (normalizationClass u) ↔ ∃ i, ∃ z z' : C i, u ⟨i, z⟩ ≠ u ⟨i, z'⟩ := by
  cases nonempty_fintype ι
  rw [normalizationClass_eq_sum, map_sum]
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hnc⟩ ↦ Finset.sum_pos'
    (fun j _ ↦ areaHom_mapFundamentalClass_comp_sigmaMk_nonneg hu hhol htame j)
      ⟨i, Finset.mem_univ i, areaHom_mapFundamentalClass_pos htame (hu i) (hhol i) hnc⟩⟩
  by_contra! hconst
  refine hpos.ne' (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [mapFundamentalClass_comp_sigmaMk_eq_zero _ fun z ↦ hconst i z (Classical.arbitrary _),
    map_zero]

/-- *A pseudoholomorphic map of nonzero class has positive area.* Under the hypotheses of
{name}`TauCeti.areaHom_normalizationClass_nonneg`, if the class of {lean}`u` is not $`0`, then its
area is positive. -/
theorem areaHom_normalizationClass_pos [Finite ι] (h : normalizationClass u ≠ 0) :
    0 < areaHom σ (normalizationClass u) := by
  refine (areaHom_normalizationClass_pos_iff hu hhol htame).2 ?_
  by_contra! hconst
  exact h (normalizationClass_eq_zero_of_forall_exists_eq _ fun i ↦
    ⟨u ⟨i, Classical.arbitrary _⟩, fun z ↦ hconst i z _⟩)

end AnyGenusArea

section AnyGenus

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {ι : Type} [Finite ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
  [∀ i, ConnectedSpace (C i)]
  {u : C((Σ i, C i), M)} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : C i ↦ u ⟨i, z⟩)
  (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
    fun z : C i ↦ u ⟨i, z⟩)
  (htame : σ.Tames J) (hσ : σ.IsClosed)
include hu hhol htame hσ

/-- If a nonzero multiple of the class of {lean}`u` vanishes, then {lean}`u` is constant on every
component: the area of the class of {lean}`u` is $`n^{-1}` times the area of {lean}`n` times the
class, so it is zero, and a map nonconstant on some component has positive area
({name}`TauCeti.areaHom_normalizationClass_pos_iff`). -/
private theorem forall_forall_eq_of_zsmul_normalizationClass_eq_zero {n : ℤ} (hn : n ≠ 0)
    (h : n • normalizationClass u = 0) : ∀ i (z z' : C i), u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  let σ' : closedForms I M 2 := ⟨σ, SmoothForm.mem_closedForms_iff_isClosed.2 hσ⟩
  have hA := congrArg (areaHom σ') h
  rw [map_zsmul, map_zero, smul_eq_zero] at hA
  have hnc := mt (areaHom_normalizationClass_pos_iff (σ := σ') hu hhol htame).2
    (hA.resolve_left hn).not_gt
  push Not at hnc
  exact hnc

/-- *A pseudoholomorphic map has class zero exactly when it is constant on every component.* Let
{lean}`u` be a map from the normalization of a nodal curve whose components are compact connected
Riemann surfaces, of any genus, smooth and pseudoholomorphic on every component for an almost
complex structure tamed by a closed two-form. Then the class of {lean}`u` vanishes exactly when
{lean}`u` is constant on every component. -/
theorem normalizationClass_eq_zero_iff_forall_forall_eq :
    normalizationClass u = 0 ↔ ∀ i (z z' : C i), u ⟨i, z⟩ = u ⟨i, z'⟩ :=
  ⟨fun h ↦ forall_forall_eq_of_zsmul_normalizationClass_eq_zero hu hhol htame hσ one_ne_zero
      (by rw [one_smul, h]),
    fun h ↦ normalizationClass_eq_zero_of_forall_exists_eq u fun i ↦
      ⟨u ⟨i, Classical.arbitrary _⟩, fun z ↦ h i z _⟩⟩

/-- *Torsion classes of pseudoholomorphic maps vanish.* Under the hypotheses of
{name}`TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`, if a nonzero multiple of the class
of {lean}`u` vanishes, so does the class: the period of the closed two-form on minus a torsion class
is zero. -/
theorem normalizationClass_eq_zero_of_zsmul_eq_zero {n : ℤ} (hn : n ≠ 0)
    (h : n • normalizationClass u = 0) : normalizationClass u = 0 :=
  (normalizationClass_eq_zero_iff_forall_forall_eq hu hhol htame hσ).2
    (forall_forall_eq_of_zsmul_normalizationClass_eq_zero hu hhol htame hσ hn h)

end AnyGenus

end TauCeti
