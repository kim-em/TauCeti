/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import TauCeti.Geometry.Sphere.HemisphereGraph
public import TauCeti.LowDimTopology.DehnSurgery.Uniqueness
public import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Unknot
import TauCeti.Analysis.Convex.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Surgery on the unknot

The standard solid torus neighbourhood {name}`TauCeti.unknotSolidTorus` of the unknot in $`S^3` has
the complementary solid torus as exterior ({name}`TauCeti.unknotExteriorHomeomorph`), and on the
common boundary torus the two framings exchange meridian and longitude. This file computes the
surgeries on the unknot with coefficients $`\infty`, $`0` and $`-1 / n`, which pin the slope
convention of Dehn filling against the preferred framing.

* *The framing is the preferred one.* The longitude $`z \mapsto \Phi (1, z)` of
  {forward_lean (ns := TauCeti.DehnFilling)}`Φ = unknotSolidTorus` is the boundary of a meridian
  disc of the exterior solid torus, so it is null-homologous in the knot complement: the framing
  number of $`\Phi` is $`0` ({forward}`TauCeti.framingNumber_unknotSolidTorus`), and the preferred
  framing of the boundary torus is the framing by $`\Phi`
  ({forward}`TauCeti.preferredFramedBoundaryTorus_unknotSolidTorus`). So slope values read in the
  framing of $`\Phi` are the surgery coefficients.
* *$`\infty`-surgery gives $`S^3`.* This is the trivial filling of any knot,
  {name}`TauCeti.IsSolidTorusNeighborhood.meridianDehnFilling`.
* *$`0`-surgery gives $`S^1 \times S^2`* ({forward}`TauCeti.unknotZeroDehnFilling`). Write
  $`S^2 \subseteq \mathbb{R}^3` as the union of its closed upper and lower hemispheres, each a disc
  $`D^2` through $`(x_0, x_1, x_2) \mapsto x_0 + i x_1` ({name}`TauCeti.hemisphereGraph`). Then
  $`S^1 \times S^2` is the union of the solid tori $`S^1 \times D^2_+` and $`S^1 \times D^2_-`,
  glued along $`S^1 \times S^1` by the identity. The first is the exterior of the unknot, through
  {name}`TauCeti.unknotExteriorHomeomorph`; since that identification exchanges the two circle
  factors on the boundary, the meridian of the second solid torus is glued to the longitude of
  $`\Phi`, the slope $`0`.
* *$`-1 / n`-surgery gives $`S^3`* ({forward}`TauCeti.unknotInvIntDehnFilling`). Twisting the
  exterior solid torus $`n` times along its meridian discs is a homeomorphism of the exterior.
  Embedding the exterior through it and gluing $`\Phi` back exhibits $`S^3` as the filling in which
  the meridian of $`\Phi` is glued to the $`(1, -n)` curve, the slope $`-1 / n`.

## Main definitions

* {forward}`TauCeti.unknotZeroDehnFilling`: $`S^1 \times S^2` as the Dehn filling of the exterior of
  the unknot along the longitude, the $`0`-surgery on the unknot.
* {forward}`TauCeti.unknotInvIntDehnFilling`: $`S^3` as the Dehn filling of the exterior of the
  unknot along the slope of the $`(1, -n)` curve, the $`-1 / n`-surgery on the unknot.

## Main results

* {forward}`TauCeti.framingNumber_unknotSolidTorus`: the standard solid torus neighbourhood of the
  unknot has framing number $`0`.
* {forward}`TauCeti.preferredFramedBoundaryTorus_unknotSolidTorus`: its framing is the preferred
  framing.
* {forward}`TauCeti.preferredFramedBoundaryTorus_unknotSolidTorus_longitude`: the longitude of the
  preferred framing is the longitude of {name}`TauCeti.unknotSolidTorus`.
* {forward}`TauCeti.nonempty_dehnFilling_preferredFramedBoundaryTorus_longitude_unknotSolidTorus`:
  the $`0`-surgery on the unknot, read in the preferred framing, is $`S^1 \times S^2`.
* {forward}`TauCeti.DehnFilling.nonempty_homeomorph_circle_prod_sphere_of_unknot_longitude`: every
  filling along the longitude whose gluing is isotopic to a matrix gluing is homeomorphic to
  $`S^1 \times S^2`.

## References

* D. Rolfsen, _Knots and Links_, Publish or Perish (1976), Section 2E (the preferred framing, whose
  longitude is null-homologous in the exterior) and Chapter 9, Example 9G1 (surgery on the unknot:
  $`\infty`- and $`\pm1 / n`-surgery give $`S^3`, $`0`-surgery gives $`S^1 \times S^2`, and
  $`p / q`-surgery gives the lens space $`L(p, q)`).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology TauCeti.HurewiczOne
open ContinuousMap (singularHomologyMap singularHomologyMap_comp singularHomologyMap_torusClass)

namespace TauCeti

/-! ### The preferred framing of the unknot -/

section Framing

variable
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))

/-- The meridian discs $`w \mapsto (w, 1)` of the exterior of the unknot, as a map into the knot
complement. -/
private def exteriorMeridianDisc : C(closedBall (0 : ℂ) 1, ↥(range unknot)ᶜ) where
  toFun w := ⟨unknotExteriorHomeomorph.symm (w, 1), unknotExteriorHomeomorph_symm_notMem_range _⟩
  continuous_toFun := by fun_prop

/-- The boundary circle of the unit disc, as a loop in the closed disc. -/
private def diskBoundaryLoop :
    Path (SolidTorus.boundaryInclusion (1, 1)).1 (SolidTorus.boundaryInclusion (1, 1)).1 :=
  (torusCurve 1 0).map (continuous_fst.comp SolidTorus.isEmbedding_boundaryInclusion.continuous)

/-- *The standard framing of the unknot is the preferred framing.* The longitude
$`z \mapsto \Phi (1, z)` of {forward_lean}`Φ = TauCeti.unknotSolidTorus` bounds the meridian disc
$`w \mapsto (w, 1)` of the exterior solid torus, so it is null-homologous in the complement of the
unknot, and the framing number of $`\Phi` is $`0`. -/
theorem framingNumber_unknotSolidTorus :
    isSolidTorusNeighborhood_unknotSolidTorus.framingNumber h₁ h₂ = 0 := by
  have hU := isSolidTorusNeighborhood_unknotSolidTorus
  have hmap (x) : hU.boundaryHomologyMap x =
      singularHomologyMap ℤ 1 (ContinuousMap.inclusion hU.frontier_subset_compl_range) x := by
    -- `singularHomologyMap` is an abbreviation for the induced map on homology.
    rw [IsSolidTorusNeighborhood.boundaryHomologyMap_def]
    rfl
  rw [IsSolidTorusNeighborhood.framingNumber_eq_zero_iff, hmap,
    FramedBoundaryTorus.ofHomeomorph_basis_one,
    FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap, ← singularHomologyMap_comp,
    singularHomologyMap_torusClass]
  -- The longitude is the boundary of a meridian disc of the exterior, which is contractible.
  have hdisc := (SimplyConnectedSpace.paths_homotopic diskBoundaryLoop (Path.refl _)).map
    exteriorMeridianDisc
  rw [loopClass_eq_of_apply_eq _ (diskBoundaryLoop.map exteriorMeridianDisc.continuous) fun t ↦ ?_,
    (loopClass_eq_iff _ _).2 (pathChain_sub_mem_boundaries₁_of_homotopy ℤ hdisc.some),
    loopClass_eq_of_apply_eq ((Path.refl _).map exteriorMeridianDisc.continuous) (Path.refl _)
      fun _ ↦ rfl, loopClass_refl, map_zero]
  -- Pointwise, the longitude is the boundary of the meridian disc, read through the exchange of
  -- the circle factors on the boundary torus.
  have hp : ((SolidTorus.boundaryInclusion (torusCurve 1 0 t)).1, (1 : Circle)) =
      SolidTorus.boundaryInclusion (torusCurve 0 1 t).swap := by
    ext <;> simp
  apply Subtype.ext
  calc _ = unknotSolidTorus (SolidTorus.boundaryInclusion (torusCurve 0 1 t)) :=
        IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply _ _
    _ = unknotExteriorHomeomorph.symm ((SolidTorus.boundaryInclusion (torusCurve 1 0 t)).1, 1) := by
        rw [hp, unknotExteriorHomeomorph_symm_boundaryInclusion, Prod.swap_swap]
    -- The loop on the right evaluates to this point by the definitions of the private disc map
    -- and loop above.
    _ = _ := (rfl)

/-- The preferred framing of the boundary torus of the exterior of the unknot is its framing by
the standard solid torus neighbourhood {name}`TauCeti.unknotSolidTorus`. -/
theorem preferredFramedBoundaryTorus_unknotSolidTorus :
    isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂ =
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus := by
  rw [IsSolidTorusNeighborhood.preferredFramedBoundaryTorus, framingNumber_unknotSolidTorus,
    neg_zero, FramedBoundaryTorus.shiftLongitude_zero]

/-- The longitude of the preferred framing of the standard solid torus neighbourhood of the unknot
is its longitude: the framing number is $`0`. -/
theorem preferredFramedBoundaryTorus_unknotSolidTorus_longitude :
    (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).longitude =
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude :=
  -- The two framings are equal, and `preferredFramedBoundaryTorus` is reducible to a framing of
  -- the same torus, so their slope types agree and the heterogeneous equality is an equality.
  eq_of_heq <| congr_arg_heq FramedBoundaryTorus.longitude <|
    preferredFramedBoundaryTorus_unknotSolidTorus h₁ h₂

end Framing

/-! ### $`0`-surgery on the unknot -/

section ZeroSurgery

/-- The solid torus $`D^2 \times S^1` carried onto the solid torus $`S^1 \times D^2_+` or
$`S^1 \times D^2_-` of $`S^1 \times S^2`, according to the sign {lean}`c`. -/
private def capProd {c : ℝ} (hc : c ^ 2 = 1) (p : SolidTorus) :
    Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (p.2, hemisphereGraph hc p.1)

private theorem isClosedEmbedding_capProd {c : ℝ} (hc : c ^ 2 = 1) :
    IsClosedEmbedding (capProd hc) :=
  (continuous_snd.prodMk ((continuous_hemisphereGraph hc).comp continuous_fst)).isClosedEmbedding
    fun _ _ h ↦ Prod.ext (eq_of_hemisphereGraph_eq (hc := hc) (hc' := hc) (congrArg Prod.snd h))
      (congrArg Prod.fst h)

/-- *$`0`-surgery on the unknot is $`S^1 \times S^2`.* The product $`S^1 \times S^2` is the Dehn
filling of the exterior of the unknot along the longitude of its standard solid torus neighbourhood,
the slope $`0` in the preferred framing
({name}`TauCeti.preferredFramedBoundaryTorus_unknotSolidTorus`,
{name}`TauCeti.FramedBoundaryTorus.value_longitude`). The exterior is the solid torus
$`S^1 \times D^2_+` over the upper hemisphere and the filling solid torus is $`S^1 \times D^2_-`
over the lower one. -/
def unknotZeroDehnFilling :
    DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  exteriorEmbedding := capProd (c := 1) (one_pow 2) ∘ unknotExteriorHomeomorph
  isClosedEmbedding_exteriorEmbedding :=
    (isClosedEmbedding_capProd _).comp unknotExteriorHomeomorph.isClosedEmbedding
  solidTorusEmbedding := capProd (c := -1) (by norm_num)
  isClosedEmbedding_solidTorusEmbedding := isClosedEmbedding_capProd _
  gluing := Homeomorph.prodComm Circle Circle
  exteriorEmbedding_exteriorBoundaryInclusion q := by
    -- On the boundary torus the exterior exchanges the two circle factors.
    rw [Function.comp_apply, unknotExteriorHomeomorph_exteriorBoundaryInclusion,
      Homeomorph.coe_prodComm, Prod.swap_swap]
    exact Prod.ext rfl (hemisphereGraph_eq_of_norm_eq_one (one_pow 2) (by norm_num) (by simp))
  range_union_range := by
    refine eq_univ_of_forall fun y ↦ ?_
    rcases le_total 0 ((y.2 : EuclideanSpace ℝ (Fin 3)) 2) with hy | hy
    · obtain ⟨u, hu⟩ :=
        (exists_hemisphereGraph_eq_iff (c := 1) (one_pow 2) y.2).2 (by simpa using hy)
      exact Or.inl ⟨unknotExteriorHomeomorph.symm (u, y.1), by simp [capProd, hu]⟩
    · obtain ⟨u, hu⟩ :=
        (exists_hemisphereGraph_eq_iff (c := -1) (by norm_num) y.2).2 (by simpa using hy)
      exact Or.inr ⟨(u, y.1), by simp [capProd, hu]⟩
  range_inter_range_subset := by
    rintro _ ⟨⟨x, rfl⟩, ⟨p, hp⟩⟩
    have hnorm := norm_eq_one_of_hemisphereGraph_eq (by norm_num) (congrArg Prod.snd hp).symm
    refine ⟨(⟨p.1, mem_sphere_zero_iff_norm.mpr hnorm⟩, p.2), ?_⟩
    rw [Function.comp_apply, ← hp]
    exact congrArg _ (Prod.ext (Subtype.ext (SolidTorus.coe_boundaryInclusion_fst _))
      (SolidTorus.boundaryInclusion_snd _))
  fillingSlope_gluing := isSolidTorusNeighborhood_unknotSolidTorus.fillingSlope_prodComm

/-- The $`0`-surgery on the unknot embeds its exterior as the solid torus $`S^1 \times D^2_+` over
the upper hemisphere, through {name}`TauCeti.unknotExteriorHomeomorph`. -/
@[simp]
theorem unknotZeroDehnFilling_exteriorEmbedding_apply
    (x : knotExterior (Φ := unknotSolidTorus)) :
    unknotZeroDehnFilling.exteriorEmbedding x =
      ((unknotExteriorHomeomorph x).2,
        hemisphereGraph (one_pow 2) (unknotExteriorHomeomorph x).1) :=
  (rfl)

/-- The filling solid torus of the $`0`-surgery on the unknot is the solid torus $`S^1 \times D^2_-`
over the lower hemisphere. -/
@[simp]
theorem unknotZeroDehnFilling_solidTorusEmbedding_apply (p : SolidTorus) :
    unknotZeroDehnFilling.solidTorusEmbedding p =
      (p.2, hemisphereGraph (c := -1) (by norm_num) p.1) :=
  (rfl)

/-- The $`0`-surgery on the unknot glues the boundary tori by exchanging the circle factors. -/
@[simp]
theorem unknotZeroDehnFilling_gluing :
    unknotZeroDehnFilling.gluing = Homeomorph.prodComm Circle Circle :=
  (rfl)

/-- The $`0`-surgery on the unknot carries the $`(p, q)` curve to the $`(q, p)` curve; in particular
it glues the meridian $`(1, 0)` of the filling solid torus to the $`(0, 1)` curve. -/
theorem unknotZeroDehnFilling_gluing_torusCurve (p q : ℤ) (t : unitInterval) :
    unknotZeroDehnFilling.gluing (torusCurve p q t) = torusCurve q p t := by
  simp [torusCurve_apply]

/-- *The $`0`-surgery on the unknot is $`S^1 \times S^2`*, read in the preferred framing: the Dehn
filling {name}`TauCeti.unknotZeroDehnFilling` is along the longitude of
{name}`TauCeti.unknotSolidTorus`, which is the preferred longitude
({name}`TauCeti.preferredFramedBoundaryTorus_unknotSolidTorus_longitude`). -/
theorem nonempty_dehnFilling_preferredFramedBoundaryTorus_longitude_unknotSolidTorus
    (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
    (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) :
    Nonempty (DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).longitude
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  rw [preferredFramedBoundaryTorus_unknotSolidTorus_longitude]
  exact ⟨unknotZeroDehnFilling⟩

end ZeroSurgery

/-! ### $`-1 / n`-surgery on the unknot -/

section InvIntSurgery

/-- The twist of {name}`TauCeti.unknotSolidTorus`'s exterior, a solid torus by
{name}`TauCeti.unknotExteriorHomeomorph`, along its meridian discs. -/
private def unknotExteriorTwist (n : ℤ) :
    knotExterior (Φ := unknotSolidTorus) ≃ₜ knotExterior (Φ := unknotSolidTorus) :=
  unknotExteriorHomeomorph.trans ((SolidTorus.twist n).trans unknotExteriorHomeomorph.symm)

/-- On the boundary torus, the twist of the exterior followed by the shear is the identity. -/
private theorem unknotExteriorTwist_exteriorBoundaryInclusion_torusHomeomorph (n : ℤ)
    (q : Circle × Circle) :
    (unknotExteriorTwist n (isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryInclusion
        ((Matrix.GeneralLinearGroup.transvection 1 0 (by decide) (-n)).torusHomeomorph q)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      unknotSolidTorus (SolidTorus.boundaryInclusion q) := by
  have htwist : SolidTorus.twist n (SolidTorus.boundaryInclusion
      ((Matrix.GeneralLinearGroup.transvection 1 0 (by decide) (-n)).torusHomeomorph q).swap) =
      SolidTorus.boundaryInclusion q.swap := by
    rw [SolidTorus.twist_boundaryInclusion]
    simp [Matrix.GeneralLinearGroup.torusHomeomorph_apply,
      Matrix.GeneralLinearGroup.transvection, Matrix.transvection, Prod.swap]
  simp only [unknotExteriorTwist, Homeomorph.trans_apply,
    unknotExteriorHomeomorph_exteriorBoundaryInclusion, htwist,
    unknotExteriorHomeomorph_symm_boundaryInclusion, Prod.swap_swap]

/-- *$`-1 / n`-surgery on the unknot is $`S^3`.* The $`3`-sphere is the Dehn filling of the exterior
of the unknot along the slope of the $`(1, -n)` curve
$`t \mapsto \Phi(\exp(2\pi i t), \exp(-2\pi i n t))` of
{forward_lean}`Φ = TauCeti.unknotSolidTorus`, of value $`-1 / n` in the preferred framing
({name}`TauCeti.preferredFramedBoundaryTorus_unknotSolidTorus`). The filling solid torus is $`\Phi`
itself, glued by the shear $`(a, b) \mapsto (a, b a^{-n})` of the boundary tori, and the exterior is
embedded after a twist along its meridian discs. For $`n = 0` this is the trivial filling. -/
def unknotInvIntDehnFilling (n : ℤ) :
    DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (Slope.mk (FramedBoundaryTorus.torusCurveClass
          isSolidTorusNeighborhood_unknotSolidTorus.exteriorFrontierHomeomorph 1 (-n))
        ((FramedBoundaryTorus.isPrimitive_torusCurveClass_iff _ 1 (-n)).2 isCoprime_one_left))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  exteriorEmbedding := Subtype.val ∘ unknotExteriorTwist n
  isClosedEmbedding_exteriorEmbedding :=
    (isSolidTorusNeighborhood_unknotSolidTorus.isClosed_exterior.isClosedEmbedding_subtypeVal).comp
      (unknotExteriorTwist n).isClosedEmbedding
  solidTorusEmbedding := unknotSolidTorus
  isClosedEmbedding_solidTorusEmbedding :=
    isSolidTorusNeighborhood_unknotSolidTorus.isClosedEmbedding
  gluing := (Matrix.GeneralLinearGroup.transvection 1 0 (by decide) (-n)).torusHomeomorph
  exteriorEmbedding_exteriorBoundaryInclusion q := by
    exact unknotExteriorTwist_exteriorBoundaryInclusion_torusHomeomorph n q
  range_union_range := by
    -- The twist is a homeomorphism of the exterior, so the two pieces are those of the trivial
    -- filling.
    simpa only [(unknotExteriorTwist n).surjective.range_comp,
      IsSolidTorusNeighborhood.meridianDehnFilling_exteriorEmbedding,
      IsSolidTorusNeighborhood.meridianDehnFilling_solidTorusEmbedding] using
      isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.range_union_range
  range_inter_range_subset := by
    simpa only [(unknotExteriorTwist n).surjective.range_comp,
      IsSolidTorusNeighborhood.meridianDehnFilling_exteriorEmbedding,
      IsSolidTorusNeighborhood.meridianDehnFilling_solidTorusEmbedding] using
      isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.range_inter_range_subset
  fillingSlope_gluing := by
    simpa [Matrix.GeneralLinearGroup.transvection, Matrix.transvection] using
      isSolidTorusNeighborhood_unknotSolidTorus.fillingSlope_torusHomeomorph
        (Matrix.GeneralLinearGroup.transvection 1 0 (by decide) (-n))

/-- The exterior embedding of the $`-1 / n`-surgery on the unknot is the meridian-disc twist,
read through the solid torus coordinates of the exterior. -/
@[simp]
theorem unknotInvIntDehnFilling_exteriorEmbedding_apply (n : ℤ)
    (x : knotExterior (Φ := unknotSolidTorus)) :
    (unknotInvIntDehnFilling n).exteriorEmbedding x =
      (unknotExteriorHomeomorph.symm
        (SolidTorus.twist n (unknotExteriorHomeomorph x)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (rfl)

/-- The $`-1 / n`-surgery on the unknot embeds its exterior onto the exterior itself. -/
theorem range_unknotInvIntDehnFilling_exteriorEmbedding (n : ℤ) :
    range (unknotInvIntDehnFilling n).exteriorEmbedding = knotExterior (Φ := unknotSolidTorus) := by
  rw [unknotInvIntDehnFilling, (unknotExteriorTwist n).surjective.range_comp, Subtype.range_coe]

/-- The filling solid torus of the $`-1 / n`-surgery on the unknot is
{name}`TauCeti.unknotSolidTorus`. -/
@[simp]
theorem unknotInvIntDehnFilling_solidTorusEmbedding (n : ℤ) :
    (unknotInvIntDehnFilling n).solidTorusEmbedding = unknotSolidTorus :=
  (rfl)

/-- The $`-1 / n`-surgery on the unknot glues the boundary tori by the shear
$`(a, b) \mapsto (a, b a^{-n})`. -/
@[simp]
theorem unknotInvIntDehnFilling_gluing (n : ℤ) :
    (unknotInvIntDehnFilling n).gluing =
      (Matrix.GeneralLinearGroup.transvection 1 0 (by decide) (-n)).torusHomeomorph :=
  (rfl)

end InvIntSurgery

namespace DehnFilling

variable {Y : Type*} [TopologicalSpace Y]

/-- *$`0`-surgery on the unknot.* A Dehn filling of the exterior of the unknot along the longitude
of its standard solid torus neighbourhood, the slope $`0` in the preferred framing, whose gluing is
isotopic to a homeomorphism induced by an invertible integral matrix, is homeomorphic to
$`S^1 \times S^2`. -/
theorem nonempty_homeomorph_circle_prod_sphere_of_unknot_longitude
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude Y)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic F.gluing.toContinuousMap A.torusHomeomorph.toContinuousMap) :
    Nonempty (Y ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hswap : Isotopic unknotZeroDehnFilling.gluing.toContinuousMap
      (Matrix.GeneralLinearGroup.swap ℤ (0 : Fin 2) 1).torusHomeomorph.toContinuousMap := by
    rw [unknotZeroDehnFilling_gluing, Matrix.GeneralLinearGroup.torusHomeomorph_swap]
    exact Isotopic.refl _ (Homeomorph.prodComm Circle Circle).isEmbedding
  obtain ⟨e, -⟩ := F.exists_homeomorph_of_isotopic_torusHomeomorph unknotZeroDehnFilling hA hswap
  exact ⟨e⟩

end DehnFilling

end TauCeti
