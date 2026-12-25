/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Analysis.Complex.Euclidean.Four
public import TauCeti.Analysis.Normed.Lp.ProdLp.Sphere
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.KnotTheory.SmoothCircle
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Exterior
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior of the unknot is a solid torus

Write $`\mathbb{R}^4 = \mathbb{C}^2` through
$`(z, w) \mapsto (\operatorname{Re} z, \operatorname{Im} z, \operatorname{Re} w, \operatorname{Im} w)`
({name}`TauCeti.complexProdToEuclideanFour`). The unknot {name}`TauCeti.unknot` is the great circle
$`\zeta \mapsto (\zeta, 0)` of the unit sphere $`S^3`. It has the explicit solid torus neighbourhood
$`(w, \zeta) \mapsto (\zeta, w) / \sqrt{1 + \|w\|^2}` ({forward}`TauCeti.unknotSolidTorus`), whose
image is the solid torus $`\|w\| \le \|z\|` of the genus-one Heegaard splitting of $`S^3`. Its knot
exterior is the complementary solid torus $`\|z\| \le \|w\|`
({forward}`TauCeti.knotExterior_unknotSolidTorus`), which is homeomorphic to $`D^2 \times S^1`
through $`(z, w) \mapsto (z / \|w\|, w / \|w\|)` ({forward}`TauCeti.unknotExteriorHomeomorph`).

On the common boundary torus this homeomorphism exchanges the two circle factors
({forward}`TauCeti.unknotExteriorHomeomorph_symm_boundaryInclusion`): the point $`(a, b)` of the
boundary torus of the exterior is the point $`(b, a)` of the boundary torus of the neighbourhood. So
the meridian $`a \mapsto (a, 1)` of the exterior solid torus is the longitude $`a \mapsto (1, a)` of
the unknot, and the longitude of the exterior solid torus is the meridian of the unknot. The
preferred ($`0`-) framing of a knot is the one whose longitude is null-homologous in the knot
exterior. For the unknot more is true: the longitude of {forward}`TauCeti.unknotSolidTorus` bounds a
meridian disc of the exterior, so in particular it is null-homologous there and is the preferred
longitude.

This is the geometric input to the surgery descriptions of the unknot: Dehn filling the exterior of
the unknot along a slope glues a second solid torus to this one along their boundary tori, which
gives $`S^3` for the slope $`\infty`, $`S^1 \times S^2` for the slope $`0`, and lens spaces for the
other slopes.

## Main definitions

* {forward}`TauCeti.unknotSolidTorus`: the standard solid torus neighbourhood of the unknot.
* {forward}`TauCeti.unknotExteriorHomeomorph`: the exterior of the unknot is a solid torus.

## Main results

* {forward}`TauCeti.isSolidTorusNeighborhood_unknotSolidTorus`: {forward}`TauCeti.unknotSolidTorus`
  is a solid torus neighbourhood of {name}`TauCeti.unknot`.
* {forward}`TauCeti.knotExterior_unknotSolidTorus`: the exterior of the unknot is the solid torus
  $`x_0^2 + x_1^2 \le x_2^2 + x_3^2`.
* {forward}`TauCeti.unknotExteriorHomeomorph_symm_boundaryInclusion`: on the boundary torus, the
  identification of the exterior with a solid torus exchanges meridian and longitude.
* {forward}`TauCeti.unknotExteriorHomeomorph_exteriorBoundaryInclusion`: the boundary torus of the
  exterior of the unknot is the boundary torus of $`D^2 \times S^1` with the circle factors
  exchanged.
* {forward}`TauCeti.unknotExteriorHomeomorph_symm_notMem_range`: the exterior of the unknot misses
  the unknot.

## References

* D. Rolfsen, _Knots and Links_, Publish or Perish (1976), Section 2E (solid tori, meridians and
  longitudes) and Chapter 9 (the decomposition of $`S^3` into two solid tori, and surgery on the
  unknot).
-/

public section

noncomputable section

open Metric Set Topology

namespace TauCeti

/-! ### The standard solid torus neighbourhood of the unknot -/

/-- The standard solid torus neighbourhood of the unknot:
$`(w, \zeta) \mapsto (\zeta, w) / \sqrt{1 + \|w\|^2}` in the coordinates
$`\mathbb{R}^4 = \mathbb{C}^2` of {name}`TauCeti.complexProdToEuclideanFour`. Its image is the solid
torus $`\|w\| \le \|z\|`, its meridian discs are $`w \mapsto (\zeta, w) / \sqrt{1 + \|w\|^2}` and
its longitude is $`\zeta \mapsto (\zeta, 1) / \sqrt{2}`. -/
def unknotSolidTorus (p : SolidTorus) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  LinearIsometryEquiv.unitSphereIsometryEquiv complexProdToEuclideanFour
    ((sphereProdSndLeHomeomorph ℂ ℂ).symm (Circle.homeomorphSphere p.2, p.1))

@[simp]
theorem coe_unknotSolidTorus_apply (p : SolidTorus) :
    (unknotSolidTorus p : EuclideanSpace ℝ (Fin 4)) =
      complexProdToEuclideanFour (WithLp.toLp 2
        ((√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • (p.2 : ℂ), (√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • (p.1 : ℂ))) := by
  simp [unknotSolidTorus]

/-- The coordinates in $`\mathbb{C}^2` of a point of the unit sphere of $`\mathbb{R}^4`, as a point
of the unit sphere of $`\mathbb{C}^2`. -/
private abbrev toComplexProd : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
    sphere (0 : WithLp 2 (ℂ × ℂ)) 1 :=
  (LinearIsometryEquiv.unitSphereIsometryEquiv complexProdToEuclideanFour.symm).toHomeomorph

/-- The solid torus $`D^2 \times S^1` is $`S^1 \times D^2` with its factors exchanged. -/
private abbrev solidTorusSwap : SolidTorus ≃ₜ sphere (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
  (Homeomorph.prodComm _ _).trans (Circle.homeomorphSphere.prodCongr (Homeomorph.refl _))

private theorem toComplexProd_unknotSolidTorus (p : SolidTorus) :
    toComplexProd (unknotSolidTorus p) =
      ((sphereProdSndLeHomeomorph ℂ ℂ).symm (solidTorusSwap p)).val := by
  ext1
  -- Keep `complexProdToEuclideanFour` folded so that it cancels against its inverse.
  simp [unknotSolidTorus, toComplexProd, -complexProdToEuclideanFour_apply]

/-- The image of the open solid torus under {name}`TauCeti.unknotSolidTorus` is the open solid torus
$`\|w\| < \|z\|`. -/
private theorem image_unknotSolidTorus :
    unknotSolidTorus '' {p | ‖(p.1 : ℂ)‖ < 1} =
      {x | ‖(toComplexProd x : WithLp 2 (ℂ × ℂ)).snd‖ <
        ‖(toComplexProd x : WithLp 2 (ℂ × ℂ)).fst‖} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hc : 0 < (√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    simp only [mem_ofPred_eq] at hp
    simp only [mem_ofPred_eq, toComplexProd_unknotSolidTorus,
      coe_sphereProdSndLeHomeomorph_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using mul_lt_mul_of_pos_left hp hc
  · intro hx
    have hle : toComplexProd x ∈ {y : sphere (0 : WithLp 2 (ℂ × ℂ)) 1 |
        ‖(y : WithLp 2 (ℂ × ℂ)).snd‖ ≤ ‖(y : WithLp 2 (ℂ × ℂ)).fst‖} := by
      simp only [mem_ofPred_eq]
      exact le_of_lt hx
    refine ⟨solidTorusSwap.symm (sphereProdSndLeHomeomorph ℂ ℂ ⟨_, hle⟩), ?_, ?_⟩
    · have hfst : 0 < ‖(toComplexProd x : WithLp 2 (ℂ × ℂ)).fst‖ :=
        (norm_nonneg _).trans_lt hx
      simp only [mem_ofPred_eq]
      simpa [norm_smul] using (inv_mul_lt_one₀ hfst).2 hx
    · apply toComplexProd.injective
      rw [toComplexProd_unknotSolidTorus, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

/-- {name}`TauCeti.unknotSolidTorus` is a solid torus neighbourhood of {name}`TauCeti.unknot`. -/
theorem isSolidTorusNeighborhood_unknotSolidTorus :
    IsSolidTorusNeighborhood unknot unknotSolidTorus where
  isEmbedding := by
    rw [← toComplexProd.isEmbedding.of_comp_iff]
    have h : toComplexProd ∘ unknotSolidTorus =
        Subtype.val ∘ (sphereProdSndLeHomeomorph ℂ ℂ).symm ∘ solidTorusSwap :=
      funext toComplexProd_unknotSolidTorus
    rw [h]
    exact IsEmbedding.subtypeVal.comp
      ((sphereProdSndLeHomeomorph ℂ ℂ).symm.isEmbedding.comp solidTorusSwap.isEmbedding)
  apply_zero z := by
    ext1
    rw [coe_unknot_apply, ← complexToEuclideanFour_apply, ← complexProdToEuclideanFour_toLp_zero]
    simp
  isOpen_image := by
    rw [image_unknotSolidTorus]
    exact isOpen_lt (by fun_prop) (by fun_prop)

/-! ### The exterior of the unknot -/

private theorem mem_knotExterior_unknotSolidTorus_iff
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ knotExterior (Φ := unknotSolidTorus) ↔
      ‖(toComplexProd x : WithLp 2 (ℂ × ℂ)).fst‖ ≤
        ‖(toComplexProd x : WithLp 2 (ℂ × ℂ)).snd‖ := by
  rw [mem_knotExterior, image_unknotSolidTorus, mem_ofPred_eq, not_lt]

/-- *The exterior of the unknot* for its standard solid torus neighbourhood is the solid torus
$`x_0^2 + x_1^2 \le x_2^2 + x_3^2` of the unit sphere of $`\mathbb{R}^4`. -/
theorem knotExterior_unknotSolidTorus :
    knotExterior (Φ := unknotSolidTorus) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
  ext x
  rw [mem_knotExterior_unknotSolidTorus_iff, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [Complex.norm_mul_self_eq_normSq, sq]

/-- *The exterior of the unknot is a solid torus.* The exterior of the standard solid torus
neighbourhood of the unknot, the solid torus $`\|z\| \le \|w\|` in the coordinates
$`\mathbb{R}^4 = \mathbb{C}^2`, is homeomorphic to $`D^2 \times S^1` through
$`(z, w) \mapsto (z / \|w\|, w / \|w\|)`. -/
def unknotExteriorHomeomorph : knotExterior (Φ := unknotSolidTorus) ≃ₜ SolidTorus :=
  ((toComplexProd.subtype fun _ ↦ mem_knotExterior_unknotSolidTorus_iff).trans
    (sphereProdFstLeHomeomorph ℂ ℂ)).trans
    SolidTorus.homeomorphBallSphere.symm

/- In the next three proofs `mem_ofPred_eq` is excluded: it rewrites the set-builder subtype of
`TauCeti.sphereProdFstLeHomeomorph`, after which its coordinate simp lemmas no longer match. -/

@[simp]
theorem coe_unknotExteriorHomeomorph_apply_fst (x : knotExterior (Φ := unknotSolidTorus)) :
    ((unknotExteriorHomeomorph x).1 : ℂ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖⁻¹ •
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).fst := by
  simp [unknotExteriorHomeomorph, -mem_ofPred_eq]

@[simp]
theorem coe_unknotExteriorHomeomorph_apply_snd (x : knotExterior (Φ := unknotSolidTorus)) :
    ((unknotExteriorHomeomorph x).2 : ℂ) =
      ‖(complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd‖⁻¹ •
        (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).snd := by
  simp [unknotExteriorHomeomorph, -mem_ofPred_eq]

@[simp]
theorem coe_unknotExteriorHomeomorph_symm_apply (p : SolidTorus) :
    ((unknotExteriorHomeomorph.symm p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      complexProdToEuclideanFour (WithLp.toLp 2
        ((√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • (p.1 : ℂ), (√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ • (p.2 : ℂ))) := by
  simp [unknotExteriorHomeomorph, -mem_ofPred_eq]

/-- *The exterior of the unknot exchanges meridian and longitude.* On the boundary torus, the
identification {name}`TauCeti.unknotExteriorHomeomorph` of the exterior of the unknot with
$`D^2 \times S^1` exchanges the two circle factors: the point $`(a, b)` of the boundary torus of the
exterior is the point $`(b, a)` of the boundary torus of {name}`TauCeti.unknotSolidTorus`. So the
boundary $`a \mapsto (a, 1)` of the meridian disc $`w \mapsto (w, 1)` of the exterior is the
longitude $`a \mapsto (1, a)` of the unknot, and the longitude $`b \mapsto (1, b)` of the exterior
is the meridian $`b \mapsto (b, 1)` of the unknot. -/
theorem unknotExteriorHomeomorph_symm_boundaryInclusion (q : Circle × Circle) :
    (unknotExteriorHomeomorph.symm (SolidTorus.boundaryInclusion q) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      unknotSolidTorus (SolidTorus.boundaryInclusion q.swap) := by
  ext1
  simp

/-- On the boundary torus, {name}`TauCeti.unknotExteriorHomeomorph` sends the exterior boundary
point {lean}`r` to {lean}`SolidTorus.boundaryInclusion r.swap`, exchanging the two circle factors.
This is the forward counterpart of {name}`TauCeti.unknotExteriorHomeomorph_symm_boundaryInclusion`.
-/
@[simp]
theorem unknotExteriorHomeomorph_exteriorBoundaryInclusion (r : Circle × Circle) :
    unknotExteriorHomeomorph
        (isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryInclusion r) =
      SolidTorus.boundaryInclusion r.swap := by
  rw [← unknotExteriorHomeomorph.apply_symm_apply (SolidTorus.boundaryInclusion r.swap)]
  refine congrArg _ (Subtype.ext ?_)
  rw [unknotExteriorHomeomorph_symm_boundaryInclusion, Prod.swap_swap,
    IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply]

/-- The identification {name}`TauCeti.unknotExteriorHomeomorph` of the exterior of the unknot with
the solid torus carries the boundary torus of the exterior into $`\partial D^2 \times S^1`. -/
theorem unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range (r : Circle × Circle) :
    unknotExteriorHomeomorph
        (isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryInclusion r) ∈
      range SolidTorus.boundaryInclusion :=
  ⟨r.swap, (unknotExteriorHomeomorph_exteriorBoundaryInclusion r).symm⟩

/-- The exterior of the unknot misses the unknot. -/
theorem unknotExteriorHomeomorph_symm_notMem_range (p : SolidTorus) :
    (unknotExteriorHomeomorph.symm p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ range unknot :=
  fun hp ↦ (mem_knotExterior.mp (unknotExteriorHomeomorph.symm p).property)
    (isSolidTorusNeighborhood_unknotSolidTorus.range_subset_image hp)

end TauCeti
