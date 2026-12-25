/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.DehnFilling.FirstHomology
public import TauCeti.LowDimTopology.Heegaard.StraightDiagram
import scripts.DocRoles

set_option doc.verso true

/-!
# Genus-one diagrams drawn on the Heegaard torus of a filling of the unknot

Let $`Y` be a Dehn filling of the exterior of the unknot whose gluing carries the meridian of the
filling solid torus to the $`(p, q)` curve of the boundary torus, in the framing of
{name}`TauCeti.unknotSolidTorus`: a lens space for $`p > 0`
({name}`TauCeti.unknotLensSpaceDehnFilling`), $`S^1 \times S^2` for $`p = 0`
({name}`TauCeti.unknotZeroDehnFilling`). Its genus-one Heegaard diagram is drawn on the torus
$`T^2 = \mathbb{R}^2 / \mathbb{Z}^2` ({lean}`UnitAddTorus (Fin 2)`) with the straight circles
$`\alpha` of direction $`(1, 0)` and $`\beta` of direction $`(q, p)`, as in
{module}`TauCeti.LowDimTopology.Heegaard.StraightDiagram`. This file puts the drawing on the
Heegaard torus of $`Y` and identifies $`H_1(T^2) / \langle[\alpha], [\beta]\rangle` with the first
singular homology of $`Y`.

*The drawing.* The map {forward}`TauCeti.DehnFilling.unknotDiagramTorusMap` sends the point
$`(x, y)` of $`T^2` to the point $`\Phi(e^{2\pi i y}, e^{2\pi i x})` of the boundary torus of the
unknot exterior. It draws the diagram on the Heegaard surface of the splitting of $`Y` into the
exterior and the filling solid torus:

* the curve $`\alpha` is the boundary of the meridian disc of the exterior, which is a solid torus
  through {name}`TauCeti.unknotExteriorHomeomorph`
  ({forward}`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`);
* the curve $`\beta` is the meridian of the filling solid torus, the boundary of its meridian disc
  ({forward}`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`).

*First homology.* Write $`[n] \in H_1(T^2; \mathbb{Z})` for the class of $`n \in \mathbb{Z}^2` under
{name}`TauCeti.torusFirstHomologyEquiv`, the class of the straight loop of direction $`n`. Its image
in $`Y` is the class of the $`(n_1, n_0)` curve of the boundary torus of the unknot
({forward}`TauCeti.DehnFilling.singularHomologyMap_unknotDiagramTorusMap`), which the first homology
$`H_1(Y; \mathbb{Z}) \cong \mathbb{Z} / p` of
{name}`TauCeti.DehnFilling.unknotFirstHomologyEquivZMod` reads as $`n_1` modulo $`p`. The classes
$`[\alpha] = [(1, 0)]` and $`[\beta] = [(q, p)]` therefore vanish in $`Y`, and the drawing induces
an isomorphism

  $`H_1(T^2) / \langle [\alpha], [\beta] \rangle = \mathbb{Z}^2 / \langle (1, 0), (q, p) \rangle \simeq H_1(Y; \mathbb{Z})`

({forward}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv`,
{forward}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`). This is the Mayer–Vietoris
identification $`H_1(Y) = H_1(\Sigma) / \langle[\alpha], [\beta]\rangle` of a genus-one Heegaard
diagram, read on the torus where the diagram is drawn. Through it, the classes $`\varepsilon(x, y)`
of the straight diagram, lattice displacements of loops along $`\alpha` and back along $`\beta`,
become classes in $`H_1(Y)`
({forward}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_straightDiagramEpsilon`).

The $`3`-sphere, the filling along the meridian, is the case $`p = 1, q = 0`: its diagram has
$`\alpha = (1, 0)` and $`\beta = (0, 1)`, and
$`H_1(S^3) = \mathbb{Z}^2 / \langle(1, 0), (0, 1)\rangle = 0`
({forward}`TauCeti.unknotMeridianDiagramQuotientEquiv`). $`S^1 \times S^2`, the $`0`-surgery, is the
case $`p = 0, q = 1`: the meridian of the filling solid torus is glued to $`\alpha` itself, and
$`H_1(S^1 \times S^2) = \mathbb{Z}^2 / \langle(1, 0)\rangle \cong \mathbb{Z}`
({forward}`TauCeti.circleTimesSphereDiagramQuotientEquiv`). The lens spaces, with the comparison of
their region systems, are in
{module -checked}`TauCeti.LowDimTopology.Heegaard.LensSpace.FirstHomology`.

## Main definitions

* {forward}`TauCeti.DehnFilling.unknotDiagramTorusMap`: the drawing torus
  $`\mathbb{R}^2 / \mathbb{Z}^2` mapped onto the Heegaard torus of a filling of the unknot exterior.
* {forward}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv`: the isomorphism
  $`\mathbb{Z}^2 / \langle (1, 0), (q, p) \rangle \simeq H_1(Y; \mathbb{Z})` induced by the drawing.

## Main results

* {forward}`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`,
  {forward}`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`: the drawn curves $`\alpha`
  and $`\beta` are the boundaries of the meridian discs of the two solid tori.
* {forward}`TauCeti.DehnFilling.singularHomologyMap_unknotDiagramTorusMap`: the drawing on first
  homology.
* {forward}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`: the isomorphism is induced by the
  drawing.
* {forward}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_straightDiagramEpsilon`: the classes
  $`\varepsilon(x, y)` of the straight diagram in $`H_1(Y)`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (the first homology
  $`H_1(\Sigma) / \langle[\alpha_1], \ldots, [\alpha_g], [\beta_1], \ldots, [\beta_g]\rangle` of the
  manifold presented by a Heegaard diagram) and §2.4 (Definition 2.11 of $`\varepsilon(x, y)`).
* D. Rolfsen, _Knots and Links_, Publish or Perish (1976), Chapter 9 (genus-one Heegaard diagrams
  of lens spaces and of $`S^1 \times S^2` as surgeries on the unknot).
-/

public section

noncomputable section

open Module ContinuousMap TauCeti.HurewiczOne

namespace TauCeti

namespace DehnFilling

variable {s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace E Y] (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s Y)

/-! ### The drawing -/

/-- *The drawing torus on the Heegaard torus of a filling of the unknot.* The point $`(x, y)` of
$`\mathbb{R}^2 / \mathbb{Z}^2` goes to the point $`\Phi(e^{2\pi i y}, e^{2\pi i x})` of the boundary
torus of the unknot exterior, in the coordinates of {name}`TauCeti.unknotSolidTorus`. The straight
circles of directions $`(1, 0)` and $`(q, p)` go to the boundaries of the meridian discs of the
exterior and of the filling solid torus
({forward}`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom_one_zero`,
{forward}`TauCeti.DehnFilling.unknotDiagramTorusMap_straightCircleHom`). -/
def unknotDiagramTorusMap : C(UnitAddTorus (Fin 2), Y) :=
  F.unknotBoundaryTorusMap.comp
    (ContinuousMap.prodSwap.comp circleProdHomeomorphUnitAddTorus.symm.toContinuousMap)

@[simp]
theorem unknotDiagramTorusMap_apply (x : UnitAddTorus (Fin 2)) :
    F.unknotDiagramTorusMap x =
      F.unknotBoundaryTorusMap (AddCircle.toCircle (x 1), AddCircle.toCircle (x 0)) := by
  simp [unknotDiagramTorusMap, circleProdHomeomorphUnitAddTorus_symm_apply]

/-- *The drawn $`\alpha` bounds a disc in the exterior.* The straight circle of direction $`(1, 0)`,
run at the time {lean}`t`, is drawn as the point $`e^{-1}(e^{2\pi i t}, 1)` of the boundary of the
meridian disc $`e^{-1}(D^2 \times \{1\})` of the exterior of the unknot, a solid torus through
{forward_lean}`e = TauCeti.unknotExteriorHomeomorph`. -/
theorem unknotDiagramTorusMap_straightCircleHom_one_zero (t : unitInterval) :
    F.unknotDiagramTorusMap (straightCircleHom UnitAddCircle ![1, 0] ((t : ℝ) : UnitAddCircle)) =
      F.exteriorEmbedding (unknotExteriorHomeomorph.symm
        (SolidTorus.boundaryInclusion (torusCurve 1 0 t))) := by
  rw [unknotDiagramTorusMap_apply, unknotBoundaryTorusMap_apply]
  refine congrArg F.exteriorEmbedding ((Homeomorph.eq_symm_apply _).2 ?_)
  rw [unknotExteriorHomeomorph_exteriorBoundaryInclusion]
  simp [torusCurve_apply, AddCircle.toCircle_apply_mk]

variable {p : ℕ} {q : ℤ} (hpq : ∀ t, F.gluing (torusCurve 1 0 t) = torusCurve p q t)

include hpq in
/-- *The drawn $`\beta` is the meridian of the filling solid torus.* If the gluing carries the
meridian $`(1, 0)` of the filling solid torus to the $`(p, q)` curve, the straight circle of
direction $`(q, p)`, run at the time {lean}`t`, is drawn as the point $`(e^{2\pi i t}, 1)` of the
boundary of the meridian disc $`D^2 \times \{1\}` of the filling solid torus. -/
theorem unknotDiagramTorusMap_straightCircleHom (t : unitInterval) :
    F.unknotDiagramTorusMap
        (straightCircleHom UnitAddCircle ![q, (p : ℤ)] ((t : ℝ) : UnitAddCircle)) =
      F.solidTorusEmbedding (SolidTorus.boundaryInclusion (torusCurve 1 0 t)) := by
  rw [← F.exteriorEmbedding_exteriorBoundaryInclusion, hpq, unknotDiagramTorusMap_apply,
    unknotBoundaryTorusMap_apply]
  simp [torusCurve_apply, AddCircle.toCircle_nsmul, AddCircle.toCircle_zsmul,
    AddCircle.toCircle_apply_mk, mul_left_comm]

/-! ### First homology -/

/-- *The drawing on first homology.* The class in $`H_1(\mathbb{R}^2 / \mathbb{Z}^2; \mathbb{Z})` of
$`n \in \mathbb{Z}^2`, the class of the straight loop of direction {lean}`n`, is drawn as the class
of the $`(n_1, n_0)` curve of the boundary torus of the unknot. -/
theorem singularHomologyMap_unknotDiagramTorusMap (n : Fin 2 → ℤ) :
    singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) =
      singularHomologyMap ℤ 1 F.unknotBoundaryTorusMap (torusClass (n 1) (n 0)) := by
  rw [torusFirstHomologyEquiv_symm_apply, singularHomologyMap,
    homologyMap_H₁AddEquivHomology_loopClass, singularHomologyMap_torusClass]
  refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  simp only [Path.map_coe, Function.comp_apply, TopCat.hom_ofHom, unknotDiagramTorusMap_apply,
    torusLoop_apply, torusCurve_apply, AddCircle.toCircle_apply_mk, div_one]
  congr 3 <;> ring

variable (hE : finrank ℝ E = 3)

include hpq hE in
/-- Read through the first homology $`H_1(Y; \mathbb{Z}) \cong \mathbb{Z} / p` of the filling, the
class drawn from $`n \in \mathbb{Z}^2` is $`n_1` modulo {lean}`p`. -/
private theorem unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap
    (n : Fin 2 → ℤ) :
    F.unknotFirstHomologyEquivZMod hE hpq
        (singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
          ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n)) =
      (n 1 : ZMod (p : ℤ).natAbs) := by
  rw [singularHomologyMap_unknotDiagramTorusMap,
    unknotFirstHomologyEquivZMod_singularHomologyMap_torusClass]

/-- *The first homology of a filling of the unknot from its drawn diagram.* If the gluing carries
the meridian of the filling solid torus to the $`(p, q)` curve, the genus-one diagram drawn on
$`\mathbb{R}^2 / \mathbb{Z}^2` with straight circles $`\alpha` of direction $`(1, 0)` and $`\beta`
of direction $`(q, p)` presents {lean}`Y` on first homology: the drawing
{name}`TauCeti.DehnFilling.unknotDiagramTorusMap` induces an isomorphism
$`H_1(T^2) / \langle [\alpha], [\beta] \rangle = \mathbb{Z}^2 / \langle (1, 0), (q, p) \rangle \simeq H_1(Y; \mathbb{Z})`,
sending the class of $`n \in \mathbb{Z}^2` to the image of the class of the straight loop of
direction $`n` ({forward}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv_mk`). -/
def unknotDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![q, (p : ℤ)]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj (TopCat.of Y)).homology 1 :=
  (lensQuotientEquiv p q).trans
    ((ZMod.ringEquivCongr (Int.natAbs_natCast p)).symm.toAddEquiv.trans
      (F.unknotFirstHomologyEquivZMod hE hpq).symm.toAddEquiv)

/-- *The isomorphism $`\mathbb{Z}^2 / \langle (1, 0), (q, p) \rangle \simeq H_1(Y; \mathbb{Z})` is
induced by the drawing*: it sends the class of $`n \in \mathbb{Z}^2` to the image in {lean}`Y` of
the class in $`H_1(\mathbb{R}^2 / \mathbb{Z}^2; \mathbb{Z})` of the straight loop of direction
{lean}`n`. -/
@[simp]
theorem unknotDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    F.unknotDiagramQuotientEquiv hpq hE (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) := by
  refine (F.unknotFirstHomologyEquivZMod hE hpq).injective ?_
  rw [unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap]
  simp [unknotDiagramQuotientEquiv]

/-- Read through $`H_1(Y; \mathbb{Z}) \cong \mathbb{Z} / p`, the isomorphism
$`\mathbb{Z}^2 / \langle (1, 0), (q, p) \rangle \simeq H_1(Y; \mathbb{Z})` is the second coordinate
modulo {lean}`p`, as is {name}`TauCeti.lensQuotientEquiv`. -/
theorem unknotFirstHomologyEquivZMod_unknotDiagramQuotientEquiv
    (ξ : (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![q, (p : ℤ)]}).toAddSubgroup) :
    F.unknotFirstHomologyEquivZMod hE hpq (F.unknotDiagramQuotientEquiv hpq hE ξ) =
      ZMod.ringEquivCongr (Int.natAbs_natCast p).symm (lensQuotientEquiv p q ξ) := by
  obtain ⟨n, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [unknotDiagramQuotientEquiv_mk,
    unknotFirstHomologyEquivZMod_singularHomologyMap_unknotDiagramTorusMap, lensQuotientEquiv_mk]
  exact (map_intCast (ZMod.ringEquivCongr (Int.natAbs_natCast p).symm) (n 1)).symm

/-- *The classes $`\varepsilon` of the drawn diagram in $`H_1(Y)`.* For generators {lean}`x` and
{lean}`y` of the straight diagram with $`\alpha` of direction $`(1, 0)` and $`\beta` of direction
$`(q, p)`, let the loop from {lean}`x` along $`\alpha` by the time {lean}`a` to {lean}`y` and back
along $`\beta` by the time {lean}`b` close up with lattice displacement $`n = a(1, 0) + b(q, p)`.
Then the class $`\varepsilon(x, y)` is sent to the image in {lean}`Y` of the class of the straight
loop of direction {lean}`n`. -/
theorem unknotDiagramQuotientEquiv_straightDiagramEpsilon (hq : IsCoprime q p) (hp : p ≠ 0)
    {x y : straightDiagramGenerators ![1, 0] ![q, (p : ℤ)]} {a b : ℝ} {n : Fin 2 → ℤ}
    (hn : ∀ i, a * (![1, 0] : Fin 2 → ℤ) i + b * (![q, (p : ℤ)] : Fin 2 → ℤ) i = n i)
    (hxy : (x : UnitAddTorus (Fin 2)) +
      straightCircleHom UnitAddCircle ![1, 0] (a : UnitAddCircle) = y) :
    F.unknotDiagramQuotientEquiv hpq hE (straightDiagramEpsilon (by simp [isCoprime_one_left])
        (by simpa using hq) (by simpa using hp) x y) =
      singularHomologyMap ℤ 1 F.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) := by
  exact (congrArg _ (straightDiagramEpsilon_eq _ _ _ hn hxy)).trans
    (F.unknotDiagramQuotientEquiv_mk hpq hE n)

end DehnFilling

/-! ### The $`3`-sphere and $`S^1 \times S^2` -/

/-- *The diagram of the $`3`-sphere.* The genus-one diagram drawn on $`\mathbb{R}^2 / \mathbb{Z}^2`
with straight circles $`\alpha` of direction $`(1, 0)` and $`\beta` of direction $`(0, 1)` presents
the $`3`-sphere, the filling of the unknot exterior along the meridian: the drawing induces an
isomorphism $`\mathbb{Z}^2 / \langle (1, 0), (0, 1) \rangle \simeq H_1(S^3; \mathbb{Z})`, both
groups being zero. -/
def unknotMeridianDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![0, 1]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).homology 1 :=
  isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.unknotDiagramQuotientEquiv
    (E := EuclideanSpace ℝ (Fin 3))
    (isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling_gluing_torusCurve 1 0) (by simp)

/-- The isomorphism $`\mathbb{Z}^2 / \langle (1, 0), (0, 1) \rangle \simeq H_1(S^3; \mathbb{Z})` is
induced by the drawing of the diagram on the Heegaard torus of $`S^3`. -/
@[simp]
theorem unknotMeridianDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    unknotMeridianDiagramQuotientEquiv (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1
        isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) :=
  DehnFilling.unknotDiagramQuotientEquiv_mk _ _ _ n

/-- *The diagram of $`S^1 \times S^2`.* For the $`0`-surgery on the unknot, $`S^1 \times S^2`, the
gluing carries the meridian of the filling solid torus to the curve $`\alpha` of direction $`(1, 0)`
itself, and the drawing induces an isomorphism
$`\mathbb{Z}^2 / \langle (1, 0) \rangle \simeq H_1(S^1 \times S^2; \mathbb{Z})`. Isotoping $`\beta`
off $`\alpha`, for instance to the graph of $`\varepsilon \sin(2\pi x)` drawn in
{Lean.Doc.module -checked}`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic`, gives
a diagram with transverse curves and does not change the class $`[\beta] = (1, 0)`. -/
def circleTimesSphereDiagramQuotientEquiv :
    (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![1, 0]}).toAddSubgroup ≃+
      ((singularChains ℤ).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 :=
  unknotZeroDehnFilling.unknotDiagramQuotientEquiv
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    (unknotZeroDehnFilling_gluing_torusCurve 1 0) (by simp)

/-- The isomorphism $`\mathbb{Z}^2 / \langle (1, 0) \rangle \simeq H_1(S^1 \times S^2; \mathbb{Z})`
is induced by the drawing of the diagram on the Heegaard torus of $`S^1 \times S^2`. -/
@[simp]
theorem circleTimesSphereDiagramQuotientEquiv_mk (n : Fin 2 → ℤ) :
    circleTimesSphereDiagramQuotientEquiv (QuotientAddGroup.mk n) =
      singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm n) :=
  DehnFilling.unknotDiagramQuotientEquiv_mk _ _ _ n

end TauCeti
