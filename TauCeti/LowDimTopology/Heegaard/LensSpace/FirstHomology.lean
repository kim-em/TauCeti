/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram
public import TauCeti.LowDimTopology.Heegaard.LensSpace.StraightDiagram
import scripts.DocRoles

set_option doc.verso true

/-!
# The curve homology of the lens space diagram is the first homology of the lens space

Fix $`p \ge 1`, a unit $`q` of $`\mathbb{Z}/p` and an integer $`m` lifting it. The incidence data
{name}`TauCeti.HeegaardRegionSystem.lensSpace` applied to $`p`, $`q` and $`r` records the genus-one
diagram on the torus $`T^2 = \mathbb{R}^2 / \mathbb{Z}^2` with straight circles $`\alpha` of
direction $`(1, 0)` and $`\beta` of direction $`(m, p)`, and its group
{forward_lean (ns := TauCeti.HeegaardRegionSystem)}`CurveHomology` of $`1`-cycles of
$`\alpha \cup \beta` modulo boundaries of domains is
$`H_1(T^2) / \langle[\alpha], [\beta]\rangle = \mathbb{Z}^2 / \langle(1, 0), (m, p)\rangle`
({name}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyStraightEquiv`). This file identifies it
with the first singular homology of the lens space the diagram presents.

For $`s p + t m = 1` and $`\mathcal{l}_1 = -m \mathcal{l}_0` modulo $`p`, the lens space
$`L(p; \ell_0, \ell_1)` is the filling of the exterior of the unknot whose gluing carries the
meridian of the filling solid torus to the $`(p, m)` curve
({name}`TauCeti.unknotLensSpaceDehnFilling`). The diagram drawn on its Heegaard torus by
{name}`TauCeti.DehnFilling.unknotDiagramTorusMap` has $`\alpha` bounding the meridian disc of the
exterior and $`\beta` the meridian of the filling solid torus, and the drawing induces
$`\mathbb{Z}^2 / \langle(1, 0), (m, p)\rangle \simeq H_1(L(p; \ell_0, \ell_1); \mathbb{Z})`
({name}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv`). Composing,

  $`\operatorname{CurveHomology} \simeq H_1(L(p; \ell_0, \ell_1); \mathbb{Z})`

({forward}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv`), which sends the class
of a cycle of $`\alpha \cup \beta` to the class in the lens space of the loop it draws on the
Heegaard torus ({forward}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv_mk`).
This is the identification of the native
{forward_lean (ns := TauCeti.HeegaardRegionSystem)}`CurveHomology` with $`H_1(Y)`, through the
Mayer–Vietoris quotient $`H_1(\Sigma) / \langle[\alpha], [\beta]\rangle`, for the genus-one diagrams
of lens spaces.

Under it the class $`\varepsilon(x, y)` of two generators, built from paths along the arcs of
$`\alpha` from $`x` to $`y` and back along the arcs of $`\beta`, is the class in
$`H_1(L(p; \ell_0, \ell_1))` of the loop drawn by the straight diagram
({forward}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv_epsilon`). Read in
$`H_1(L(p; \ell_0, \ell_1); \mathbb{Z}) \cong \mathbb{Z}/p`
({name}`TauCeti.DehnFilling.unknotFirstHomologyEquivZMod`), it is $`-q^{-1} (b - a)` for the
generators at the points $`a` and $`b` of $`\mathbb{Z}/p`
({forward (full := TauCeti.HeegaardRegionSystem.unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv_epsilon)}`HeegaardRegionSystem.unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv_epsilon`).
So distinct generators have distinct classes $`\varepsilon` in the first homology of the lens space,
and every class of $`H_1(L(p; \ell_0, \ell_1))` is $`\varepsilon(x, y)` for exactly one $`y`.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv`: the isomorphism
  $`\operatorname{CurveHomology} \simeq H_1(L(p; \ell_0, \ell_1); \mathbb{Z})`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv_mk`: a cycle of
  $`\alpha \cup \beta` goes to the class of the loop it draws.
* {forward}`TauCeti.HeegaardRegionSystem.unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv`:
  read in $`\mathbb{Z}/p`, the isomorphism is $`-q^{-1}` times the identification
  {name}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyEquiv` of the region system.
* {forward}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv_epsilon`,
  {forward (full := TauCeti.HeegaardRegionSystem.unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv_epsilon)}`HeegaardRegionSystem.unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv_epsilon`:
  the classes $`\varepsilon(x, y)` in the first homology of the lens space.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (the first homology of the manifold
  presented by a Heegaard diagram), §2.4 (Definition 2.11 of $`\varepsilon(x, y)`) and §3.1 (the
  genus-one diagrams of lens spaces).
-/

public section

noncomputable section

open ContinuousMap (singularHomologyMap)

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p} {m : ℤ} {ℓ : Fin 2 → (ZMod p)ˣ}
  {s t : ℤ} (hm : (m : ZMod p) = q) (hst : s * p + t * m = 1) (hℓ : (ℓ 1 : ZMod p) = -m * ℓ 0)

variable (r) in
/-- *The curve homology of the lens space diagram is the first homology of the lens space.* For an
integer {lean}`m` lifting the unit {lean}`q` of $`\mathbb{Z}/p`, with $`s p + t m = 1` and
$`\mathcal{l}_1 = -m \mathcal{l}_0` modulo {lean}`p`, the group {name}`CurveHomology` of the region
system {lean}`lensSpace p q r` is isomorphic to the first singular homology of the lens space
$`L(p; \ell_0, \ell_1)`: identify it with
$`H_1(T^2) / \langle[\alpha], [\beta]\rangle = \mathbb{Z}^2 / \langle(1, 0), (m, p)\rangle` on the
torus where the diagram is drawn
({name}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyStraightEquiv`), and draw that torus on
the Heegaard torus of $`L(p; \ell_0, \ell_1)`, presented as the $`p / m`-surgery on the unknot
({name}`TauCeti.DehnFilling.unknotDiagramQuotientEquiv`). -/
def lensSpaceCurveHomologySingularEquiv :
    (lensSpace p q r).CurveHomology ≃+
      ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1 :=
  (lensSpaceCurveHomologyStraightEquiv r hm).trans
    ((unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotDiagramQuotientEquiv
      (E := EuclideanSpace ℝ (Fin 3)) (unknotLensSpaceDehnFilling_gluing_torusCurve hst hℓ)
      (by simp))

/-- *A cycle of $`\alpha \cup \beta` goes to the class of the loop it draws.* The isomorphism
$`\operatorname{CurveHomology} \simeq H_1(L(p; \ell_0, \ell_1); \mathbb{Z})` sends the class of a
cycle of $`\alpha \cup \beta` to the image in the lens space, along the drawing of the diagram on
its Heegaard torus, of the class in $`H_1(\mathbb{R}^2 / \mathbb{Z}^2; \mathbb{Z})` of the
displacement of the cycle ({name}`lensSpaceArcClass`). -/
@[simp]
theorem lensSpaceCurveHomologySingularEquiv_mk (c : (lensSpace p q r).arcCycles) :
    lensSpaceCurveHomologySingularEquiv r hm hst hℓ (CurveHomology.mk _ c) =
      singularHomologyMap ℤ 1 (unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm
          (lensSpaceArcClass r hm c)) := by
  rw [lensSpaceCurveHomologySingularEquiv, AddEquiv.trans_apply,
    lensSpaceCurveHomologyStraightEquiv_mk, DehnFilling.unknotDiagramQuotientEquiv_mk]

/-- *The isomorphism read in $`\mathbb{Z}/p`.* Through the first homology
$`H_1(L(p; \ell_0, \ell_1); \mathbb{Z}) \cong \mathbb{Z}/p` of the surgery on the unknot, the
isomorphism $`\operatorname{CurveHomology} \simeq H_1(L(p; \ell_0, \ell_1); \mathbb{Z})` is
$`-q^{-1}` times the identification {name}`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyEquiv`
of {name}`CurveHomology` with $`\mathbb{Z}/p` by the winding of cycles around $`\beta`. -/
theorem unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv
    (ξ : (lensSpace p q r).CurveHomology) :
    (unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotFirstHomologyEquivZMod
        (E := EuclideanSpace ℝ (Fin 3)) (by simp)
        (unknotLensSpaceDehnFilling_gluing_torusCurve hst hℓ)
        (lensSpaceCurveHomologySingularEquiv r hm hst hℓ ξ) =
      ZMod.ringEquivCongr (Int.natAbs_natCast p).symm
        (-((q⁻¹ : (ZMod p)ˣ) * lensSpaceCurveHomologyEquiv p q r ξ)) := by
  rw [lensSpaceCurveHomologySingularEquiv, AddEquiv.trans_apply,
    DehnFilling.unknotFirstHomologyEquivZMod_unknotDiagramQuotientEquiv,
    lensQuotientEquiv_lensSpaceCurveHomologyStraightEquiv]

/-- *The classes $`\varepsilon` in the first homology of the lens space.* Under the isomorphism
$`\operatorname{CurveHomology} \simeq H_1(L(p; \ell_0, \ell_1); \mathbb{Z})`, the class
$`\varepsilon(x, y)` of two generators of the region system is the image of the class
$`\varepsilon(x, y)` of the corresponding intersection points of the drawn straight diagram, the
class of a loop from {lean}`x` to {lean}`y` along $`\alpha` and back along $`\beta`. -/
theorem lensSpaceCurveHomologySingularEquiv_epsilon (x y : (lensSpace p q r).Generator) :
    lensSpaceCurveHomologySingularEquiv r hm hst hℓ ((lensSpace p q r).epsilon x y) =
      (unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotDiagramQuotientEquiv
        (E := EuclideanSpace ℝ (Fin 3)) (unknotLensSpaceDehnFilling_gluing_torusCurve hst hℓ)
        (by simp)
        (straightDiagramEpsilon (by simp [isCoprime_one_left])
          (by simpa using ZMod.isCoprime_of_intCast_eq_unit hm)
          (by simp [NeZero.ne p]) (lensSpaceStraightGeneratorEquiv hm x)
          (lensSpaceStraightGeneratorEquiv hm y)) := by
  rw [lensSpaceCurveHomologySingularEquiv, AddEquiv.trans_apply,
    lensSpaceCurveHomologyStraightEquiv_epsilon]

/-- *The classes $`\varepsilon` read in $`\mathbb{Z}/p`.* Through
$`H_1(L(p; \ell_0, \ell_1); \mathbb{Z}) \cong \mathbb{Z}/p`, the class $`\varepsilon(x, y)` of the
generators at the points $`a` and $`b` of $`\mathbb{Z}/p` is $`-q^{-1} (b - a)`. In particular
distinct generators have distinct classes $`\varepsilon` in the first homology of the lens space. -/
theorem unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv_epsilon
    (x y : (lensSpace p q r).Generator) :
    (unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotFirstHomologyEquivZMod
        (E := EuclideanSpace ℝ (Fin 3)) (by simp)
        (unknotLensSpaceDehnFilling_gluing_torusCurve hst hℓ)
        (lensSpaceCurveHomologySingularEquiv r hm hst hℓ ((lensSpace p q r).epsilon x y)) =
      ZMod.ringEquivCongr (Int.natAbs_natCast p).symm
        (-((q⁻¹ : (ZMod p)ˣ) * ((lensSpace p q r).point y 0 - (lensSpace p q r).point x 0))) := by
  rw [unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv,
    lensSpaceCurveHomologyEquiv_epsilon]

end HeegaardRegionSystem

end TauCeti
