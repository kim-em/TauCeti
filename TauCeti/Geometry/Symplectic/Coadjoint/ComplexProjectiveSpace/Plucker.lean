/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Hyperplane
public import TauCeti.Topology.ComplexProjectiveSpace.Plucker
import scripts.DocRoles

set_option doc.verso true

/-!
# The KKS form of the hyperplane orbit and the Plücker comparison for planes of $`\mathbb{C}^3`

Identify $`\mathfrak{u}(n + 1)^*` with the Hermitian matrices by the trace pairing
$`\langle H, X\rangle = -i tr(H X)`. The coadjoint orbit of $`U(n + 1)` through
$`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle` is the orbit of rank-$`n` projectors,
the Grassmannian of hyperplanes $`W` of $`\mathbb{C}^{n+1}`, with the inclusion moment map
$`W \mapsto \langle\Pi_W, \cdot\rangle` and its Kirillov–Kostant–Souriau form $`\sigma`. The orbit
is already $`CP^n` with $`+2\pi \omega_{FS}`, through a diffeomorphism $`\Phi` passing from a line
$`L` to the hyperplane $`L^\perp`
({name (full := TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm)}`exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm`,
in the namespace {name}`TauCeti.ComplexProjectiveSpace`). That passage is antiholomorphic, and
composing with complex conjugation {name}`TauCeti.ComplexProjectiveSpace.conjugation` corrects it.
This file proves, for every $`n`,

$`\sigma = -2\pi (\operatorname{conjugation} \circ \Phi)^* \omega_{FS}`,

and, for $`n = 2`, where the orbit is the Grassmannian $`\operatorname{Gr}_2(\mathbb{C}^3)` of
planes, identifies $`\operatorname{conjugation} \circ \Phi` with the Plücker map, so that

$`\sigma_2 = -2\pi \operatorname{Plücker}^* \omega_{FS}`.

* *The Plücker point of a plane $`L^\perp` of $`\mathbb{C}^3` is the conjugate line
  $`\operatorname{conj}(L)`.* The Plücker coordinates of the plane spanned by $`u` and $`v` are the
  $`2 \times 2` minors of $`(u, v)`, which are the coordinates of the cross product $`u \times_3 v`
  in the orthonormal basis $`(e_1 \land e_2, e_2 \land e_0, e_0 \land e_1)` of
  $`\bigwedge^2 \mathbb{C}^3`; their class is the Plücker point of the plane
  ({name}`Euclidean.grassmannian.pluckerPoint`). For the plane $`L^\perp` it is
  $`\operatorname{conj}(L)`
  ({name}`Euclidean.grassmannian.pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`).
  A different orthonormal basis of $`\bigwedge^2 \mathbb{C}^3` changes the identification
  $`\mathbb{P}(\bigwedge^2 \mathbb{C}^3) \cong CP^2` by a unitary map, which preserves
  $`\omega_{FS}` ({name}`TauCeti.ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm`). For
  general $`n` the hyperplane $`x^\perp` is the hyperplane dual to $`[\operatorname{conj}(x)]`
  ({name}`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`),
  but no Plücker map of the hyperplane Grassmannian is formalized here, and the comparison with it
  is made only for $`n = 2`.
* *The sign and the factor.* Conjugation reverses the Fubini–Study form
  ({name}`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`), so the composite
  of the orbit diffeomorphism $`\Phi` with conjugation pulls $`-2\pi \omega_{FS}` back to the KKS
  form
  ({forward (full := TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm)}`exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`). For $`n = 2` the map sending an orbit
  point to the Plücker point of its plane, read in $`CP^2`, is this composite, and pulls
  $`-2\pi \omega_{FS}` back to the KKS form
  ({forward (full := TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm)}`exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`).

For the orbit of rank-one projectors the Plücker map is the identity and the same normalization
reads $`\sigma = -2\pi \omega_{FS}`
({name}`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`), so both
orbits of $`U(3)` carry $`-2\pi` times the pullback of the positive Fubini–Study form along the
Plücker map.

## Main results

* {forward (full := TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm)}`exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`: the KKS form of the hyperplane orbit is
  $`-2\pi` times the pullback of $`\omega_{FS}` along $`\operatorname{conjugation} \circ \Phi`.
* {forward (full := TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm)}`exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`: the KKS form of the orbit of rank-two
  projectors of $`U(3)` is $`-2\pi` times the pullback of $`\omega_{FS}` along the Plücker map of
  the planes of the orbit.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 1, Section 5
  (the Plücker embedding and the Fubini–Study form of Grassmannians).
* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits of $`U(n)` and the Kirillov–Kostant–Souriau form).
-/

public section

noncomputable section

open Matrix Metric Module TauCeti.Lie
open Euclidean.grassmannian (pluckerPoint
  homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph)
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.L2Operator

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The Kirillov–Kostant–Souriau form as a Plücker pullback -/

section LieGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *The hyperplane orbit of $`U(n + 1)` carries $`-2\pi` times the pullback of $`\omega_{FS}` along
$`\operatorname{conjugation} \circ \Phi`.* Let $`\nu = \mu^\perp([e_0])`, the covector
$`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle` of the coordinate hyperplane
$`e_0^\perp`, read on the Lie algebra of the Lie group $`U(n + 1)`. The diffeomorphism
$`\Phi : [g] \mapsto g \cdot [e_0]` from the homogeneous coadjoint orbit
$`U(n + 1) / U(n + 1)_{\nu}` onto $`CP^n` carries the orbit map
$`[g] \mapsto \operatorname{Ad}^*_g \nu` to the orthogonal moment map
$`\mu^\perp(L) = \langle\Pi_{L^\perp}, \cdot\rangle`, and the composite
$`\operatorname{conjugation} \circ \Phi` pulls $`-2\pi \omega_{FS}` back to the
Kirillov–Kostant–Souriau form of $`\nu`. The composite sends the orbit point of the hyperplane
$`L^\perp` to $`\operatorname{conj}(L)`, the point dual to $`L^\perp`
({name}`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`).
For $`n = 2` it is the Plücker map of the planes of the orbit, by
{forward}`exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm`. -/
theorem exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm :
    ∃ Φ : Diffeomorph
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
            (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap n (basePoint n))))
        𝓘(ℝ, Fin n → ℂ)
        (unitaryGroup (Fin (n + 1)) ℂ ⧸
          (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
            (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap n (basePoint n)))
        (ComplexProjectiveSpace n) ∞,
      (∀ g : unitaryGroup (Fin (n + 1)) ℂ, Φ g = g • basePoint n) ∧
      SmoothForm.mpullback (conjugation n ∘ Φ) (contMDiff_conjugation.comp Φ.contMDiff)
          ((-(2 * Real.pi)) • fubiniStudyForm n) =
        (unitaryGroupOrthogonalMomentMap n (basePoint n)).coadjointOrbitForm ∧
      ∀ y, unitaryGroupOrthogonalMomentMap n (Φ y) =
        (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (unitaryGroup (Fin (n + 1)) ℂ)).orbitMap
            (unitaryGroupOrthogonalMomentMap n (basePoint n)) y := by
  obtain ⟨Φ, hΦ, hσ, hμ⟩ := exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm (n := n)
  refine ⟨Φ, hΦ, ?_, hμ⟩
  rw [SmoothForm.mpullback_comp (⇑Φ) (conjugation n) Φ.contMDiff contMDiff_conjugation,
    LinearMap.comp_apply, map_smul, mpullback_conjugation_fubiniStudyForm, smul_neg, ← neg_smul,
    neg_neg, hσ]

/-- *The orbit of rank-two projectors of $`U(3)` carries
$`\sigma_2 = -2\pi \operatorname{Plücker}^* \omega_{FS}`.* Let $`\nu = \mu^\perp([e_0])`, the
covector $`\langle\operatorname{diag}(0, 1, 1), \cdot\rangle` of the coordinate plane $`e_0^\perp`
of $`\mathbb{C}^3`, read on the Lie algebra of the Lie group $`U(3)`. Through the diffeomorphism
$`\Phi : [g] \mapsto g \cdot [e_0]` from the homogeneous coadjoint orbit $`U(3) / U(3)_{\nu}` onto
$`CP^2`, the orbit map sends a point $`y` to the covector $`\langle\Pi_{P_y}, \cdot\rangle` of the
plane $`P_y = (\Phi(y))^\perp` (
{name}`unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`). The map sending
$`y` to the Plücker point of $`P_y` ({name}`Euclidean.grassmannian.pluckerPoint`), read in $`CP^2`
through homogeneous coordinates, pulls $`-2\pi \omega_{FS}` back to the Kirillov–Kostant–Souriau
form of $`\nu`. It is smooth because it is $`\operatorname{conjugation} \circ \Phi` (in the
namespace Euclidean.grassmannian,
{name}`homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph`). -/
theorem exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm
    (h : 1 + 2 = finrank ℂ (EuclideanSpace ℂ (Fin 3))) :
    ∃ Φ : Diffeomorph
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ))
          ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ))
            (unitaryGroup (Fin (2 + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap 2 (basePoint 2))))
        𝓘(ℝ, Fin 2 → ℂ)
        (unitaryGroup (Fin (2 + 1)) ℂ ⧸
          (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ))
            (unitaryGroup (Fin (2 + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap 2 (basePoint 2)))
        (ComplexProjectiveSpace 2) ∞,
      (∀ g : unitaryGroup (Fin (2 + 1)) ℂ, Φ g = g • basePoint 2) ∧
      SmoothForm.mpullback
          ((fun L ↦ (homeomorphProjectivization 2).symm (pluckerPoint
            (Euclidean.grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian 2 L)))) ∘ Φ)
          ((contMDiff_conjugation.congr
            (homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph h)).comp
              Φ.contMDiff)
          ((-(2 * Real.pi)) • fubiniStudyForm 2) =
        (unitaryGroupOrthogonalMomentMap 2 (basePoint 2)).coadjointOrbitForm ∧
      ∀ y, unitaryGroupOrthogonalMomentMap 2 (Φ y) =
        (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ))
          (unitaryGroup (Fin (2 + 1)) ℂ)).orbitMap
            (unitaryGroupOrthogonalMomentMap 2 (basePoint 2)) y := by
  obtain ⟨Φ, hΦ, hσ, hμ⟩ :=
    exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm (n := 2)
  refine ⟨Φ, hΦ, ?_, hμ⟩
  rw [← hσ]
  exact SmoothForm.mpullback_congr _ _ (funext fun y ↦
    homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph h (Φ y)) _

end LieGroup

end TauCeti.ComplexProjectiveSpace
