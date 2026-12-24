/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Coadjoint.Grassmannian
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperplanes of $`\mathbb{C}^{n+1}` as a coadjoint orbit of $`U(n + 1)`

Identify $`\mathfrak{u}(n + 1)^*` with the Hermitian matrices by the trace pairing
$`\langle H, X\rangle = -i tr(H X)` ({name}`TauCeti.unitaryTracePairing`). The coadjoint orbit of
rank-$`n` projectors, through $`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle`, consists
of the covectors $`\langle\Pi_W, \cdot\rangle` of the hyperplanes $`W` of $`\mathbb{C}^{n+1}`. For
$`n = 2` these are the planes of $`\mathbb{C}^3`, the orbit of rank-two projectors of $`U(3)`. This
file identifies this orbit, with its Kirillov–Kostant–Souriau form, with complex projective space
$`\mathbb{CP}^n` carrying the form $`+2\pi \omega_{FS}`, through the passage from a line $`L` to the
hyperplane $`L^\perp`.

The covector $`\langle1, \cdot\rangle = \langle\operatorname{diag}(1, \ldots, 1), \cdot\rangle` is
fixed by the coadjoint action
({name}`TauCeti.unitaryCoadjointRepresentation_unitaryTorusDualInclusion_one`), and
$`\Pi_{L^\perp} = 1 - \Pi_L`. So the *orthogonal moment map*

$`\mu^\perp(L) = \langle1, \cdot\rangle - \mu(L) = \langle\Pi_{L^\perp}, \cdot\rangle`

({forward}`TauCeti.ComplexProjectiveSpace.unitaryOrthogonalMomentMap`), where
$`\mu(L) = \langle\Pi_L, \cdot\rangle` is the moment map of the unitary action on $`\mathbb{CP}^n`
for $`-2\pi \omega_{FS}` ({name}`TauCeti.ComplexProjectiveSpace.unitaryMomentMap`), is again
coadjoint equivariant and injective.

* *The orbit.* $`\mu^\perp` sends the base point $`[e_0]` to
  $`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle`
  ({forward}`TauCeti.ComplexProjectiveSpace.unitaryOrthogonalMomentMap_basePoint`), and its image is
  the coadjoint orbit of that covector
  ({forward}`TauCeti.ComplexProjectiveSpace.range_unitaryOrthogonalMomentMap`). The coadjoint
  stabilizer of $`\mu^\perp(L)` is the stabilizer of $`L`.
* *The Grassmannian.* A line $`L` is a point $`\Pi_L` of the Grassmannian $`G(\mathbb{C}^{n+1}, 1)`
  in projection form, and this identifies $`\mathbb{CP}^n` with $`G(\mathbb{C}^{n+1}, 1)`
  ({name}`TauCeti.ComplexProjectiveSpace.homeomorphGrassmannian`), unitarily equivariantly.
  Composing with the passage $`P \mapsto 1 - P` to orthogonal complements
  ({name}`Euclidean.grassmannianOrthogonalHomeomorph`) identifies $`\mathbb{CP}^n` with the
  Grassmannian $`G(\mathbb{C}^{n+1}, n)` of hyperplanes, and under this identification $`\mu^\perp`
  is the inclusion moment map $`W \mapsto \langle\Pi_W, \cdot\rangle` of the orbit of rank-$`n`
  projectors ({name}`Euclidean.grassmannian.unitaryCovector`):
  $`\mu^\perp(L) = \langle\Pi_{L^\perp}, \cdot\rangle`
  ({forward (full := TauCeti.ComplexProjectiveSpace.unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian)}`unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`).
* *The symplectic form.* Since $`\mu` is a moment map for $`-2\pi \omega_{FS}`, its negative shifted
  by the invariant covector $`\langle1, \cdot\rangle` is a moment map for $`+2\pi \omega_{FS}`. Read
  on the Lie algebra of the Lie group $`U(n + 1)`
  ({forward}`TauCeti.ComplexProjectiveSpace.unitaryGroupOrthogonalMomentMap`), it is a
  coadjoint-equivariant moment map
  ({forward}`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap`).
  By the general theorem on homogeneous Hamiltonian spaces with injective moment map
  ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`), the map
  $`[g] \mapsto g \cdot [e_0]` is a diffeomorphism from the homogeneous coadjoint orbit through
  $`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle` onto $`\mathbb{CP}^n` which pulls
  $`+2\pi \omega_{FS}` back to the Kirillov–Kostant–Souriau form
  ({forward (full := TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm)}`exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`).

The sign is opposite to that of the line orbit through
$`\langle\operatorname{diag}(1, 0, \ldots, 0), \cdot\rangle`, which is $`\mathbb{CP}^n` with
$`-2\pi \omega_{FS}`
({name}`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`): the two
covectors differ by the invariant $`\langle1, \cdot\rangle` and a sign.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.range_unitaryOrthogonalMomentMap`: the image of
  $`\mu^\perp` is the coadjoint orbit of
  $`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle`.
* {forward (full := TauCeti.ComplexProjectiveSpace.unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian)}`unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`:
  $`\mu^\perp(L)` is the covector of the hyperplane $`L^\perp`.
* {forward}`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap`:
  $`\mu^\perp` is a coadjoint-equivariant moment map of the Lie group $`U(n + 1)` for
  $`+2\pi \omega_{FS}`.
* {forward (full := TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm)}`exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm`:
  $`\mathbb{CP}^n` with $`+2\pi \omega_{FS}` is the coadjoint orbit through
  $`\operatorname{diag}(0, 1, \ldots, 1)` with its KKS form.

The two declarations named without a namespace are in {name}`TauCeti.ComplexProjectiveSpace`.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits of $`U(n)` and the Kirillov–Kostant–Souriau form).
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513 (the projector as the moment map on coadjoint orbits of $`U(n)`).
-/

public section

noncomputable section

open Function Matrix Module Set TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The orthogonal moment map -/

variable (n) in
/-- The *orthogonal moment map* on $`\mathbb{CP}^n`: the line $`L` goes to
$`\langle1, \cdot\rangle - \langle\Pi_L, \cdot\rangle` on $`\mathfrak{u}(n + 1)`. It is the covector
$`\langle\Pi_{L^\perp}, \cdot\rangle = -i \operatorname{tr}(\Pi_{L^\perp} \cdot)` of the orthogonal
hyperplane $`L^\perp`, by
{forward}`unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`. -/
def unitaryOrthogonalMomentMap (x : ComplexProjectiveSpace n) :
    Dual ℝ (unitaryLieAlgebra (Fin (n + 1))) :=
  unitaryTorusDualInclusion (Fin (n + 1)) 1 - unitaryMomentMap n x

theorem unitaryOrthogonalMomentMap_def (x : ComplexProjectiveSpace n) :
    unitaryOrthogonalMomentMap n x =
      unitaryTorusDualInclusion (Fin (n + 1)) 1 - unitaryMomentMap n x :=
  (rfl)

/-- *The orthogonal moment map is coadjoint equivariant*:
$`\mu^\perp(A \cdot L) = \operatorname{Ad}^*_A \mu^\perp(L)`, since $`\langle1, \cdot\rangle` is
fixed by the coadjoint action. -/
theorem unitaryOrthogonalMomentMap_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : ComplexProjectiveSpace n) :
    unitaryOrthogonalMomentMap n (A • x) =
      unitaryCoadjointRepresentation (Fin (n + 1)) A (unitaryOrthogonalMomentMap n x) := by
  rw [unitaryOrthogonalMomentMap_def, unitaryOrthogonalMomentMap_def, map_sub,
    unitaryCoadjointRepresentation_unitaryTorusDualInclusion_one, unitaryMomentMap_smul]

/-- *The orthogonal moment map is injective*, since the moment map $`\mu` is. -/
theorem unitaryOrthogonalMomentMap_injective : Injective (unitaryOrthogonalMomentMap n) :=
  fun _ _ h ↦ unitaryMomentMap_injective (sub_right_injective h)

/-- Two lines have the same orthogonal moment covector exactly when they are equal. -/
@[simp]
theorem unitaryOrthogonalMomentMap_inj {x y : ComplexProjectiveSpace n} :
    unitaryOrthogonalMomentMap n x = unitaryOrthogonalMomentMap n y ↔ x = y :=
  unitaryOrthogonalMomentMap_injective.eq_iff

variable (n) in
/-- The orthogonal moment map sends the base point $`[e_0]` to
$`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle`, the covector of the coordinate
hyperplane $`e_0^\perp`. -/
@[simp]
theorem unitaryOrthogonalMomentMap_basePoint :
    unitaryOrthogonalMomentMap n (basePoint n) =
      unitaryTorusDualInclusion (Fin (n + 1)) (1 - Pi.single 0 1) := by
  rw [unitaryOrthogonalMomentMap_def, unitaryMomentMap_basePoint, map_sub]

/-- *The hyperplane orbit*: the image of the orthogonal moment map is the orbit of
$`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle` under the coadjoint representation of
$`U(n + 1)`. With {name}`TauCeti.ComplexProjectiveSpace.unitaryOrthogonalMomentMap_injective`,
$`\mu^\perp` is a bijection of $`\mathbb{CP}^n` onto this orbit. -/
theorem range_unitaryOrthogonalMomentMap :
    range (unitaryOrthogonalMomentMap n) =
      range fun A : unitaryGroup (Fin (n + 1)) ℂ ↦ unitaryCoadjointRepresentation (Fin (n + 1)) A
        (unitaryTorusDualInclusion (Fin (n + 1)) (1 - Pi.single 0 1)) := by
  ext ν
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨A, rfl⟩ := MulAction.exists_smul_eq (unitaryGroup (Fin (n + 1)) ℂ) (basePoint n) x
    exact ⟨A, by rw [unitaryOrthogonalMomentMap_smul, unitaryOrthogonalMomentMap_basePoint]⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A • basePoint n, by
      rw [unitaryOrthogonalMomentMap_smul, unitaryOrthogonalMomentMap_basePoint]⟩

/-- *The coadjoint stabilizer of $`\mu^\perp(L)` is the stabilizer of $`L`*, since $`\mu^\perp` is
injective and equivariant. -/
theorem stabilizer_unitaryCoadjointRepresentation_unitaryOrthogonalMomentMap
    (x : ComplexProjectiveSpace n) :
    (unitaryCoadjointRepresentation (Fin (n + 1))).stabilizer (unitaryOrthogonalMomentMap n x) =
      MulAction.stabilizer (unitaryGroup (Fin (n + 1)) ℂ) x := by
  ext A
  rw [Representation.mem_stabilizer, MulAction.mem_stabilizer_iff,
    ← unitaryOrthogonalMomentMap_smul, unitaryOrthogonalMomentMap_inj]

/-! ### Lines and hyperplanes as points of Grassmannians -/

/-- *The moment map is the inclusion moment map of the line orbit*: the moment covector
$`\mu(L) = \langle\Pi_L, \cdot\rangle` of a line is the covector of the point $`\Pi_L` of
$`G(\mathbb{C}^{n+1}, 1)`. -/
@[simp]
theorem unitaryCovector_homeomorphGrassmannian (x : ComplexProjectiveSpace n) :
    Euclidean.grassmannian.unitaryCovector (homeomorphGrassmannian n x) = unitaryMomentMap n x := by
  rw [Euclidean.grassmannian.unitaryCovector_def, unitaryMomentMap_def]
  congr 1
  exact Subtype.ext <| by simp only [coe_homeomorphGrassmannian, StarAlgEquiv.symm_apply_apply]

/-- *The orthogonal moment covector of $`L` is the covector of the hyperplane $`L^\perp`*: passing
from the point $`\Pi_L` of $`G(\mathbb{C}^{n+1}, 1)` to the orthogonal complement
$`\Pi_{L^\perp} = 1 - \Pi_L` in $`G(\mathbb{C}^{n+1}, n)`, the inclusion moment map of the orbit of
rank-{lean}`n` projectors gives $`\langle\Pi_{L^\perp}, \cdot\rangle = \mu^\perp(L)`. So
$`L \mapsto L^\perp`, a homeomorphism $`\mathbb{CP}^n \simeq_t G(\mathbb{C}^{n+1}, n)`, intertwines
$`\mu^\perp` with the inclusion moment map of the Grassmannian of hyperplanes. -/
theorem unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian
    (h : 1 + n = finrank ℂ (EuclideanSpace ℂ (Fin (n + 1)))) (x : ComplexProjectiveSpace n) :
    Euclidean.grassmannian.unitaryCovector
        (Euclidean.grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian n x)) =
      unitaryOrthogonalMomentMap n x := by
  rw [Euclidean.grassmannian.unitaryCovector_grassmannianOrthogonalHomeomorph,
    unitaryCovector_homeomorphGrassmannian, unitaryOrthogonalMomentMap_def]

/-- *The torus moment map of a line is its projector diagonal*: restricted to the Lie algebra of the
diagonal torus, $`\mu(L) = \langle\Pi_L, \cdot\rangle` is the diagonal of $`\Pi_L`, the projector
diagonal of the line $`L` read in Euclidean space. -/
@[simp]
theorem unitaryTorusRestriction_unitaryMomentMap (x : ComplexProjectiveSpace n) :
    unitaryTorusRestriction (Fin (n + 1)) (unitaryMomentMap n x) =
      (homeomorphFiniteGrassmannian n x).toEuclidean.projectorDiagonal := by
  rw [← unitaryCovector_homeomorphGrassmannian,
    Euclidean.grassmannian.unitaryTorusRestriction_unitaryCovector, range_homeomorphGrassmannian]

/-- *The torus moment map of a hyperplane is its projector diagonal*: restricted to the Lie algebra
of the diagonal torus, $`\mu^\perp(L) = \langle\Pi_{L^\perp}, \cdot\rangle` is the diagonal of
$`\Pi_{L^\perp}`, the projector diagonal of the hyperplane $`L^\perp`. -/
@[simp]
theorem unitaryTorusRestriction_unitaryOrthogonalMomentMap (x : ComplexProjectiveSpace n) :
    unitaryTorusRestriction (Fin (n + 1)) (unitaryOrthogonalMomentMap n x) =
      (homeomorphFiniteGrassmannian n x).toEuclideanᗮ.projectorDiagonal := by
  rw [unitaryOrthogonalMomentMap_def, map_sub, unitaryTorusRestriction_unitaryTorusDualInclusion,
    unitaryTorusRestriction_unitaryMomentMap, Submodule.projectorDiagonal_orthogonal]

/-! ### The action of the Lie group $`U(n + 1)` -/

section LieGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

variable (n) in
/-- *The orthogonal moment map of the Lie group $`U(n + 1)` on $`\mathbb{CP}^n`*: the orthogonal
moment map $`\mu^\perp(L) = \langle\Pi_{L^\perp}, \cdot\rangle`
({name}`TauCeti.ComplexProjectiveSpace.unitaryOrthogonalMomentMap`), read on the Lie algebra of the
Lie group $`U(n + 1)` through its identification {name}`TauCeti.unitaryLieAlgebraEquiv` with the
skew-Hermitian matrices. It is a coadjoint-equivariant moment map of the action
$`A \cdot [y] = [A y]` for $`+2\pi \omega_{FS}`
({forward}`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap`).
-/
def unitaryGroupOrthogonalMomentMap (x : ComplexProjectiveSpace n) :
    Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (unitaryGroup (Fin (n + 1)) ℂ)) :=
  (unitaryOrthogonalMomentMap n x).comp
    (LinearMap.ofClass (unitaryLieAlgebraEquiv (Fin (n + 1))))

/-- The orthogonal moment map of the Lie group $`U(n + 1)` pairs {lean}`ξ` with $`L` as the
orthogonal moment map pairs the skew-Hermitian matrix of {lean}`ξ` with $`L`. -/
@[simp]
theorem unitaryGroupOrthogonalMomentMap_apply (x : ComplexProjectiveSpace n)
    (ξ : GroupLieAlgebra (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (unitaryGroup (Fin (n + 1)) ℂ)) :
    unitaryGroupOrthogonalMomentMap n x ξ =
      unitaryOrthogonalMomentMap n x (unitaryLieAlgebraEquiv (Fin (n + 1)) ξ) :=
  (rfl)

/-- *The orthogonal moment map of the Lie group $`U(n + 1)` on $`\mathbb{CP}^n` is injective*. -/
theorem unitaryGroupOrthogonalMomentMap_injective :
    Injective (unitaryGroupOrthogonalMomentMap n) := fun x y h ↦
  unitaryOrthogonalMomentMap_injective <| LinearMap.ext fun X ↦ by
    simpa using LinearMap.congr_fun h ((unitaryLieAlgebraEquiv (Fin (n + 1))).symm X)

/-- *The group-level orthogonal moment map of $`U(n + 1)` on $`\mathbb{CP}^n`.* The orthogonal
moment map $`\mu^\perp = \langle1, \cdot\rangle - \mu`, read on the Lie algebra of the Lie group
$`U(n + 1)`, is a coadjoint-equivariant moment map of the action $`A \cdot [y] = [A y]` for the
symplectic form $`+2\pi \omega_{FS}`: the negative of the moment map $`\mu` for
$`-2\pi \omega_{FS}`, shifted by the coadjoint-invariant covector $`\langle1, \cdot\rangle`. -/
theorem isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap :
    ((2 * Real.pi) • fubiniStudyForm n).IsEquivariantMomentMap
      (unitaryGroupOrthogonalMomentMap n) := by
  -- The covector `⟨1, ·⟩`, read on the Lie algebra of the Lie group, is coadjoint invariant.
  have hν (g : unitaryGroup (Fin (n + 1)) ℂ) :=
    mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff (s := 1) (U := g) |>.2
      (by simp)
  convert (isEquivariantMomentMap_unitaryGroupMomentMap (n := n)).neg.add_const hν using 1
  · module
  · ext x ξ
    simp [unitaryOrthogonalMomentMap_def, neg_add_eq_sub]

/-- *The hyperplane orbit of $`U(n + 1)` is $`\mathbb{CP}^n` with $`+2\pi \omega_{FS}`, as a
symplectic manifold.* Let $`\nu = \mu^\perp([e_0])`, the covector
$`\langle\operatorname{diag}(0, 1, \ldots, 1), \cdot\rangle` of the coordinate hyperplane
$`e_0^\perp`, read on the Lie algebra of the Lie group $`U(n + 1)`. The map
$`[g] \mapsto g \cdot [e_0]` is a diffeomorphism from the homogeneous coadjoint orbit
$`U(n + 1) / U(n + 1)_{\nu}` onto $`\mathbb{CP}^n`, which pulls $`+2\pi \omega_{FS}` back to the
Kirillov–Kostant–Souriau form of $`\nu` and carries the orbit map
$`[g] \mapsto \operatorname{Ad}^*_g \nu` to the orthogonal moment map $`\mu^\perp`. For $`n = 2`
this is the orbit of rank-two projectors of $`U(3)`, the Grassmannian of planes of $`\mathbb{C}^3`.
-/
theorem exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm :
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
      SmoothForm.mpullback Φ Φ.contMDiff ((2 * Real.pi) • fubiniStudyForm n) =
        (unitaryGroupOrthogonalMomentMap n (basePoint n)).coadjointOrbitForm ∧
      ∀ y, unitaryGroupOrthogonalMomentMap n (Φ y) =
        (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (unitaryGroup (Fin (n + 1)) ℂ)).orbitMap
            (unitaryGroupOrthogonalMomentMap n (basePoint n)) y :=
  ⟨isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap.coadjointOrbitDiffeomorph
      unitaryGroupOrthogonalMomentMap_injective (basePoint n)
      (orbitTangent_fundamental_unitaryGroup _),
    isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap.coadjointOrbitDiffeomorph_mk _ _ _,
    SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm
      isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap _ _ _,
    isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap.apply_coadjointOrbitDiffeomorph _ _ _⟩

end LieGroup

end ComplexProjectiveSpace

end TauCeti
