/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Shifting
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Smooth
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the sign of the shifting construction for the circle on $`\mathbb{C}^n`

The shifting construction reduces a Hamiltonian $`G`-manifold $`(M, \sigma)` with moment map $`\mu`
at a value $`c` by reducing $`M \times O^-` at zero, where $`O` is the coadjoint orbit of $`c` with
the reversed Kirillov–Kostant–Souriau form and $`\Psi(x, o) = \mu(x) - \iota_O(o)` is the shifted
moment map ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.prod_neg_coadjointOrbitForm`). This
file tests the signs of that construction on the simplest example, where they are visible.

Let the circle $`S^1 = \mathbb{R} / 2\pi\mathbb{Z}`, taken in its multiplicative copy as a Lie
group, act on $`\mathbb{C}^n = \mathbb{R}^n \times \mathbb{R}^n`, with coordinates
$`z_j = q_j + i p_j` and the standard symplectic form $`\omega = \Sigma dq_j \land dp_j`
({name}`TauCeti.stdSymplecticForm`), by $`\theta \bullet z = e^{i\theta} z`
({forward}`TauCeti.Examples.ShiftingCircle.circleRotation`). It acts by linear symplectomorphisms,
so it has the quadratic moment map $`\mu(z)(\xi) = \frac{1}{2} \omega(\xi_V z, z)` of
{name}`TauCeti.SymplecticForm.linearActionMomentMap`, a coadjoint-equivariant moment map
({forward}`TauCeti.Examples.ShiftingCircle.isEquivariantMomentMap_circleMomentMap`). The fundamental
vector field of the angular velocity $`\xi \in \mathbb{R}` is the infinitesimal rotation
$`z \mapsto i \xi z` ({forward}`TauCeti.Examples.ShiftingCircle.fundamentalLinearMap_circle_apply`),
and with the convention $`\iota_{X_H} \omega = dH` this makes

$`\mu(z) = -\frac{1}{2} |z|^2`

in the coordinate $`\xi` of the Lie algebra
({forward}`TauCeti.Examples.ShiftingCircle.circleMomentMap_eq_smul`).

The circle is commutative, so the coadjoint orbit $`O` of every value $`c` is the point $`c` and the
shifted moment map is $`\Psi = \mu - c`. At $`c = -\frac{1}{2}`:

* *The shifted level is the unit sphere.* The zero level $`\Psi^{-1}(0)` of $`M \times O^-` is the
  unit sphere $`S^{2n-1}` of $`\mathbb{C}^n`, times the point $`O`
  ({module}`TauCeti.Examples.Geometry.Symplectic.ShiftingCircle`'s
  {forward (full := TauCeti.Examples.ShiftingCircle.mem_levelSubMulAction_prod_neg_coadjointOrbitForm_iff_mem_sphere)}`mem_levelSubMulAction_prod_neg_coadjointOrbitForm_iff_mem_sphere`).
* *The other sign reduces at the wrong orbit.* On $`M \times O` with the unreversed form
  $`\omega + \omega_{KKS}`, the moment map is $`\mu + \iota_O`
  ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.prod_coadjointOrbitForm`), whose zero level
  is $`\mu^{-1}(-c) \times O = \mu^{-1}(\frac{1}{2}) \times O`. Since $`\mu \le 0`, this level is
  empty
  ({forward}`TauCeti.Examples.ShiftingCircle.notMem_levelSubMulAction_prod_coadjointOrbitForm`):
  reducing $`M \times O` at zero reduces $`M` at the orbit of $`-c`, not of $`c`.

## References

* E. Meinrenken, _Symplectic geometry_, lecture notes, University of Toronto, 2000,
  Proposition 8.6 (the shifting trick).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 23.1 and 24.4 (the circle action on $`\mathbb{C}^n` and the shifting
  trick).
-/

public section

noncomputable section

open Real Module
open scoped Manifold ContDiff

namespace TauCeti.Examples.ShiftingCircle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Lie.isClosed_stabilizer_coadjointRepresentation

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

variable {ι : Type*} [Fintype ι]

/-! ### The circle action -/

/-- The rotation $`z \mapsto e^{i\theta} z` of
$`\mathbb{C}^{\iota} = \mathbb{R}^{\iota} \times \mathbb{R}^{\iota}` by an element {lean}`θ` of the
multiplicative circle $`\mathbb{R} / 2\pi\mathbb{Z}`. It is the rotation torus
{name}`TauCeti.torusRotation`, which turns every coordinate by $`e^{-i\theta_j}`, at the constant
angle $`-\theta`. -/
def circleRotation (θ : Multiplicative (AddCircle (2 * π))) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  torusRotation fun _ : ι ↦ -θ.toAdd

/-- The rotation by {lean}`θ` is the rotation torus at the constant angle $`-\theta`. -/
theorem circleRotation_eq_torusRotation (θ : Multiplicative (AddCircle (2 * π))) :
    circleRotation (ι := ι) θ = torusRotation fun _ ↦ -θ.toAdd :=
  (rfl)

/-- On a real representative {lean}`t` of the angle, {name}`circleRotation` is the weight-model
rotation by {lean}`t` in every coordinate. -/
theorem circleRotation_ofAdd_coe (t : ℝ) :
    circleRotation (ι := ι) (.ofAdd (t : AddCircle (2 * π))) = weightRotation fun _ ↦ t := by
  rw [circleRotation, toAdd_ofAdd, ← AddCircle.coe_neg, torusRotation_coe]
  congr 1
  ext
  simp

/-- The identity of the circle acts by the identity. -/
theorem circleRotation_one : circleRotation (ι := ι) 1 = ContinuousLinearMap.id ℝ _ := by
  rw [circleRotation, toAdd_one, neg_zero]
  exact torusRotation_zero

/-- Rotations compose by adding angles. -/
theorem circleRotation_mul (θ θ' : Multiplicative (AddCircle (2 * π))) :
    circleRotation (ι := ι) (θ * θ') = (circleRotation θ).comp (circleRotation θ') := by
  rw [circleRotation, circleRotation, circleRotation, ← torusRotation_add, toAdd_mul, neg_add]
  -- The constant family of a sum of angles is the sum of the constant families (`Pi.add_def`).
  rfl

/-- The circle acts on $`\mathbb{C}^{\iota}` by $`\theta \bullet z = e^{i\theta} z`. -/
local instance circleSMul : SMul (Multiplicative (AddCircle (2 * π)))
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  ⟨fun θ z ↦ circleRotation θ z⟩

/-- The action of the circle on $`\mathbb{C}^{\iota}` is the rotation {name}`circleRotation`. -/
theorem smul_eq_circleRotation (θ : Multiplicative (AddCircle (2 * π)))
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : θ • z = circleRotation θ z :=
  (rfl)

/-- The rotations $`z \mapsto e^{i\theta} z` form a linear action of the circle on
$`\mathbb{C}^{\iota}`. -/
local instance circleDistribMulAction : DistribMulAction (Multiplicative (AddCircle (2 * π)))
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  one_smul z := by rw [smul_eq_circleRotation, circleRotation_one, ContinuousLinearMap.id_apply]
  mul_smul θ θ' z := by
    simp only [smul_eq_circleRotation, circleRotation_mul, ContinuousLinearMap.comp_apply]
  smul_zero θ := by rw [smul_eq_circleRotation, map_zero]
  smul_add θ u w := by simp only [smul_eq_circleRotation, map_add]

/-- The circle acts by real-linear maps. -/
local instance circleSMulCommClass : SMulCommClass (Multiplicative (AddCircle (2 * π))) ℝ
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  ⟨fun θ r z ↦ by simp only [smul_eq_circleRotation, map_smul]⟩

/-- The circle is commutative, so its coadjoint action is trivial. -/
local instance circleIsMulCommutative : IsMulCommutative (Multiplicative (AddCircle (2 * π))) :=
  ⟨⟨mul_comm⟩⟩

/-- The rotation $`(\theta, z) \mapsto e^{i\theta} z` is jointly smooth. -/
local instance circleContMDiffSMul :
    ContMDiffSMul 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞
      (Multiplicative (AddCircle (2 * π))) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  contMDiff_smul := by
    have hangle : ContMDiff 𝓘(ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞
        fun θ : Multiplicative (AddCircle (2 * π)) ↦ fun _ : ι ↦ -θ.toAdd :=
      contMDiff_pi_iff.2 fun _ ↦ Multiplicative.contMDiff_toAdd.neg
    exact contMDiff_torusRotation.comp ((hangle.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The circle acts by linear symplectomorphisms of the standard symplectic form. -/
theorem stdSymplecticForm_smul (θ : Multiplicative (AddCircle (2 * π)))
    (u w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm (θ • u) (θ • w) = stdSymplecticForm u w :=
  stdSymplecticForm_torusRotation _ u w

/-! ### The fundamental vector fields and the moment map

The Lie algebra of the circle is its tangent line $`\mathbb{R}` at the identity, read in the charts
of $`\mathbb{R} / 2\pi\mathbb{Z}`: its elements are angular velocities. -/

/-- The coordinate $`\xi \mapsto \xi` of the Lie algebra of the circle, the tangent line
$`\mathbb{R}` at the identity, whose elements are angular velocities. -/
def angularVelocity : Dual ℝ (GroupLieAlgebra 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))) :=
  LinearMap.id

theorem angularVelocity_apply (ξ : GroupLieAlgebra 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))) :
    angularVelocity ξ = ξ :=
  (rfl)

/-- A multiple $`a \cdot \xi` of the coordinate of the Lie algebra determines {lean}`a`. -/
theorem smul_angularVelocity_inj {a b : ℝ} :
    a • angularVelocity = b • angularVelocity ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  -- Evaluate at the angular velocity `1`, an element of the Lie algebra `ℝ` of the circle.
  have h1 : a * 1 = b * 1 := LinearMap.congr_fun h (1 : ℝ)
  simpa using h1

/-- *The fundamental vector fields of the circle are infinitesimal rotations.* The angular velocity
{lean}`ξ` acts on $`\mathbb{C}^{\iota}` by $`z \mapsto i \xi z`, that is
$`(q, p) \mapsto (-\xi p, \xi q)`. -/
theorem fundamentalLinearMap_circle_apply
    (ξ : GroupLieAlgebra 𝓘(ℝ) (Multiplicative (AddCircle (2 * π))))
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    fundamentalLinearMap 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))
        (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ξ z =
      weightGenerator (fun _ ↦ angularVelocity ξ) z := by
  rw [fundamentalLinearMap_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  have hrot : MDifferentiableAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (fun φ : ι → AddCircle (2 * π) ↦ torusRotation φ z) 0 :=
    ((contMDiff_torusRotation.comp (contMDiff_id.prodMk contMDiff_const) : ContMDiff _ _ ∞ _)
      0).mdifferentiableAt (by simp)
  -- The multiplicative copy of the circle carries the charts of the circle, so the diagonal
  -- `θ ↦ (θ, …, θ)` into the torus, forgetting the type tag, has the diagonal as derivative.
  have hdiag : HasMFDerivAt 𝓘(ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (fun θ : Multiplicative (AddCircle (2 * π)) ↦ fun _ : ι ↦ θ.toAdd) 1
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_pi fun _ ↦ hasMFDerivAt_id (I := 𝓘(ℝ)) (1 : Multiplicative (AddCircle (2 * π)))
  have hinv : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun θ : Multiplicative (AddCircle (2 * π)) ↦ θ⁻¹) 1 :=
    (contMDiff_inv 𝓘(ℝ) 1).mdifferentiableAt one_ne_zero
  -- The orbit map is the rotation torus at the diagonal of the inverse angle.
  have hF : (fun θ : Multiplicative (AddCircle (2 * π)) ↦ θ • z) =
      (fun φ ↦ torusRotation φ z) ∘ (fun θ ↦ fun _ : ι ↦ θ.toAdd) ∘ fun θ ↦ θ⁻¹ := by
    funext θ
    rw [smul_eq_circleRotation, circleRotation, Function.comp_apply, Function.comp_apply, toAdd_inv]
  refine (congrArg (fun F : Multiplicative (AddCircle (2 * π)) →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) F 1 ξ :
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) hF).trans ?_
  rw [mfderiv_comp_apply_of_eq 1 hrot (.comp_of_eq 1 hdiag.mdifferentiableAt hinv inv_one)
      (funext fun _ ↦ by simp) ξ,
    mfderiv_comp_apply_of_eq 1 hdiag.mdifferentiableAt hinv inv_one ξ,
    GroupLieAlgebra.mfderiv_inv_one_apply, hdiag.mfderiv]
  -- The diagonal derivative sends `-ξ` to the constant family `-ξ`, by definition.
  refine (mfderiv_torusRotation_zero z fun _ ↦ -ξ).trans ?_
  rw [angularVelocity_apply]
  congr 2
  funext
  exact neg_neg ξ

/-- The *moment map of the circle action* on $`\mathbb{C}^{\iota}`: the quadratic moment map
$`\mu(z)(\xi) = \frac{1}{2} \omega(\xi_V z, z)` of the linear symplectic action. -/
abbrev circleMomentMap (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Dual ℝ (GroupLieAlgebra 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))) :=
  SymplecticForm.linearActionMomentMap 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))
    stdSymplecticForm z

/-- The moment map of the circle action is a coadjoint-equivariant group-level moment map of the
standard symplectic form. -/
theorem isEquivariantMomentMap_circleMomentMap :
    (stdSymplecticForm (V := EuclideanSpace ℝ ι)).constSmooth.IsEquivariantMomentMap
      (circleMomentMap (ι := ι)) :=
  SymplecticForm.isEquivariantMomentMap_linearActionMomentMap _ stdSymplecticForm_smul

/-- *The circle on $`\mathbb{C}^n` has moment map $`\mu(z) = -\frac{1}{2} |z|^2`*, with
$`|z|^2 = \|q\|^2 + \|p\|^2`, in the coordinate $`\xi` of the Lie algebra. -/
theorem circleMomentMap_eq_smul (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    circleMomentMap z = (-((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)) • angularVelocity := by
  refine LinearMap.ext fun ξ ↦ ?_
  have hgen : weightGenerator (fun _ ↦ angularVelocity ξ) z =
      ((-angularVelocity ξ) • z.2, angularVelocity ξ • z.1) := by
    ext j <;> simp
  rw [circleMomentMap, SymplecticForm.linearActionMomentMap_apply,
    fundamentalLinearMap_circle_apply, hgen, stdSymplecticForm_apply, LinearMap.smul_apply,
    inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [conj_trivial, smul_eq_mul]
  ring

/-! ### The shifted levels at $`c = -\frac{1}{2}` -/

/-- The value $`c = -\frac{1}{2}` of the moment map. -/
abbrev c₀ : Dual ℝ (GroupLieAlgebra 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))) :=
  (-(1 / 2 : ℝ)) • angularVelocity

/-- The coadjoint orbit `O` of `c` is a point, since the circle is commutative. -/
example : Subsingleton (Multiplicative (AddCircle (2 * π)) ⧸
    (Lie.coadjointRepresentation ℝ 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))).stabilizer c₀) :=
  inferInstance

open SmoothTwoForm.IsEquivariantMomentMap

/-- *The shifted level is the unit sphere.* At $`c = -\frac{1}{2}`, the zero level of the shifted
moment map $`\Psi = \mu - \iota_O` on $`\mathbb{C}^n \times O^-`, where the coadjoint orbit $`O` of
$`c` is a point, consists of the pairs whose first component lies on the unit sphere of
$`\mathbb{C}^n`. -/
theorem mem_levelSubMulAction_prod_neg_coadjointOrbitForm_iff_mem_sphere
    {p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      Multiplicative (AddCircle (2 * π)) ⧸
        (Lie.coadjointRepresentation ℝ 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))).stabilizer
          c₀} :
    p ∈ (isEquivariantMomentMap_circleMomentMap.prod_neg_coadjointOrbitForm c₀).levelSubMulAction
        0 ↔
      (complexEuclideanEquivRealProd ι).symm p.1 ∈ Metric.sphere 0 1 := by
  rw [mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall
      isEquivariantMomentMap_circleMomentMap fun g ↦ Representation.isTrivial_apply _ g _,
    circleMomentMap_eq_smul, mem_sphere_zero_iff_norm,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    norm_complexEuclideanEquivRealProd_symm_sq]
  rw [smul_angularVelocity_inj]
  constructor <;> intro h <;> linarith

/-- *The moment map of the opposite sign has empty zero level.* On $`\mathbb{C}^n \times O` with the
unreversed form $`\omega + \omega_{KKS}`, the zero level of $`\mu + \iota_O` is
$`\mu^{-1}(-c) \times O = \mu^{-1}(\frac{1}{2}) \times O`, which is empty since
$`\mu = -\frac{1}{2} |z|^2 \le 0`. -/
theorem notMem_levelSubMulAction_prod_coadjointOrbitForm
    (p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      Multiplicative (AddCircle (2 * π)) ⧸
        (Lie.coadjointRepresentation ℝ 𝓘(ℝ) (Multiplicative (AddCircle (2 * π)))).stabilizer
          c₀) :
    p ∉
      (isEquivariantMomentMap_circleMomentMap.prod_coadjointOrbitForm c₀).levelSubMulAction 0 := by
  rw [mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall
      isEquivariantMomentMap_circleMomentMap fun g ↦ Representation.isTrivial_apply _ g _,
    circleMomentMap_eq_smul]
  intro h
  have h' := smul_angularVelocity_inj.1 (h.trans (neg_smul _ _).symm)
  nlinarith [sq_nonneg ‖p.1.1‖, sq_nonneg ‖p.1.2‖]

end TauCeti.Examples.ShiftingCircle
