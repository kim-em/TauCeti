/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.WeightedCircle.Slice.Basic
public import TauCeti.Geometry.Toric.WeightedCircle.Sphere
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Hopf
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Magnetic.Hopf
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Area
import scripts.DocRoles

set_option doc.verso true

/-!
# The weighted ellipsoid quotient with weights one is Hopf reduction

For coprime positive weights $`a, b` and $`\varepsilon > 0`, the circle acts on the ellipsoid
$`E : a |z_1|^2 + b |z_2|^2 = 2 \varepsilon` of $`\mathbb{C}^2` by the weighted rotations
$`(z_1, z_2) \mapsto (u^a z_1, u^b z_2)`, and the orbit space $`E / S^1` has two slice charts, over
$`z_1 \ne 0` and over $`z_2 \ne 0` ({module}`TauCeti.Geometry.Toric.WeightedCircle.Slice.Basic`),
with residual groups $`\mathbb{Z} / a` and $`\mathbb{Z} / b`, on which the standard symplectic form
$`dx_1 \land dy_1 + dx_2 \land dy_2` restricts to the area form. This file compares the case
$`a = b = 1` with Hopf reduction ({module}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Hopf`).
For weights one, $`E` is the round sphere $`\|z\|^2 / 2 = \varepsilon`, the weighted rotation is the
diagonal action $`z \mapsto u z`, and the rescaling $`z \mapsto z / \sqrt{2 \varepsilon}` of $`E`
onto the unit sphere $`S^3` ({name}`TauCeti.Toric.weightedEllipsoidSphereDiffeomorph`) followed by
the Hopf map $`h : S^3 \to S^2` is the Hopf reduction of the level $`\varepsilon`.

* *The orbit space.* The fibres of $`z \mapsto h(z / \sqrt{2 \varepsilon})` on $`E` are the circle
  orbits ({forward}`TauCeti.Toric.weightedEllipsoidHopf_eq_weightedEllipsoidHopf_iff`), so it
  induces a homeomorphism $`E / S^1 \simeq S^2`
  ({forward}`TauCeti.Toric.weightedEllipsoidHopfHomeomorph`).
* *The reduced form.* This map pulls $`\varepsilon / 2` times the area form $`\sigma` of $`S^2` back
  to the restriction of $`dx_1 \land dy_1 + dx_2 \land dy_2` to $`E`
  ({forward}`TauCeti.Toric.mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph`), and
  $`(\varepsilon / 2) \sigma` is the only form on $`S^2` with this property
  ({forward}`TauCeti.Toric.mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq_iff`). So
  the reduced form of the weighted oscillator with weights one at the level $`\varepsilon` is the
  reduced form of Hopf reduction at $`c = \varepsilon`, the reduced space has area
  $`2 \pi \varepsilon`
  ({forward (full := TauCeti.Toric.liouvilleMeasure_univ_of_mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq)}`liouvilleMeasure_univ_of_mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq`),
  and, in the curvature convention of the Hopf connection $`A = 2 \lambda|_{S^3}`, which takes the
  value $`1` on the generator $`i z` of $`z \mapsto e^{i\theta} z` and has curvature
  $`dA = h^* (\sigma / 2)`, the reduced form is $`\varepsilon` times the curvature
  ({forward (full := TauCeti.Toric.mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq_iff_mpullback_hopfMap_eq)}`mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq_iff_mpullback_hopfMap_eq`).
* *The slices are ordinary discs.* For $`a = 1` the residual group of the slice over $`z_1 \ne 0` is
  trivial, so that slice chart is injective
  ({name}`TauCeti.Toric.weightedSliceChartFst_one_injective`), and likewise for $`b = 1` and the
  slice over $`z_2 \ne 0` ({name}`TauCeti.Toric.weightedSliceChartSnd_one_injective`). For weights
  one, read in $`S^2`, the two slice charts are smooth maps on the disc $`|w|^2 < 2 \varepsilon`
  ({name}`TauCeti.Toric.weightedSliceDisc`,
  {forward}`TauCeti.Toric.contMDiff_weightedEllipsoidHopfHomeomorph_weightedSliceChartFst`), with
  images the complements of the south pole $`(0, 0, -1)` and of the north pole $`(0, 0, 1)`
  ({forward}`TauCeti.Toric.range_weightedEllipsoidHopfHomeomorph_comp_weightedSliceChartFst`,
  {forward}`TauCeti.Toric.range_weightedEllipsoidHopfHomeomorph_comp_weightedSliceChartSnd`), since
  the third coordinate of $`h(z / \sqrt{2 \varepsilon})` is
  $`(|z_1|^2 - |z_2|^2) / (2 \varepsilon)`.
* *The slices agree with Hopf reduction.* Each of the two slice charts, read in $`S^2`, pulls the
  reduced form $`(\varepsilon / 2) \sigma` of Hopf reduction back to the area form of the disc
  ({forward}`TauCeti.Toric.mpullback_weightedEllipsoidHopfHomeomorph_weightedSliceChartFst`,
  {forward}`TauCeti.Toric.mpullback_weightedEllipsoidHopfHomeomorph_weightedSliceChartSnd`). This
  follows from the identity for the reduced form and the computation of the slices' pullbacks of
  $`dx_1 \land dy_1 + dx_2 \land dy_2`
  ({name}`TauCeti.Toric.stdComplexSymplecticForm_prod_fderiv_weightedSliceFst`).

## References

* Eugene Lerman and Susan Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (weighted projective spaces as
  symplectic quotients).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the reduction of $`\mathbb{C}^n` by the diagonal circle).
-/

public section

noncomputable section

open Metric Complex Real
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S³" => sphere (0 : ℂ²) 1
local notation "S²" => sphere (0 : ℝ³) 1

namespace TauCeti.Toric

variable {ε : ℝ}

/-! ### The level and the action -/

/-- For weights one, the rescaling of the ellipsoid to the sphere is multiplication by
$`1 / \sqrt{2 \varepsilon}`: multiplied by $`\sqrt{2 \varepsilon}` it is the identification of
$`\mathbb{C} \times \mathbb{C}` with $`\mathbb{C}^2`. -/
theorem sqrt_smul_weightedEllipsoidToSphere_one_one (hε : 0 < ε) (z : ℂ × ℂ) :
    √(2 * ε) • weightedEllipsoidToSphere 1 1 ε z = WithLp.toLp 2 ![z.1, z.2] := by
  have h : √(2 * ε) * √(1 / (2 * ε)) = 1 := by
    rw [← Real.sqrt_mul (by positivity), mul_one_div_cancel (by positivity), Real.sqrt_one]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, weightedEllipsoidToSphere_apply_zero,
      weightedEllipsoidToSphere_apply_one, Nat.cast_one, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, h, Complex.ofReal_one, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]

/-! ### The orbit space -/

/-- The rescaling of $`S^3` to the ellipsoid intertwines the diagonal circle action with the
weighted rotation with weights one. -/
private theorem sphereToWeightedEllipsoid_one_one_smul (u : Circle) (y : ℂ²) :
    sphereToWeightedEllipsoid 1 1 ε ((u : ℂ) • y) =
      weightedRotation 1 1 u (sphereToWeightedEllipsoid 1 1 ε y) :=
  Prod.ext (by simp [weightedRotation_fst, mul_left_comm])
    (by simp [weightedRotation_snd, mul_left_comm])

/-- The Hopf map read on the ellipsoid $`|z_1|^2 + |z_2|^2 = 2 \varepsilon`: the point {lean}`z`
goes to the image under the Hopf map $`S^3 \to S^2` of $`z / \sqrt{2 \varepsilon}`. -/
def weightedEllipsoidHopf (hε : 0 < ε) (z : weightedEllipsoid 1 1 ε) : S² :=
  hopfMap ⟨weightedEllipsoidToSphere 1 1 ε z, weightedEllipsoidToSphere_mem_sphere hε z.property⟩

theorem weightedEllipsoidHopf_def (hε : 0 < ε) (z : weightedEllipsoid 1 1 ε) :
    weightedEllipsoidHopf hε z =
      hopfMap ⟨weightedEllipsoidToSphere 1 1 ε z,
        weightedEllipsoidToSphere_mem_sphere hε z.property⟩ :=
  (rfl)

theorem continuous_weightedEllipsoidHopf (hε : 0 < ε) :
    Continuous (weightedEllipsoidHopf hε) :=
  contMDiff_hopfMap.continuous.comp
    (((weightedEllipsoidToSphere 1 1 ε).continuous.comp continuous_subtypeVal).subtype_mk _)

/-- *The fibres of the Hopf map on the ellipsoid are the orbits* of the weighted circle action
with weights one, the diagonal action $`z \mapsto u z`. -/
theorem weightedEllipsoidHopf_eq_weightedEllipsoidHopf_iff (hε : 0 < ε)
    {z w : weightedEllipsoid 1 1 ε} :
    weightedEllipsoidHopf hε z = weightedEllipsoidHopf hε w ↔ z ∈ MulAction.orbit Circle w := by
  rw [weightedEllipsoidHopf_def, weightedEllipsoidHopf_def, eq_comm, hopfMap_eq_hopfMap_iff]
  simp only [MulAction.mem_orbit_iff]
  refine exists_congr fun u ↦ ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · have h' := congrArg (sphereToWeightedEllipsoid 1 1 ε) h
    rw [sphereToWeightedEllipsoid_weightedEllipsoidToSphere one_pos one_pos hε,
      sphereToWeightedEllipsoid_one_one_smul,
      sphereToWeightedEllipsoid_weightedEllipsoidToSphere one_pos one_pos hε] at h'
    rw [h', coe_smul_weightedEllipsoid]
  · rw [← h, coe_smul_weightedEllipsoid]
    ext i
    fin_cases i <;>
      simp [weightedRotation_fst, weightedRotation_snd, mul_left_comm]

/-- The Hopf map on the ellipsoid is onto the two-sphere. -/
theorem weightedEllipsoidHopf_surjective (hε : 0 < ε) :
    Function.Surjective (weightedEllipsoidHopf hε) := by
  intro p
  obtain ⟨z, rfl⟩ := hopfMap_surjective p
  refine ⟨⟨sphereToWeightedEllipsoid 1 1 ε z,
    sphereToWeightedEllipsoid_mem_weightedEllipsoid one_pos one_pos hε z.property⟩, ?_⟩
  rw [weightedEllipsoidHopf_def]
  congr 1
  exact Subtype.ext (weightedEllipsoidToSphere_sphereToWeightedEllipsoid one_pos one_pos hε z)

/-- *The weighted quotient with weights one is the Hopf two-sphere.* For $`\varepsilon > 0`, the
Hopf map induces a homeomorphism from the orbit space of the circle action on the ellipsoid
$`|z_1|^2 + |z_2|^2 = 2 \varepsilon` onto the unit sphere $`S^2`. -/
def weightedEllipsoidHopfHomeomorph (hε : 0 < ε) :
    MulAction.orbitRel.Quotient Circle (weightedEllipsoid 1 1 ε) ≃ₜ S² :=
  have : CompactSpace (weightedEllipsoid 1 1 ε) :=
    isCompact_iff_compactSpace.1 (isCompact_weightedEllipsoid one_pos one_pos)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (Quotient.lift (weightedEllipsoidHopf hε) fun _ _ h ↦
        (weightedEllipsoidHopf_eq_weightedEllipsoidHopf_iff hε).2 h)
      ⟨fun z w h ↦ by
        induction z using Quotient.inductionOn
        induction w using Quotient.inductionOn
        exact Quotient.sound ((weightedEllipsoidHopf_eq_weightedEllipsoidHopf_iff hε).1 h),
      fun p ↦ by
        obtain ⟨z, hz⟩ := weightedEllipsoidHopf_surjective hε p
        exact ⟨Quotient.mk _ z, hz⟩⟩)
    (continuous_quot_lift _ (continuous_weightedEllipsoidHopf hε))

@[simp]
theorem weightedEllipsoidHopfHomeomorph_mk (hε : 0 < ε) (z : weightedEllipsoid 1 1 ε) :
    weightedEllipsoidHopfHomeomorph hε (Quotient.mk _ z) = weightedEllipsoidHopf hε z :=
  (rfl)

/-! ### The reduced form -/

/-- For weights one, the rescaling $`z \mapsto z / \sqrt{2 \varepsilon}` of the ellipsoid to the
sphere multiplies the form $`\operatorname{Im} \langle v, w \rangle_{\mathbb{C}}` of
$`\mathbb{C}^2`, read on $`\mathbb{C} \times \mathbb{C}`, by $`1 / (2 \varepsilon)`. -/
theorem im_inner_weightedEllipsoidToSphere_one_one (hε : 0 < ε) (v w : ℂ × ℂ) :
    (⟪weightedEllipsoidToSphere 1 1 ε v, weightedEllipsoidToSphere 1 1 ε w⟫_ℂ).im =
      (2 * ε)⁻¹ * stdComplexSymplecticForm.prod stdComplexSymplecticForm v w := by
  have hs : √(2 * ε) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hL (u : ℂ × ℂ) :
      weightedEllipsoidToSphere 1 1 ε u = (√(2 * ε))⁻¹ • WithLp.toLp 2 ![u.1, u.2] := by
    rw [← sqrt_smul_weightedEllipsoidToSphere_one_one hε, inv_smul_smul₀ hs]
  have hc : (√(2 * ε))⁻¹ * (√(2 * ε))⁻¹ = (2 * ε)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← hc]
  generalize (√(2 * ε))⁻¹ = c at hL
  -- `Im ⟪v, w⟫_ℂ` of `ℂ²` is the sum of the area forms `Im (conj vᵢ wᵢ)` of the two factors.
  simp only [hL, SymplecticForm.prod_apply, stdComplexSymplecticForm_eq_im_conj_mul,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.add_im, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

section ReducedForm

variable [NeZero ε]

/-- Through the diffeomorphism of the ellipsoid with $`S^3`, the Hopf map on the ellipsoid is the
Hopf map. -/
theorem weightedEllipsoidHopf_eq_hopfMap_weightedEllipsoidSphereDiffeomorph (hε : 0 < ε)
    (z : weightedEllipsoid 1 1 ε) :
    weightedEllipsoidHopf hε z =
      hopfMap (weightedEllipsoidSphereDiffeomorph one_pos one_pos hε z) :=
  congrArg hopfMap (Subtype.ext (coe_weightedEllipsoidSphereDiffeomorph_apply _ _ _ _).symm)

/-- *The reduced form of the weighted oscillator with weights one is Hopf's.* For
$`\varepsilon > 0`, the Hopf map, read on the ellipsoid $`E : |z_1|^2 + |z_2|^2 = 2 \varepsilon`
through its diffeomorphism with $`S^3`, pulls $`\varepsilon / 2` times the area form $`\sigma` of
$`S^2` back to the restriction to $`E` of the standard symplectic form
$`dx_1 \land dy_1 + dx_2 \land dy_2` of $`\mathbb{C} \times \mathbb{C}`. So through
{name}`TauCeti.Toric.weightedEllipsoidHopfHomeomorph`, the reduced form of the level {lean}`ε` is
$`(\varepsilon / 2) \sigma`, the reduced form of Hopf reduction at $`c = \varepsilon`. -/
theorem mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph (hε : 0 < ε) :
    SmoothForm.mpullback (hopfMap ∘ weightedEllipsoidSphereDiffeomorph one_pos one_pos hε)
        (contMDiff_hopfMap.comp
          ((weightedEllipsoidSphereDiffeomorph one_pos one_pos hε).contMDiff.of_le le_top))
        ((ε / 2) • sphereAreaForm) =
      SmoothForm.mpullback ((↑) : weightedEllipsoid 1 1 ε → ℂ × ℂ)
        contMDiff_coe_weightedEllipsoid
        (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth := by
  set Φ := weightedEllipsoidSphereDiffeomorph one_pos one_pos hε
  refine SmoothBundleForm.ext_eval₂ fun z v w ↦ ?_
  have hΦ : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ z :=
    (Φ.contMDiff z).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℂ × ℂ)
      ((↑) : weightedEllipsoid 1 1 ε → ℂ × ℂ) z :=
    (contMDiff_coe_weightedEllipsoid (n := 1) z).mdifferentiableAt one_ne_zero
  -- Read in `ℂ²`, the differential of `Φ` is the rescaling of the differential of the inclusion.
  have hd (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z) :
      mvfderiv (𝓡 3) ((↑) : S³ → ℂ²) (Φ z) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ z u) =
        weightedEllipsoidToSphere 1 1 ε
          (mvfderiv 𝓘(ℝ, Fin 3 → ℝ) ((↑) : weightedEllipsoid 1 1 ε → ℂ × ℂ) z u) := by
    have hcomp : ((↑) : S³ → ℂ²) ∘ Φ = weightedEllipsoidToSphere 1 1 ε ∘ (↑) :=
      funext fun _ ↦ coe_weightedEllipsoidSphereDiffeomorph_apply _ _ _ _
    rw [← mvfderiv_comp_apply z ((contMDiff_coe_sphere (n := 3) (m := 1) _).mdifferentiableAt
      one_ne_zero) hΦ, hcomp]
    exact (weightedEllipsoidToSphere 1 1 ε).mvfderiv_comp_apply hι u
  have hh := (contMDiff_hopfMap (Φ z)).mdifferentiableAt (n := ∞) (by simp)
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
    SymplecticForm.eval₂_constSmooth_mfderiv_eq, mfderiv_comp_apply z hh hΦ,
    mfderiv_comp_apply z hh hΦ, Function.comp_apply, SmoothForm.eval₂_smul, smul_eq_mul,
    eval₂_sphereAreaForm_mfderiv_hopfMap, hd, hd, im_inner_weightedEllipsoidToSphere_one_one hε]
  field_simp
  ring

/-- *The reduced form of the weighted oscillator with weights one is unique.* For
$`\varepsilon > 0`, a two-form {lean}`η` on $`S^2` pulls back along the Hopf map, read on the
ellipsoid $`E : |z_1|^2 + |z_2|^2 = 2 \varepsilon`, to the restriction to $`E` of the standard
symplectic form of $`\mathbb{C} \times \mathbb{C}` exactly when {lean}`η` is $`\varepsilon / 2`
times the area form. -/
theorem mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq_iff (hε : 0 < ε)
    {η : SmoothTwoForm (𝓡 2) S²} :
    SmoothForm.mpullback (hopfMap ∘ weightedEllipsoidSphereDiffeomorph one_pos one_pos hε)
        (contMDiff_hopfMap.comp
          ((weightedEllipsoidSphereDiffeomorph one_pos one_pos hε).contMDiff.of_le le_top)) η =
      SmoothForm.mpullback ((↑) : weightedEllipsoid 1 1 ε → ℂ × ℂ)
        contMDiff_coe_weightedEllipsoid
        (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth ↔
      η = (ε / 2) • sphereAreaForm := by
  set Φ := weightedEllipsoidSphereDiffeomorph one_pos one_pos hε
  rw [← mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph hε]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  refine SmoothForm.mpullback_injective_of_surjective contMDiff_hopfMap hopfMap_surjective
    mfderiv_hopfMap_surjective (Subtype.ext ?_)
  -- Pulling back along `Φ` is injective, since pulling back along `Φ⁻¹` undoes it.
  have h' := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℝ) (weightedEllipsoid 1 1 ε) ↦
    TauCeti.mpullback (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) Φ.symm α.val) h
  simp only [SmoothForm.coe_mpullback] at h'
  rw [mpullback_comp (Φ.mdifferentiable (by simp)) (contMDiff_hopfMap.mdifferentiable (by simp)),
    mpullback_comp (Φ.mdifferentiable (by simp)) (contMDiff_hopfMap.mdifferentiable (by simp)),
    mpullback_symm_mpullback (by simp), mpullback_symm_mpullback (by simp)] at h'
  simpa only [SmoothForm.coe_mpullback] using h'

/-- *The reduced space of the weighted oscillator with weights one has area $`2 \pi \varepsilon`.*
For $`\varepsilon > 0`, a two-form {lean}`η` on $`S^2` which pulls back along the Hopf map, read on
the ellipsoid $`E : |z_1|^2 + |z_2|^2 = 2 \varepsilon`, to the restriction to $`E` of the standard
symplectic form of $`\mathbb{C} \times \mathbb{C}` gives $`S^2` the symplectic area
$`2 \pi \varepsilon`, the area of Hopf reduction at $`c = \varepsilon`. -/
theorem liouvilleMeasure_univ_of_mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq
    (hε : 0 < ε) {η : SmoothTwoForm (𝓡 2) S²}
    (hη : SmoothForm.mpullback (hopfMap ∘ weightedEllipsoidSphereDiffeomorph one_pos one_pos hε)
        (contMDiff_hopfMap.comp
          ((weightedEllipsoidSphereDiffeomorph one_pos one_pos hε).contMDiff.of_le le_top)) η =
      SmoothForm.mpullback ((↑) : weightedEllipsoid 1 1 ε → ℂ × ℂ)
        contMDiff_coe_weightedEllipsoid
        (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth) :
    η.liouvilleMeasure 1 Set.univ = ENNReal.ofReal (2 * π * ε) := by
  rw [(mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq_iff hε).1 hη,
    sphereAreaForm_eq_sphereVolumeForm,
    Orientation.liouvilleMeasure_smul_sphereVolumeForm_univ, abs_of_nonneg (by positivity)]
  congr 1
  ring

/-- *The reduced form of the weighted oscillator with weights one is {lean}`ε` times the curvature
of the Hopf connection.* Let $`\Omega(v, w) = \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`
be the Kähler form of $`\mathbb{C}^2`, so that the Hopf connection $`A = 2 \lambda|_{S^3}` takes the
value $`1` on the generator $`i z` of the rotation $`z \mapsto e^{i\theta} z` and has curvature
$`dA = h^* (\sigma / 2)` ({name}`TauCeti.mextDerivₗ_sphereContactForm_eq_mpullback_hopfMap`). For
$`\varepsilon > 0`, a two-form {lean}`η` on $`S^2` is the reduced form of the level {lean}`ε` of the
weighted oscillator with weights one exactly when it pulls back along the Hopf map to
$`\varepsilon \, dA = d(2 \varepsilon \lambda|_{S^3})`. Both conditions say
$`\eta = (\varepsilon / 2) \sigma`. -/
theorem mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq_iff_mpullback_hopfMap_eq
    {Ω : SymplecticForm ℂ²} (hΩ : ∀ v w, Ω v w = (⟪v, w⟫_ℂ).im) (hε : 0 < ε)
    {η : SmoothTwoForm (𝓡 2) S²} :
    SmoothForm.mpullback (hopfMap ∘ weightedEllipsoidSphereDiffeomorph one_pos one_pos hε)
        (contMDiff_hopfMap.comp
          ((weightedEllipsoidSphereDiffeomorph one_pos one_pos hε).contMDiff.of_le le_top)) η =
      SmoothForm.mpullback ((↑) : weightedEllipsoid 1 1 ε → ℂ × ℂ)
        contMDiff_coe_weightedEllipsoid
        (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth ↔
      SmoothForm.mpullback hopfMap contMDiff_hopfMap η =
        mextDerivₗ (𝓡 3) 1 ((2 * ε) • Ω.sphereContactForm 3) :=
  (mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph_eq_iff hε).trans
    (mpullback_hopfMap_eq_mextDerivₗ_iff hΩ ε).symm

end ReducedForm

/-! ### The slice charts -/

section Slice

variable {a b : ℕ}

/-- The third coordinate of the Hopf map on the ellipsoid $`|z_1|^2 + |z_2|^2 = 2 \varepsilon` is
$`(|z_1|^2 - |z_2|^2) / (2 \varepsilon)`. -/
theorem coe_weightedEllipsoidHopf_apply_two (hε : 0 < ε) (z : weightedEllipsoid 1 1 ε) :
    (weightedEllipsoidHopf hε z : ℝ³) 2 =
      (‖(z : ℂ × ℂ).1‖ ^ 2 - ‖(z : ℂ × ℂ).2‖ ^ 2) / (2 * ε) := by
  rw [weightedEllipsoidHopf_def, coe_hopfMap]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    weightedEllipsoidToSphere_apply_zero, weightedEllipsoidToSphere_apply_one,
    Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Nat.cast_one,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (2 * ε))]
  ring

/-- The Hopf map on the ellipsoid $`|z_1|^2 + |z_2|^2 = 2 \varepsilon` sends {lean}`z` to the south
pole $`(0, 0, -1)` exactly when $`z_1 = 0`. -/
theorem coe_weightedEllipsoidHopf_apply_two_eq_neg_one_iff (hε : 0 < ε)
    (z : weightedEllipsoid 1 1 ε) :
    (weightedEllipsoidHopf hε z : ℝ³) 2 = -1 ↔ (z : ℂ × ℂ).1 = 0 := by
  have hz := mem_weightedEllipsoid.1 z.property
  simp only [Nat.cast_one, one_mul] at hz
  rw [coe_weightedEllipsoidHopf_apply_two hε, div_eq_iff (by positivity), ← norm_eq_zero,
    ← pow_eq_zero_iff two_ne_zero]
  constructor <;> intro h <;> linarith

/-- The Hopf map on the ellipsoid $`|z_1|^2 + |z_2|^2 = 2 \varepsilon` sends {lean}`z` to the north
pole $`(0, 0, 1)` exactly when $`z_2 = 0`. -/
theorem coe_weightedEllipsoidHopf_apply_two_eq_one_iff (hε : 0 < ε)
    (z : weightedEllipsoid 1 1 ε) :
    (weightedEllipsoidHopf hε z : ℝ³) 2 = 1 ↔ (z : ℂ × ℂ).2 = 0 := by
  have hz := mem_weightedEllipsoid.1 z.property
  simp only [Nat.cast_one, one_mul] at hz
  rw [coe_weightedEllipsoidHopf_apply_two hε, div_eq_iff (by positivity), ← norm_eq_zero,
    ← pow_eq_zero_iff two_ne_zero]
  constructor <;> intro h <;> linarith

/-- *The slice over $`z_1 \ne 0` covers the Hopf sphere minus its south pole.* For
$`\varepsilon > 0`, the slice chart over $`z_1 \ne 0` of the orbit space of the ellipsoid
$`|z_1|^2 + |z_2|^2 = 2 \varepsilon`, followed by its identification with $`S^2`, has image the
complement of the point $`(0, 0, -1)`. -/
theorem range_weightedEllipsoidHopfHomeomorph_comp_weightedSliceChartFst (hε : 0 < ε) :
    Set.range (weightedEllipsoidHopfHomeomorph hε ∘ weightedSliceChartFst 1 1 ε) =
      {p : S² | (p : ℝ³) 2 ≠ -1} := by
  rw [Set.range_comp, range_weightedSliceChartFst, Set.image_image]
  simp only [weightedEllipsoidHopfHomeomorph_mk]
  ext p
  obtain ⟨z, rfl⟩ := weightedEllipsoidHopf_surjective hε p
  simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq,
    coe_weightedEllipsoidHopf_apply_two_eq_neg_one_iff]
  exact ⟨fun ⟨w, hw, h⟩ ↦ by rwa [← coe_weightedEllipsoidHopf_apply_two_eq_neg_one_iff hε, ← h,
    coe_weightedEllipsoidHopf_apply_two_eq_neg_one_iff], fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- *The slice over $`z_2 \ne 0` covers the Hopf sphere minus its north pole.* For
$`\varepsilon > 0`, the slice chart over $`z_2 \ne 0` of the orbit space of the ellipsoid
$`|z_1|^2 + |z_2|^2 = 2 \varepsilon`, followed by its identification with $`S^2`, has image the
complement of the point $`(0, 0, 1)`. -/
theorem range_weightedEllipsoidHopfHomeomorph_comp_weightedSliceChartSnd (hε : 0 < ε) :
    Set.range (weightedEllipsoidHopfHomeomorph hε ∘ weightedSliceChartSnd 1 1 ε) =
      {p : S² | (p : ℝ³) 2 ≠ 1} := by
  rw [Set.range_comp, range_weightedSliceChartSnd, Set.image_image]
  simp only [weightedEllipsoidHopfHomeomorph_mk]
  ext p
  obtain ⟨z, rfl⟩ := weightedEllipsoidHopf_surjective hε p
  simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq,
    coe_weightedEllipsoidHopf_apply_two_eq_one_iff]
  exact ⟨fun ⟨w, hw, h⟩ ↦ by rwa [← coe_weightedEllipsoidHopf_apply_two_eq_one_iff hε, ← h,
    coe_weightedEllipsoidHopf_apply_two_eq_one_iff], fun hz ↦ ⟨z, hz, rfl⟩⟩

variable [NeZero ε]

/-- A smooth map from an open set of $`\mathbb{C}` to the ellipsoid
$`|z_1|^2 + |z_2|^2 = 2 \varepsilon`, followed by the Hopf map, is smooth. -/
private theorem contMDiff_hopfMap_comp_of_contDiffOn (hε : 0 < ε) {U : TopologicalSpace.Opens ℂ}
    {s : ℂ → ℂ × ℂ} (hs : ContDiffOn ℝ ∞ s U) (hsE : ∀ w : U, s w ∈ weightedEllipsoid 1 1 ε) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (fun w : U ↦ hopfMap (weightedEllipsoidSphereDiffeomorph one_pos one_pos hε ⟨s w, hsE w⟩)) :=
  contMDiff_hopfMap.comp
    (((weightedEllipsoidSphereDiffeomorph one_pos one_pos hε).contMDiff.of_le le_top).comp
      (contMDiff_weightedEllipsoid_iff.2
        (hs.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun w ↦ w.property)))

/-- A smooth map from an open set of $`\mathbb{C}` to the ellipsoid
$`|z_1|^2 + |z_2|^2 = 2 \varepsilon` which pulls the standard symplectic form of
$`\mathbb{C} \times \mathbb{C}` back to the area form of $`\mathbb{C}`, followed by the Hopf map,
pulls $`\varepsilon / 2` times the area form of $`S^2` back to the area form. -/
private theorem mpullback_hopfMap_comp_of_contDiffOn (hε : 0 < ε) {U : TopologicalSpace.Opens ℂ}
    {s : ℂ → ℂ × ℂ} (hs : ContDiffOn ℝ ∞ s U) (hsE : ∀ w : U, s w ∈ weightedEllipsoid 1 1 ε)
    (hω : ∀ w ∈ U, ∀ v v', stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (fderiv ℝ s w v) (fderiv ℝ s w v') = stdComplexSymplecticForm v v') :
    SmoothForm.mpullback _ (contMDiff_hopfMap_comp_of_contDiffOn hε hs hsE)
        ((ε / 2) • sphereAreaForm) =
      SmoothForm.mpullback ((↑) : U → ℂ) contMDiff_subtypeVal
        stdComplexSymplecticForm.constSmooth := by
  set Φ := weightedEllipsoidSphereDiffeomorph one_pos one_pos hε
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun w : U ↦ (⟨s w, hsE w⟩ : weightedEllipsoid 1 1 ε)) :=
    contMDiff_weightedEllipsoid_iff.2
      (hs.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun w ↦ w.property)
  have hcomp := congrArg (fun L ↦ L ((ε / 2) • sphereAreaForm))
    (SmoothForm.mpullback_comp (F := ℝ) (k := 2) _ (hopfMap ∘ Φ) hsm
      (contMDiff_hopfMap.comp (Φ.contMDiff.of_le le_top)))
  simp only [LinearMap.comp_apply] at hcomp
  rw [mpullback_hopfMap_comp_weightedEllipsoidSphereDiffeomorph hε] at hcomp
  refine hcomp.trans (SmoothBundleForm.ext_eval₂ fun w v v' ↦ ?_)
  have hd (u : TangentSpace 𝓘(ℝ, ℂ) w) :
      mvfderiv 𝓘(ℝ, Fin 3 → ℝ) ((↑) : weightedEllipsoid 1 1 ε → ℂ × ℂ) ⟨s w, hsE w⟩
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) (fun w : U ↦ (⟨s w, hsE w⟩ : weightedEllipsoid 1 1 ε))
            w u) =
        fderiv ℝ s w (mvfderiv 𝓘(ℝ, ℂ) ((↑) : U → ℂ) w u) := by
    rw [← mvfderiv_comp_apply w
      ((contMDiff_coe_weightedEllipsoid (n := 1) _).mdifferentiableAt one_ne_zero)
      ((hsm w).mdifferentiableAt (by simp))]
    exact mvfderiv_comp_apply_of_differentiableAt
      ((hs.contDiffAt (U.isOpen.mem_nhds w.property)).differentiableAt (by simp))
      ((contMDiff_subtypeVal (n := 1) w).mdifferentiableAt one_ne_zero) u
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
    SmoothForm.eval₂_mpullback, SymplecticForm.eval₂_constSmooth_mfderiv_eq,
    SymplecticForm.eval₂_constSmooth_mfderiv_eq, hd, hd]
  exact hω _ w.property _ _

/-- The slice chart over $`z_1 \ne 0`, read in $`S^2`, is the Hopf map after the slice. -/
private theorem weightedEllipsoidHopfHomeomorph_weightedSliceChartFst_eq (hε : 0 < ε) :
    (fun w : weightedSliceDisc 1 ε ↦
        weightedEllipsoidHopfHomeomorph hε (weightedSliceChartFst 1 1 ε w)) =
      fun w : weightedSliceDisc 1 ε ↦ hopfMap (weightedEllipsoidSphereDiffeomorph one_pos one_pos
        hε ⟨weightedSliceFst 1 1 ε w, weightedSliceFst_mem_weightedEllipsoid one_pos
          (mem_weightedSliceDisc.1 w.property).le⟩) :=
  funext fun w ↦ by
    rw [weightedSliceChartFst_apply, weightedEllipsoidHopfHomeomorph_mk,
      weightedEllipsoidHopf_eq_hopfMap_weightedEllipsoidSphereDiffeomorph]

/-- The slice chart over $`z_2 \ne 0`, read in $`S^2`, is the Hopf map after the slice. -/
private theorem weightedEllipsoidHopfHomeomorph_weightedSliceChartSnd_eq (hε : 0 < ε) :
    (fun u : weightedSliceDisc 1 ε ↦
        weightedEllipsoidHopfHomeomorph hε (weightedSliceChartSnd 1 1 ε u)) =
      fun u : weightedSliceDisc 1 ε ↦ hopfMap (weightedEllipsoidSphereDiffeomorph one_pos one_pos
        hε ⟨weightedSliceSnd 1 1 ε u, weightedSliceSnd_mem_weightedEllipsoid one_pos
          (mem_weightedSliceDisc.1 u.property).le⟩) :=
  funext fun u ↦ by
    rw [weightedSliceChartSnd_apply, weightedEllipsoidHopfHomeomorph_mk,
      weightedEllipsoidHopf_eq_hopfMap_weightedEllipsoidSphereDiffeomorph]

/-- *The slice over $`z_1 \ne 0`, read in $`S^2`, is smooth.* For $`\varepsilon > 0`, the slice
chart over $`z_1 \ne 0` of the orbit space of the ellipsoid $`|z_1|^2 + |z_2|^2 = 2 \varepsilon`,
followed by its identification with $`S^2`, is a smooth map from the open disc
$`|w|^2 < 2 \varepsilon` to $`S^2`. -/
theorem contMDiff_weightedEllipsoidHopfHomeomorph_weightedSliceChartFst (hε : 0 < ε) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ fun w : weightedSliceDisc 1 ε ↦
      weightedEllipsoidHopfHomeomorph hε (weightedSliceChartFst 1 1 ε w) := by
  rw [weightedEllipsoidHopfHomeomorph_weightedSliceChartFst_eq]
  exact contMDiff_hopfMap_comp_of_contDiffOn hε (contDiffOn_weightedSliceFst one_pos) _

/-- *The slice over $`z_2 \ne 0`, read in $`S^2`, is smooth.* For $`\varepsilon > 0`, the slice
chart over $`z_2 \ne 0` of the orbit space of the ellipsoid $`|z_1|^2 + |z_2|^2 = 2 \varepsilon`,
followed by its identification with $`S^2`, is a smooth map from the open disc
$`|u|^2 < 2 \varepsilon` to $`S^2`. -/
theorem contMDiff_weightedEllipsoidHopfHomeomorph_weightedSliceChartSnd (hε : 0 < ε) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ fun u : weightedSliceDisc 1 ε ↦
      weightedEllipsoidHopfHomeomorph hε (weightedSliceChartSnd 1 1 ε u) := by
  rw [weightedEllipsoidHopfHomeomorph_weightedSliceChartSnd_eq]
  exact contMDiff_hopfMap_comp_of_contDiffOn hε (contDiffOn_weightedSliceSnd one_pos) _

/-- *The slice over $`z_1 \ne 0` agrees with Hopf reduction.* For $`\varepsilon > 0`, the slice
chart over $`z_1 \ne 0` of the orbit space of the ellipsoid $`|z_1|^2 + |z_2|^2 = 2 \varepsilon`,
followed by its identification with $`S^2`, pulls the reduced form $`(\varepsilon / 2) \sigma` of
Hopf reduction back to the area form $`d(\operatorname{Re} w) \land d(\operatorname{Im} w)` of the
disc $`|w|^2 < 2 \varepsilon`. -/
theorem mpullback_weightedEllipsoidHopfHomeomorph_weightedSliceChartFst (hε : 0 < ε) :
    SmoothForm.mpullback _ (contMDiff_weightedEllipsoidHopfHomeomorph_weightedSliceChartFst hε)
        ((ε / 2) • sphereAreaForm) =
      SmoothForm.mpullback ((↑) : weightedSliceDisc 1 ε → ℂ) contMDiff_subtypeVal
        stdComplexSymplecticForm.constSmooth := by
  rw [SmoothForm.mpullback_congr _ _ (weightedEllipsoidHopfHomeomorph_weightedSliceChartFst_eq hε)]
  exact mpullback_hopfMap_comp_of_contDiffOn hε (contDiffOn_weightedSliceFst one_pos) _
    fun w hw ↦
      stdComplexSymplecticForm_prod_fderiv_weightedSliceFst one_pos (mem_weightedSliceDisc.1 hw)

/-- *The slice over $`z_2 \ne 0` agrees with Hopf reduction.* For $`\varepsilon > 0`, the slice
chart over $`z_2 \ne 0` of the orbit space of the ellipsoid $`|z_1|^2 + |z_2|^2 = 2 \varepsilon`,
followed by its identification with $`S^2`, pulls the reduced form $`(\varepsilon / 2) \sigma` of
Hopf reduction back to the area form $`d(\operatorname{Re} u) \land d(\operatorname{Im} u)` of the
disc $`|u|^2 < 2 \varepsilon`. -/
theorem mpullback_weightedEllipsoidHopfHomeomorph_weightedSliceChartSnd (hε : 0 < ε) :
    SmoothForm.mpullback _ (contMDiff_weightedEllipsoidHopfHomeomorph_weightedSliceChartSnd hε)
        ((ε / 2) • sphereAreaForm) =
      SmoothForm.mpullback ((↑) : weightedSliceDisc 1 ε → ℂ) contMDiff_subtypeVal
        stdComplexSymplecticForm.constSmooth := by
  rw [SmoothForm.mpullback_congr _ _ (weightedEllipsoidHopfHomeomorph_weightedSliceChartSnd_eq hε)]
  exact mpullback_hopfMap_comp_of_contDiffOn hε (contDiffOn_weightedSliceSnd one_pos) _
    fun u hu ↦
      stdComplexSymplecticForm_prod_fderiv_weightedSliceSnd one_pos (mem_weightedSliceDisc.1 hu)

end Slice

end TauCeti.Toric
