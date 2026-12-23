/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of the deformation operator in de Rham cohomology

Let $`M` be a closed oriented Riemannian four-manifold, modelled on $`\mathbb{R}^n`. The determinant
line $`\det(\ker \delta_0) \otimes (\det(\operatorname{coker} \delta_0))^*` of Taubes's deformation
operator $`\delta_0 a = (-d^* a, \sqrt{2} (da)^+)`
({name}`TauCeti.SeibergWitten.asdDeformationOperator`) is identified here with

$`\det H^1(M) \otimes (\det(H^0(M) \times H^+))^*`,

the line on which a homology orientation is read, in the target order $`H^1`, then $`H^0 \oplus H^+`
({forward}`TauCeti.SeibergWitten.asdDeformationDeRhamDetLineEquiv`). Here $`H^0(M)` and $`H^1(M)`
are the de Rham cohomology groups and $`H^+` is the space of harmonic self-dual two-forms.

* *The kernel.* The kernel of $`\delta_0` is the space of harmonic one-forms
  ({name}`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`), which the Hodge
  isomorphism identifies with $`H^1(M)` ({forward}`TauCeti.SeibergWitten.asdDeformationKerEquiv`).
* *The cokernel.* The harmonic functions and the harmonic self-dual two-forms complement the range
  of $`\delta_0`
  ({name}`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`), so they
  identify the cokernel factor ({name}`LinearMap.detLineEquivOfIsCompl`); the Hodge isomorphism in
  degree zero identifies them with $`H^0(M) \times H^+`
  ({forward}`TauCeti.SeibergWitten.harmonicDeformationTargetEquiv`).

The same identifications apply to the abelian deformation operator $`T a = (-2 d^* a, (da)^+)` of
the Seiberg–Witten equations, whose kernel is that of $`\delta_0` and whose range has the same
harmonic complement ({forward}`TauCeti.SeibergWitten.abelianDeformationDeRhamDetLineEquiv`). The
positive target rescaling carrying $`\delta_0` to $`T`
({name}`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`) becomes multiplication by
$`(2^{-1})^{b_0} \cdot \sqrt{2}^{\,b_2^+}`
({forward}`TauCeti.SeibergWitten.abelianDeformationDeRhamDetLineEquiv_asdDeformationDetLineEquiv`),
so an orientation of the determinant line of $`\delta_0` and its transport to that of $`T` give the
same orientation of $`\det H^1(M) \otimes (\det(H^0(M) \times H^+))^*`
({forward}`TauCeti.SeibergWitten.map_abelianDeformationDeRhamDetLineEquiv_map_asdDeformationDetLineEquiv`).

## Main definitions

* {forward}`TauCeti.SeibergWitten.asdDeformationKerEquiv`: $`\ker \delta_0 \simeq H^1(M)`.
* {forward}`TauCeti.SeibergWitten.harmonicDeformationTargetEquiv`: the harmonic complement of the
  range of $`\delta_0` is $`H^0(M) \times H^+`.
* {forward}`TauCeti.SeibergWitten.asdDeformationDeRhamDetLineEquiv`,
  {forward}`TauCeti.SeibergWitten.abelianDeformationDeRhamDetLineEquiv`: the determinant lines of
  $`\delta_0` and of $`T` are $`\det H^1(M) \otimes (\det(H^0(M) \times H^+))^*`.

## Main results

* {forward}`TauCeti.SeibergWitten.abelianDeformationDeRhamDetLineEquiv_asdDeformationDetLineEquiv`:
  in these identifications the rescaling from $`\delta_0` to $`T` is multiplication by
  $`(2^{-1})^{b_0} \cdot \sqrt{2}^{\,b_2^+}`.
* {forward}`TauCeti.SeibergWitten.map_abelianDeformationDeRhamDetLineEquiv_map_asdDeformationDetLineEquiv`:
  it preserves orientations.

## References

* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press
  (1990), §4.2.1 and §7.1.6: the cohomology of the abelian deformation complex is
  $`H^1 \oplus H^0 \oplus H^+`, and orientations of its determinant line through harmonic forms.
* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the normalized deformation operator and the canonical homology orientation.
-/

public section

noncomputable section

open Bundle LinearMap Module Real TensorProduct
open scoped ContDiff Manifold

namespace TauCeti.SeibergWitten

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))

/-- The harmonic self-dual two-forms `H⁺` of a closed oriented Riemannian four-manifold. -/
local notation "H⁺" => Submodule.comap (Submodule.subtype (SmoothForm.selfDualForms o))
  (harmonicForms (k := 2) (l := 2) o rfl)

/-- The harmonic functions and harmonic self-dual two-forms, the complement of the range of `δ₀`
given by the Hodge decomposition. -/
local notation "H⁰⁺" => Submodule.prod (harmonicForms (k := 0) (l := 2 + 2) o rfl) H⁺

-- Instance search for the additive groups of these subspaces of forms can time out, so they are
-- declared directly, as for the harmonic forms (`TauCeti.instAddCommGroupHarmonicForms`) and the
-- harmonic self-dual forms (`TauCeti.instAddCommGroupComapSubtypeSelfDualFormsHarmonicForms`).
omit [T2Space M] [CompactSpace M] in
/-- The additive group of the kernel of $`\delta_0`, as a submodule. -/
instance instAddCommGroupKerAsdDeformationOperator :
    AddCommGroup (ker (asdDeformationOperator o)) :=
  Submodule.addCommGroup _

omit [T2Space M] [CompactSpace M] in
/-- The additive group of the kernel of $`T`, as a submodule. -/
instance instAddCommGroupKerAbelianDeformationOperator :
    AddCommGroup (ker (abelianDeformationOperator o)) :=
  Submodule.addCommGroup _

omit [T2Space M] [CompactSpace M] in
/-- The additive group of the harmonic functions and harmonic self-dual two-forms, as a
submodule. -/
instance instAddCommGroupProdHarmonicForms : AddCommGroup H⁰⁺ :=
  Submodule.addCommGroup _

/-- *The kernel of $`\delta_0` is $`H^1(M)`.* On a closed oriented Riemannian four-manifold the
kernel of $`\delta_0 = (-d^*, \sqrt{2} d^+)` is the space of harmonic one-forms, and the Hodge
isomorphism sends a harmonic one-form to its de Rham class. -/
def asdDeformationKerEquiv :
    ker (asdDeformationOperator o) ≃ₗ[ℝ] deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1 :=
  (LinearEquiv.ofEq _ _ (ker_asdDeformationOperator_eq_harmonicForms o)).trans
    (harmonicFormsEquivDeRhamCohomology o _)

/-- The Hodge isomorphism $`\ker \delta_0 \simeq H^1(M)` sends a one-form to its de Rham class. -/
@[simp]
theorem asdDeformationKerEquiv_apply (a : ker (asdDeformationOperator o)) :
    asdDeformationKerEquiv o a =
      harmonicForms.toDeRhamCohomology o (show 0 + 1 + 3 = 2 + 2 from rfl)
        ⟨a, ker_asdDeformationOperator_eq_harmonicForms o ▸ a.property⟩ := by
  rw [asdDeformationKerEquiv, LinearEquiv.trans_apply, harmonicFormsEquivDeRhamCohomology_apply]
  exact congrArg _ (Subtype.ext (LinearEquiv.coe_ofEq_apply _ _))

/-- *The harmonic complement of the range of $`\delta_0` is $`H^0(M) \times H^+`*: the Hodge
isomorphism in degree zero on the harmonic functions, and the identity on the harmonic self-dual
two-forms. -/
def harmonicDeformationTargetEquiv :
    H⁰⁺ ≃ₗ[ℝ] deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺ :=
  (Submodule.prodEquiv _ _).trans
    ((harmonicFormsEquivDeRhamCohomology o _).prodCongr (LinearEquiv.refl ℝ _))

/-- The identification of the harmonic complement with $`H^0(M) \times H^+` takes the de Rham class
of the harmonic function and keeps the harmonic self-dual two-form. -/
@[simp]
theorem harmonicDeformationTargetEquiv_apply (p : H⁰⁺) :
    harmonicDeformationTargetEquiv o p =
      (harmonicForms.toDeRhamCohomology o (show 0 + (2 + 2) = 2 + 2 from rfl)
          ⟨p.val.1, p.property.1⟩,
        ⟨p.val.2, p.property.2⟩) := by
  rw [harmonicDeformationTargetEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    harmonicFormsEquivDeRhamCohomology_apply, Submodule.prodEquiv_apply, LinearEquiv.refl_apply]

/-- *The determinant line of $`\delta_0` in de Rham cohomology*: the identification
$`\det(\ker \delta_0) \otimes (\det(\operatorname{coker} \delta_0))^* \simeq_{\mathbb{R}} \det H^1(M) \otimes (\det(H^0(M) \times H^+))^*`
of the Hodge decomposition. The cokernel is read through its harmonic complement
({name}`LinearMap.detLineEquivOfIsCompl`), and the kernel and the complement through the Hodge
isomorphisms ({name}`TauCeti.SeibergWitten.asdDeformationKerEquiv`,
{name}`TauCeti.SeibergWitten.harmonicDeformationTargetEquiv`). -/
def asdDeformationDeRhamDetLineEquiv :
    (asdDeformationOperator o).detLine ≃ₗ[ℝ]
      TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) ⊗[ℝ]
        Dual ℝ (TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺)) :=
  (detLineEquivOfIsCompl (isCompl_range_asdDeformationOperator_prod_harmonicForms o)).trans
    (TensorProduct.congr (LinearEquiv.detLineCongr (asdDeformationKerEquiv o))
      (LinearEquiv.detLineCongr (harmonicDeformationTargetEquiv o)).symm.dualMap)

/-- *The determinant line of $`T` in de Rham cohomology*: the identification
$`\det(\ker T) \otimes (\det(\operatorname{coker} T))^* \simeq_{\mathbb{R}} \det H^1(M) \otimes (\det(H^0(M) \times H^+))^*`
for the abelian deformation operator $`T = (-2 d^*, d^+)`, whose kernel is that of $`\delta_0`
({name}`TauCeti.SeibergWitten.ker_abelianDeformationOperator_eq_ker_asdDeformationOperator`) and
whose range has the same harmonic complement
({name}`TauCeti.SeibergWitten.isCompl_range_abelianDeformationOperator_iff`). -/
def abelianDeformationDeRhamDetLineEquiv :
    (abelianDeformationOperator o).detLine ≃ₗ[ℝ]
      TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) ⊗[ℝ]
        Dual ℝ (TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺)) :=
  (detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2
      (isCompl_range_asdDeformationOperator_prod_harmonicForms o))).trans
    (TensorProduct.congr
      (LinearEquiv.detLineCongr ((LinearEquiv.ofEq _ _
        (ker_abelianDeformationOperator_eq_ker_asdDeformationOperator o)).trans
          (asdDeformationKerEquiv o)))
      (LinearEquiv.detLineCongr (harmonicDeformationTargetEquiv o)).symm.dualMap)

/-- *The rescaling from $`\delta_0` to $`T` in de Rham cohomology.* Read on
$`\det H^1(M) \otimes (\det(H^0(M) \times H^+))^*`, the transport of determinant lines along the
positive target rescaling $`(g, \eta) \mapsto (2 g, (\sqrt{2} / 2) \eta)` that carries $`\delta_0`
to $`T` is multiplication by $`(2^{-1})^{b_0} \cdot \sqrt{2}^{\,b_2^+}`, where $`b_0 = \dim H^0(M)`
and $`b_2^+ = \dim H^+`. -/
theorem abelianDeformationDeRhamDetLineEquiv_asdDeformationDetLineEquiv
    (z : (asdDeformationOperator o).detLine) :
    abelianDeformationDeRhamDetLineEquiv o (asdDeformationDetLineEquiv o z) =
      ((2⁻¹ : ℝ) ^ finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) *
          √2 ^ finrank ℝ H⁺) •
        asdDeformationDeRhamDetLineEquiv o z := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have : FiniteDimensional ℝ H⁺ := finiteDimensional_comap_subtype_selfDualForms_harmonicForms
    (k := 1) o
  delta abelianDeformationDeRhamDetLineEquiv
  rw [LinearEquiv.trans_apply,
    detLineEquivOfIsCompl_asdDeformationDetLineEquiv o
      (isCompl_range_asdDeformationOperator_prod_harmonicForms o),
    ← (harmonicFormsEquivDeRhamCohomology o (show 0 + (2 + 2) = 2 + 2 from rfl)).finrank_eq,
    LinearEquiv.map_smul]
  delta asdDeformationDeRhamDetLineEquiv
  rw [LinearEquiv.trans_apply]
  congr 1
  -- On the kernel factor, transport to `ker T` followed by the Hodge isomorphism of `ker T` is the
  -- Hodge isomorphism of `ker δ₀`.
  generalize detLineEquivOfIsCompl (isCompl_range_asdDeformationOperator_prod_harmonicForms o) z = w
  induction w using TensorProduct.inductionOn with
  | tmul x φ =>
    rw [LinearEquiv.rTensor_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      ← LinearEquiv.trans_apply, asdDeformationKerDetLineEquiv_def,
      ← LinearEquiv.detLineCongr_trans,
      ← LinearEquiv.ofEq_symm (ker_abelianDeformationOperator_eq_ker_asdDeformationOperator o),
      LinearEquiv.symm_trans_cancel_left]
  | add x y hx hy => rw [LinearEquiv.map_add, LinearEquiv.map_add, hx, hy, LinearEquiv.map_add]

/-- *The rescaling from $`\delta_0` to $`T` preserves orientations read in de Rham cohomology.* An
orientation of the determinant line of $`\delta_0`, transported to that of $`T` along the positive
target rescaling, gives the same orientation of $`\det H^1(M) \otimes (\det(H^0(M) \times H^+))^*`
as the orientation of $`\delta_0` itself. -/
theorem map_abelianDeformationDeRhamDetLineEquiv_map_asdDeformationDetLineEquiv
    (r : Module.Ray ℝ (asdDeformationOperator o).detLine) :
    Module.Ray.map (abelianDeformationDeRhamDetLineEquiv o)
        (Module.Ray.map (asdDeformationDetLineEquiv o) r) =
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o) r := by
  induction r using Module.Ray.ind with
  | h z hz =>
    simp only [Module.Ray.map_apply]
    refine (ray_eq_iff _ _).2 ?_
    rw [abelianDeformationDeRhamDetLineEquiv_asdDeformationDetLineEquiv]
    exact SameRay.sameRay_pos_smul_left _ (by positivity)

end TauCeti.SeibergWitten
