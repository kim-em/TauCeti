/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct.RootPlane
public import TauCeti.Geometry.Lie.RankOne
public import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Character
public import TauCeti.RepresentationTheory.SU2.MaximalTorus
import TauCeti.RepresentationTheory.SU2.NormalSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the root, coroot and rank-one homomorphism of $`\operatorname{SU}(2)`

Let $`\mathfrak{g}` be the native Lie algebra of the Lie group $`\operatorname{SU}(2)`, with basis
$`e_0, e_1, e_2` the images of $`-i\sigma_1/2, -i\sigma_2/2, -i\sigma_3/2`, and let
$`T = \{\operatorname{diag}(e^{is}, e^{-is})\}` be its diagonal maximal torus
({name}`TauCeti.SU2.nativeTorus`), whose Lie algebra $`\mathfrak{t}` is the line through
$`H = \operatorname{diag}(i, -i) = -2 e_2` ({name}`TauCeti.SU2.torusGenerator`,
{name}`TauCeti.SU2.toSubmodule_lieSubalgebraOfSubgroup_nativeTorus`). The root data of a compact Lie
group are normalized by three equations: the root character $`\chi_{\alpha}` satisfies
$`d\chi_{\alpha} = i \alpha`, the coroot $`\alpha\lor` satisfies $`\alpha(\alpha\lor) = 2`, and the
rank-one homomorphism $`\varphi_{\alpha} : \operatorname{SU}(2) \to G` satisfies
$`d\varphi_{\alpha}(\operatorname{diag}(i, -i)) = \alpha\lor`. This file checks these normalizations
on $`G = \operatorname{SU}(2)` itself, where all of the data are explicit.

* Transporting the dot product of $`so(3) \cong \mathfrak{g}` gives an invariant form $`B` on
  $`\mathfrak{g}`, for which the plane $`V = \operatorname{span}(e_0, e_1)` is a root plane of
  $`\mathfrak{t}` with root $`\alpha(H) = 2`
  ({forward}`TauCeti.Examples.SpecialUnitaryTwo.isRootPlane`,
  {forward}`TauCeti.Examples.SpecialUnitaryTwo.root_torusGenerator`): every element of
  $`\mathfrak{t}` acts on $`V` by $`ad X = \alpha(X) J` for the rotation $`J e_1 = e_0`,
  $`J e_0 = -e_1`.
* The root character is $`\chi_{\alpha}(\operatorname{diag}(e^{is}, e^{-is})) = e^{2is}`
  ({forward}`TauCeti.Examples.SpecialUnitaryTwo.rootCharacter_torusExp`).
* The identity of $`\operatorname{SU}(2)` is the rank-one homomorphism of $`\alpha`, with root
  vectors $`e_0 = J e_1` and $`e_1`
  ({forward}`TauCeti.Examples.SpecialUnitaryTwo.isRankOneMorphism_id`), so the coroot of $`\alpha`
  is $`\alpha\lor = H`.
* Negative controls. The trivial homomorphism sends $`H` to $`0`, where $`\alpha` takes the value
  $`0 \ne 2`, so it is not a rank-one homomorphism ({name}`TauCeti.IsRankOneMorphism.ne_one`), and
  its kernel, all of $`\operatorname{SU}(2)`, is not central
  ({forward}`TauCeti.Examples.SpecialUnitaryTwo.not_ker_one_le_center`): a kernel escapes
  $`\{1, -1\}` only when the coroot equation already fails. The half coroot $`H/2` has
  $`\alpha(H/2) = 1` but $`\exp(2\pi \cdot H/2) = -1`, so it is not an integral cocharacter
  ({forward}`TauCeti.Examples.SpecialUnitaryTwo.root_half_torusGenerator`,
  {forward}`TauCeti.Examples.SpecialUnitaryTwo.coe_lieExp_two_pi_smul_half_torusGenerator`), unlike
  $`H` itself ({name}`ContMDiffMonoidMorphism.lieExp_two_pi_smul_lieMap_torusGenerator`).
* In matrix terms, conjugation by $`\operatorname{diag}(e^{it}, e^{-it})` multiplies the root
  vectors $`E_{12}` and $`E_{21}` of $`\mathfrak{sl}(2, \mathbb{C})` by $`e^{2it}` and $`e^{-2it}`,
  and $`[H, E_{12}] = 2i E_{12}`, $`[H, E_{21}] = -2i E_{21}`
  ({forward}`TauCeti.Examples.SpecialUnitaryTwo.torusExp_mul_single_zero_one_mul_inv`,
  {forward}`TauCeti.Examples.SpecialUnitaryTwo.lie_torusGenerator_single_zero_one`): the eigenvalue
  of $`\operatorname{ad}(H)` is $`i \alpha(H)`, with the factor $`i` of
  $`d\chi_{\alpha} = i \alpha`.

## References

* B. Conrad and C. Landesman, _Compact Lie Groups_, Appendix R, Proposition R.2.1, and § 18 (the
  coroot of a root and the kernel of a rank-one homomorphism).
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, GTM 98, Springer, 1985,
  Chapter V, § 2.
-/

public section

noncomputable section

open Module (Dual)
open scoped ContDiff Manifold

open LieAlgebra.Orthogonal

namespace TauCeti.Examples.SpecialUnitaryTwo

-- Use the operator-norm topology under which `GL(2, ℂ)` and `SU(2)` are Lie groups, as in
-- `TauCeti.RepresentationTheory.SU2.LieGroup`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

open scoped Matrix.Norms.Operator

open TauCeti TauCeti.SU2 Lie

/-- The native Lie algebra `𝔤` of the Lie group `SU(2)`. -/
local notation "𝔤" =>
  LeftInvariantDerivation 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) (GLSpecialUnitary (Fin 2) ℂ)

/-- The Lie algebra `𝔱` of the diagonal torus of `SU(2)`. -/
local notation "𝔱" => LieSubalgebra.toSubmodule
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SU2.lieAlgebra.toSubmodule)) SU2.nativeTorus)

/-- {name}`TauCeti.SU2.nativeLieEquivSoThree` sends
$`\operatorname{diag}(i, -i) = -2 (-i\sigma_3/2)` to $`-2 Z`, for the generator
{forward_lean}`Z = soThreeZ ℝ` of the rotations about the third axis. -/
theorem nativeLieEquivSoThree_torusGenerator_eq_smul_soThreeZ :
    nativeLieEquivSoThree SU2.torusGenerator = (-2 : ℝ) • soThreeZ ℝ := by
  rw [nativeLieEquivSoThree_torusGenerator]
  congr 2
  ext i
  fin_cases i <;> simp

/-- The invariant form $`B` on the native Lie algebra of $`\operatorname{SU}(2)`: the dot product of
the vectors of $`\operatorname{so}(3)`, transported along {name}`TauCeti.SU2.nativeLieEquivSoThree`
({forward}`TauCeti.Examples.SpecialUnitaryTwo.isSymm_form`,
{forward}`TauCeti.Examples.SpecialUnitaryTwo.lieInvariant_form`). -/
def form : LinearMap.BilinForm ℝ 𝔤 :=
  (soThreeForm ℝ).compl₁₂ nativeLieEquivSoThree.toLinearMap
    nativeLieEquivSoThree.toLinearMap

/-- $`B(X, Y)` is the dot product of the vectors of {lean}`X` and {lean}`Y` in
$`\operatorname{so}(3)`. -/
@[simp]
theorem form_apply (X Y : 𝔤) :
    form X Y = soThreeForm ℝ (nativeLieEquivSoThree X) (nativeLieEquivSoThree Y) :=
  (rfl)

/-- $`B` is symmetric. -/
theorem isSymm_form : form.IsSymm :=
  ⟨fun X Y ↦ by rw [form_apply, form_apply, isSymm_soThreeForm.eq]⟩

/-- $`B` is invariant. -/
theorem lieInvariant_form : form.lieInvariant 𝔤 :=
  lieInvariant_soThreeForm.compl₁₂ nativeLieEquivSoThree.toLieHom

/-- $`\operatorname{diag}(i, -i)` lies in the Lie algebra of the diagonal torus, as an element of
$`\mathfrak{t}`. -/
abbrev torusGenerator' : 𝔱 :=
  ⟨SU2.torusGenerator, torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus⟩

/-! ### The root plane -/

/-- The line $`\mathbb{R} Z` of $`\operatorname{so}(3)` is carried onto $`\mathfrak{t}`. -/
theorem map_span_soThreeZ :
    (ℝ ∙ soThreeZ ℝ).map nativeLieEquivSoThree.symm.toLinearEquiv.toLinearMap = 𝔱 := by
  have h : nativeLieEquivSoThree.symm (soThreeZ ℝ) = (-(1 / 2) : ℝ) • SU2.torusGenerator := by
    rw [LieEquiv.symm_apply_eq, map_smul, nativeLieEquivSoThree_torusGenerator_eq_smul_soThreeZ,
      smul_smul]
    norm_num
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    LieEquiv.coe_toLinearEquiv, h, Submodule.span_singleton_smul_eq (by norm_num),
    toSubmodule_lieSubalgebraOfSubgroup_nativeTorus]

/-- The restriction $`\mathbb{R} Z \simeq \mathfrak{t}` of
{name}`TauCeti.SU2.nativeLieEquivSoThree`. -/
def torusEquiv : (ℝ ∙ soThreeZ ℝ) ≃ₗ[ℝ] 𝔱 :=
  (nativeLieEquivSoThree.symm.toLinearEquiv.submoduleMap _).trans
    (LinearEquiv.ofEq _ _ map_span_soThreeZ)

/-- {name}`TauCeti.Examples.SpecialUnitaryTwo.torusEquiv` is the restriction of the inverse of
{name}`TauCeti.SU2.nativeLieEquivSoThree`. -/
@[simp]
theorem coe_torusEquiv_apply (H : ℝ ∙ soThreeZ ℝ) :
    (torusEquiv H : 𝔤) = nativeLieEquivSoThree.symm H :=
  (rfl)

/-- The root plane $`V = \operatorname{span}(e_0, e_1)` of $`\mathfrak{t}`: the image of the plane
$`Z^{\perp}` of $`\operatorname{so}(3)`. -/
def rootPlane : Submodule ℝ 𝔤 :=
  (LinearMap.ker (soThreeForm ℝ (soThreeZ ℝ))).map
    nativeLieEquivSoThree.symm.toLinearEquiv.toLinearMap

/-- The restriction $`Z^{\perp} \simeq V` of {name}`TauCeti.SU2.nativeLieEquivSoThree`. -/
def planeEquiv : LinearMap.ker (soThreeForm ℝ (soThreeZ ℝ)) ≃ₗ[ℝ] rootPlane :=
  nativeLieEquivSoThree.symm.toLinearEquiv.submoduleMap _

/-- {name}`TauCeti.Examples.SpecialUnitaryTwo.planeEquiv` is the restriction of the inverse of
{name}`TauCeti.SU2.nativeLieEquivSoThree`. -/
@[simp]
theorem coe_planeEquiv_apply (v : LinearMap.ker (soThreeForm ℝ (soThreeZ ℝ))) :
    (planeEquiv v : 𝔤) = nativeLieEquivSoThree.symm v :=
  (rfl)

/-- The root $`\alpha` of $`\mathfrak{t}` on the root plane $`V`, with
$`\alpha(\operatorname{diag}(i, -i)) = 2`
({forward}`TauCeti.Examples.SpecialUnitaryTwo.root_torusGenerator`). -/
def root : Dual ℝ 𝔱 :=
  -((soThreeForm ℝ (soThreeZ ℝ)).domRestrict _ ∘ₗ torusEquiv.symm.toLinearMap)

/-- The rotation $`J` of the root plane $`V`, with $`J e_1 = e_0`
({forward}`TauCeti.Examples.SpecialUnitaryTwo.coe_rotation_apply`). -/
def rotation : Module.End ℝ rootPlane :=
  -(planeEquiv.conj (soThreeRotation ℝ))

/-- *The root plane of $`\operatorname{SU}(2)`.* The plane $`V = \operatorname{span}(e_0, e_1)` is a
root plane of the Lie algebra $`\mathfrak{t}` of the diagonal torus, for the invariant form $`B`:
every $`X \in \mathfrak{t}` acts on $`V` by $`ad X = \alpha(X) J`. -/
theorem isRootPlane : IsRootPlane form 𝔱 root rootPlane rotation :=
  (isRootPlane_soThree.map nativeLieEquivSoThree.symm (fun x y ↦ by simp) torusEquiv (fun _ ↦ rfl)
    planeEquiv (fun _ ↦ rfl)).neg

/-- *The root takes the value $`2` on $`\operatorname{diag}(i, -i)`*, which is therefore the coroot
$`\alpha\lor`. -/
theorem root_torusGenerator : root torusGenerator' = 2 := by
  have h : torusEquiv.symm torusGenerator' =
      ⟨(-2 : ℝ) • soThreeZ ℝ, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [coe_torusEquiv_apply, eq_comm, LieEquiv.symm_apply_eq,
      nativeLieEquivSoThree_torusGenerator_eq_smul_soThreeZ]
  rw [root, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    LinearMap.domRestrict_apply, map_smul, soThreeForm_apply_soThreeEquiv]
  norm_num [dotProduct, Fin.sum_univ_three]

/-- The image $`e_0` of $`-i\sigma_1/2` lies in the root plane. -/
theorem mem_rootPlane_single_zero :
    SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 0 1)) ∈ rootPlane :=
  Submodule.mem_map.2 ⟨soThreeEquiv ℝ (Pi.single 0 1), by
    simp [dotProduct, Fin.sum_univ_three], by simp⟩

/-- The image $`e_1` of $`-i\sigma_2/2` lies in the root plane. -/
theorem mem_rootPlane_single_one :
    SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 1 1)) ∈ rootPlane :=
  Submodule.mem_map.2 ⟨soThreeEquiv ℝ (Pi.single 1 1), by
    simp [dotProduct, Fin.sum_univ_three], by simp⟩

/-- *The rotation of the root plane* sends $`e_1` to $`e_0`, so $`(e_0, e_1) = (J e_1, e_1)` is a
pair of root vectors. -/
theorem coe_rotation_apply :
    (rotation ⟨_, mem_rootPlane_single_one⟩ : 𝔤) =
      SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 0 1)) := by
  have h : planeEquiv.symm ⟨_, mem_rootPlane_single_one⟩ =
      ⟨soThreeEquiv ℝ (Pi.single 1 1), by
        simp [dotProduct, Fin.sum_univ_three]⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by rw [coe_planeEquiv_apply, nativeLieEquivSoThree_symm_soThreeEquiv])
  rw [rotation, LinearMap.neg_apply, LinearEquiv.conj_apply_apply, h, Submodule.coe_neg,
    coe_planeEquiv_apply, coe_soThreeRotation_apply, lie_soThreeEquiv, ← map_neg, ← map_neg,
    nativeLieEquivSoThree_symm_soThreeEquiv]
  congr 2
  ext i
  fin_cases i <;> simp [cross_apply]

/-- The root plane is not zero. -/
theorem rootPlane_ne_bot : rootPlane ≠ ⊥ := by
  refine fun h ↦ (map_ne_zero_iff _ SU2.nativeLieEquiv.symm.injective).2
    ((map_ne_zero_iff _ suTwoEquiv.injective).2 (Pi.single_ne_zero_iff.2 one_ne_zero))
    ((Submodule.mem_bot ℝ).1 (h ▸ mem_rootPlane_single_zero))

/-! ### The root character -/

/-- The torus element $`\operatorname{diag}(e^{is}, e^{-is})`, read in the special unitary subgroup
of $`\operatorname{GL}(2, \mathbb{C})`, lies in the diagonal torus. -/
theorem symm_torusExp_mem_nativeTorus (s : ℝ) :
    (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm (SU2.torusExp s) ∈ SU2.nativeTorus :=
  lieExp_smul_torusGenerator s ▸ lieExp_smul_torusGenerator_mem_nativeTorus s

/-- *The root character of $`\operatorname{SU}(2)`* is
$`\chi_{\alpha}(\operatorname{diag}(e^{is}, e^{-is})) = e^{2is}`: its differential is $`i \alpha`,
with $`\alpha(\operatorname{diag}(i, -i)) = 2`. -/
theorem rootCharacter_torusExp (s : ℝ) :
    isRootPlane.rootCharacter isTorus_nativeTorus.isCompact.isClosed
        isTorus_nativeTorus.isConnected.isPreconnected rootPlane_ne_bot
        ⟨_, symm_torusExp_mem_nativeTorus s⟩ =
      Circle.exp (2 * s) := by
  rw [isRootPlane.rootCharacter_apply_of_lieExp_eq _ _ _ _ (s • torusGenerator')
    (by rw [Submodule.coe_smul, lieExp_smul_torusGenerator]), map_smul, root_torusGenerator,
    smul_eq_mul, mul_comm]

/-! ### The rank-one homomorphism -/

/-- *The identity of $`\operatorname{SU}(2)` is the rank-one homomorphism of its root*, with root
vectors $`e_0 = J e_1` and $`e_1`: its differential is the identity, which sends
$`\operatorname{diag}(i, -i)` to the coroot $`\alpha\lor = \operatorname{diag}(i, -i)`. -/
theorem isRankOneMorphism_id :
    IsRankOneMorphism form 𝔱 root (SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 0 1)))
      (SU2.nativeLieEquiv.symm (suTwoEquiv (Pi.single 1 1))) ContMDiffMonoidMorphism.id where
  injective_lieMap := by
    rw [lieMap_id]
    exact Function.injective_id
  torusGenerator_mem := by
    rw [lieMap_id]
    exact torusGenerator_mem_lieSubalgebraOfSubgroup_nativeTorus
  apply_torusGenerator := by
    simp only [lieMap_id, one_apply_eq_self]
    exact root_torusGenerator
  orthogonal_torusGenerator H hH := by
    have hmem : (H : 𝔤) ∈ ℝ ∙ SU2.torusGenerator :=
      toSubmodule_lieSubalgebraOfSubgroup_nativeTorus ▸ H.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have hH' : H = c • torusGenerator' := Subtype.ext hc.symm
    rw [hH', map_smul, root_torusGenerator, smul_eq_mul, mul_eq_zero] at hH
    rw [hH', (hH.resolve_right two_ne_zero), zero_smul, ZeroMemClass.coe_zero, map_zero,
      LinearMap.zero_apply]
  exists_pos_smul := ⟨1, one_pos, by simp, by simp⟩

/-- *Negative control: the trivial homomorphism.* Its kernel is all of $`\operatorname{SU}(2)`,
which is not contained in the center $`\{1, -1\}`. It is not a rank-one homomorphism
({name}`TauCeti.IsRankOneMorphism.ne_one`): its differential sends $`\operatorname{diag}(i, -i)` to
$`0`, where every functional takes the value $`0 \ne 2`. -/
theorem not_ker_one_le_center :
    ¬((1 : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule)
        𝓘(ℝ, SU2.lieAlgebra.toSubmodule) ∞ (GLSpecialUnitary (Fin 2) ℂ)
        (GLSpecialUnitary (Fin 2) ℂ)).toMonoidHom.comp
          (GLSpecialUnitary.continuousMulEquiv (Fin 2) ℂ).symm.toMonoidHom).ker ≤
      Subgroup.center SU2 := fun h ↦
  SU2.ker_le_center_iff.1 h (MonoidHom.ext fun _ ↦ rfl)

/-! ### The half coroot -/

/-- The half coroot $`\operatorname{diag}(i, -i) / 2` pairs with the root to $`1`. -/
theorem root_half_torusGenerator : root ((1 / 2 : ℝ) • torusGenerator') = 1 := by
  rw [map_smul, root_torusGenerator]
  norm_num

/-- *Negative control: the half coroot is not integral.*
$`\exp(2\pi \cdot \operatorname{diag}(i, -i) / 2)` is the matrix $`-1`, so
$`\operatorname{diag}(i, -i) / 2` does not lie in the period lattice $`(2\pi)^{-1} \ker(\exp)`,
unlike the coroot $`\operatorname{diag}(i, -i)`
({name}`ContMDiffMonoidMorphism.lieExp_two_pi_smul_lieMap_torusGenerator`). -/
theorem coe_lieExp_two_pi_smul_half_torusGenerator :
    (((lieExp ((2 * Real.pi) • ((1 / 2 : ℝ) • SU2.torusGenerator)) :
      GLSpecialUnitary (Fin 2) ℂ) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [smul_smul, show 2 * Real.pi * (1 / 2) = Real.pi by ring, lieExp_smul_torusGenerator,
    ← GLSpecialUnitary.coe_continuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply,
    SU2.coe_torusExp_pi]

/-! ### The complex root vectors -/

/-- *Conjugation by the torus multiplies $`E_{12}` by $`e^{2it}`*:
$`\operatorname{diag}(e^{it}, e^{-it})` conjugates the root vector $`E_{12}` of
$`\mathfrak{sl}(2, \mathbb{C})` to $`e^{2it} E_{12}`. -/
theorem torusExp_mul_single_zero_one_mul_inv (t : ℝ) :
    ((SU2.torusExp t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 0 1 1 *
        (((SU2.torusExp t)⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (2 * t * Complex.I) • Matrix.single 0 1 1 := by
  rw [← SU2.torusExp_neg, SU2.coe_torusExp, SU2.coe_torusExp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, ← Complex.exp_add, two_mul, add_mul]

/-- *Conjugation by the torus multiplies $`E_{21}` by $`e^{-2it}`*. -/
theorem torusExp_mul_single_one_zero_mul_inv (t : ℝ) :
    ((SU2.torusExp t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 0 1 *
        (((SU2.torusExp t)⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Complex.exp (-(2 * t * Complex.I)) • Matrix.single 1 0 1 := by
  rw [← SU2.torusExp_neg, SU2.coe_torusExp, SU2.coe_torusExp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, ← Complex.exp_add, two_mul, add_mul]

/-- *$`\operatorname{ad}(H)` has eigenvalue $`2i = i \alpha(H)` on $`E_{12}`*:
$`[\operatorname{diag}(i, -i), E_{12}] = 2i E_{12}`, the derivative at $`t = 0` of
{name}`torusExp_mul_single_zero_one_mul_inv`. -/
theorem lie_torusGenerator_single_zero_one :
    ⁅SU2.toMatrix (SU2.nativeLieEquiv SU2.torusGenerator),
      (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ)⁆ =
      (2 * Complex.I) • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [toMatrix_nativeLieEquiv_torusGenerator, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single, two_mul, sub_eq_add_neg]

/-- *$`\operatorname{ad}(H)` has eigenvalue $`-2i = -i \alpha(H)` on $`E_{21}`*:
$`[\operatorname{diag}(i, -i), E_{21}] = -2i E_{21}`. -/
theorem lie_torusGenerator_single_one_zero :
    ⁅SU2.toMatrix (SU2.nativeLieEquiv SU2.torusGenerator),
      (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ)⁆ =
      (-(2 * Complex.I)) • (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [toMatrix_nativeLieEquiv_torusGenerator, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single, two_mul, sub_eq_add_neg]

end TauCeti.Examples.SpecialUnitaryTwo
