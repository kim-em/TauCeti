/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpringSystem.Tetrahedron.Character
public import TauCeti.Analysis.SpringSystem.Tetrahedron.MatchingStabilizer
import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The decomposition of the displacements of the spring tetrahedron into irreducibles

The symmetric group $`S_4` acts on the displacements $`u \in \mathbb{R}^{12}` of the spring
tetrahedron by $`(\sigma \cdot u)_i = R_{\sigma} u_{\sigma^{-1} i}`
({name}`TauCeti.tetrahedronDisplacementRep`), and its character is
$`1 + \chi_E + 2 \chi_V + \chi_{\operatorname{sgn} \otimes V}`
({name}`TauCeti.char_tetrahedronDisplacementRep_eq`), where $`V` is the standard representation of
$`S_4` and $`E` its two-dimensional irreducible representation. This file constructs the
decomposition itself, as an equivalence of representations

$`1 \oplus E \oplus V \oplus V \oplus (\operatorname{sgn} \otimes V) \simeq \mathbb{R}^{12}`

whose summands are the normal modes of the force matrix $`H`, written in the coordinates
$`u_i = t + A q_i` of {name}`TauCeti.tetrahedronAffineFieldEquiv`:

* the trivial summand is the breathing line $`u_i = a q_i`, the eigenspace of $`H` for $`-8`;
* $`E` is the eigenspace for $`-2`, the span of the matching seeds $`u_i = A_m q_i`, and the summand
  sends a sum-zero vector $`c` on the three perfect matchings to $`\sum_m c_m S_m`;
* the vibrational copy of $`V` is the eigenspace for $`-4`, the span of the vertex seeds
  $`u_i = A_j q_i`, and the summand sends a sum-zero vector $`c` on the four vertices to
  $`\sum_j c_j V_j`;
* the translational copy of $`V` is the space of translations $`u_i = t`, through the frame map
  $`c \mapsto \sum_j c_j q_j` ({name}`TauCeti.tetrahedronStandardEquiv`);
* $`\operatorname{sgn} \otimes V` is the space of infinitesimal rotations
  $`u_i = \omega \times q_i`, again through the frame map.

The translations and the rotations together form the kernel of $`H`. The two copies of $`V` are told
apart by $`H`, which vanishes on translations and is $`-4` on vibrations, and not by Schur's lemma
on their sum, which has no preferred decomposition. The rotations carry the sign twist because a
tetrahedral symmetry $`R_{\sigma}` has determinant $`\operatorname{sgn} \sigma`
({name}`TauCeti.det_tetrahedronSymmetryMatrix`), so it preserves the cross product only up to that
sign:
$`(R_{\sigma} x) \times (R_{\sigma} y) = \operatorname{sgn} \sigma \cdot R_{\sigma} (x \times y)`.

The decomposition is orthogonal for the standard inner product on $`\mathbb{R}^{12}`: distinct
eigenspaces of the symmetric matrix $`H` are orthogonal, and translations are orthogonal to
rotations because the centred vertices sum to zero.

## Main definitions

* {forward}`TauCeti.tetrahedronBreathingMap`, {forward}`TauCeti.tetrahedronMatchingMap`,
  {forward}`TauCeti.tetrahedronVibrationMap`: the intertwining maps from the trivial representation,
  from $`E` and from $`V` onto the eigenspaces of $`H` for $`-8`, $`-2` and $`-4`.
* {forward}`TauCeti.tetrahedronTranslationMap`, {forward}`TauCeti.tetrahedronRotationMap`: the
  intertwining maps from $`\mathbb{R}^3` and from its sign twist onto the translations and the
  infinitesimal rotations.
* {forward}`TauCeti.tetrahedronModeEquiv`: the equivalence of representations
  $`1 \oplus E \oplus V \oplus V \oplus (\operatorname{sgn} \otimes V) \simeq \mathbb{R}^{12}`.

## Main results

* {forward}`TauCeti.range_tetrahedronBreathingMap`, {forward}`TauCeti.range_tetrahedronMatchingMap`,
  {forward}`TauCeti.range_tetrahedronVibrationMap`: the three summands are the eigenspaces of $`H`
  for $`-8`, $`-2` and $`-4`.
* {forward}`TauCeti.range_tetrahedronTranslationMap_sup_range_tetrahedronRotationMap`: the
  translations and the rotations span the kernel of $`H`.
* {forward}`TauCeti.tetrahedronSpringMatrix_mulVec_tetrahedronModeEquiv`: $`H` acts on the five
  summands by $`-8`, $`-2`, $`-4`, $`0` and $`0`.
* {forward}`TauCeti.dotProduct_tetrahedronTranslationMap_tetrahedronRotationMap`: translations are
  orthogonal to rotations; the other summands are orthogonal as distinct eigenspaces of $`H`
  ({name}`TauCeti.dotProduct_eq_zero_of_mem_eigenspace_tetrahedronSpringMatrix`).

## References

* A. Knutson, _Group theory in physics: an example_, tetrahedron handout for Math 261 (Cornell,
  2001), pp. 3–5.
* W. Fulton and J. Harris, _Representation Theory: A First Course_, Springer GTM 129 (1991), §2.3.
-/

public section

open Matrix Equiv Representation LieAlgebra.Orthogonal

namespace TauCeti

/-! ### Translations and infinitesimal rotations -/

/-- *The translations* $`t \mapsto (u_i = t)_i`, the field $`(t, 0)` in the coordinates
$`u_i = t + A q_i`, as an intertwining map from the symmetry representation on $`\mathbb{R}^3`. -/
noncomputable def tetrahedronTranslationMap :
    IntertwiningMap tetrahedronSymmetryRep tetrahedronDisplacementRep :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (tetrahedronAffineFieldEquiv.toLinearMap ∘ₗ LinearMap.inl ℝ _ _) fun σ t ↦ by
      simp [tetrahedronSymmetryRep_apply, tetrahedronDisplacementRep_affineFieldEquiv]

/-- The translation by {lean}`t` is the field $`(t, 0)`. -/
theorem tetrahedronTranslationMap_apply (t : Fin 3 → ℝ) :
    tetrahedronTranslationMap t = tetrahedronAffineFieldEquiv (t, 0) :=
  (rfl)

/-- *The infinitesimal rotations* $`\omega \mapsto (u_i = \omega \times q_i)_i`, the field
$`(0, \hat{\omega})`, as an intertwining map from the sign twist of the symmetry representation on
$`\mathbb{R}^3`: the sign appears because $`R_{\sigma}` preserves the cross product only up to
$`\operatorname{sgn} \sigma`.
-/
noncomputable def tetrahedronRotationMap :
    IntertwiningMap (charTwist (signLinearCharacter ℝ (Fin 4)) tetrahedronSymmetryRep)
      tetrahedronDisplacementRep :=
  (tetrahedronAffineFieldEquiv.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ
      crossProductMatrix ℝ).intertwiningMap_of_isIntertwiningMap _ _ fun σ ω ↦ by
    simp only [charTwist_apply, coe_signLinearCharacter_apply, LinearMap.smul_apply,
      tetrahedronSymmetryRep_apply, map_smul, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      LinearMap.coe_inr, Function.comp_apply, tetrahedronDisplacementRep_affineFieldEquiv,
      mulVec_zero, tetrahedronSymmetryMatrix_mul_crossProductMatrix_mul]
    rw [← map_smul, Prod.smul_mk, smul_zero]

/-- The rotation with angular velocity {lean}`ω` is the field $`(0, \hat{\omega})`. -/
theorem tetrahedronRotationMap_apply (ω : Fin 3 → ℝ) :
    tetrahedronRotationMap ω = tetrahedronAffineFieldEquiv (0, crossProductMatrix ℝ ω) :=
  (rfl)

/-- The rotation with angular velocity {lean}`ω` moves the vertex {lean}`i` by $`\omega \times q_i`.
-/
theorem curry_tetrahedronRotationMap (ω : Fin 3 → ℝ) (i : Fin 4) :
    Function.curry (tetrahedronRotationMap ω) i = ω ⨯₃ tetrahedronCenteredVertex i := by
  ext k
  simp [tetrahedronRotationMap_apply, tetrahedronAffineFieldEquiv_apply, crossProductMatrix_mulVec]

/-- *Translations are orthogonal to rotations*:
$`\sum_i t \cdot (\omega \times q_i) = t \cdot (\omega \times \sum_i q_i) = 0`. -/
theorem dotProduct_tetrahedronTranslationMap_tetrahedronRotationMap (t ω : Fin 3 → ℝ) :
    tetrahedronTranslationMap t ⬝ᵥ tetrahedronRotationMap ω = 0 := by
  have h : ∑ i, t ⬝ᵥ (ω ⨯₃ tetrahedronCenteredVertex i) = 0 := by
    rw [← dotProduct_sum, ← map_sum, sum_tetrahedronCenteredVertex, map_zero, dotProduct_zero]
  rw [← h, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← curry_tetrahedronRotationMap ω i]
  simp [tetrahedronTranslationMap_apply, tetrahedronAffineFieldEquiv_apply]

/-- The translations lie in the kernel of the force matrix. -/
theorem tetrahedronTranslationMap_mem_eigenspace (t : Fin 3 → ℝ) :
    tetrahedronTranslationMap t ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin 0 := by
  rw [tetrahedronTranslationMap_apply, tetrahedronAffineFieldEquiv_mem_eigenspace_zero_iff]
  simp

/-- The infinitesimal rotations lie in the kernel of the force matrix. -/
theorem tetrahedronRotationMap_mem_eigenspace (ω : Fin 3 → ℝ) :
    tetrahedronRotationMap ω ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin 0 := by
  rw [tetrahedronRotationMap_apply, tetrahedronAffineFieldEquiv_mem_eigenspace_zero_iff,
    transpose_crossProductMatrix]

/-- *The translations and the rotations span the kernel of the force matrix*: a field
$`(t, A)` lies in the kernel exactly when $`A` is skew-symmetric, that is $`A = \hat{\omega}`. -/
theorem range_tetrahedronTranslationMap_sup_range_tetrahedronRotationMap :
    LinearMap.range tetrahedronTranslationMap.toLinearMap ⊔
        LinearMap.range tetrahedronRotationMap.toLinearMap =
      Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin 0 := by
  refine le_antisymm (sup_le ?_ ?_) fun u hu ↦ ?_
  · rintro _ ⟨t, rfl⟩
    exact tetrahedronTranslationMap_mem_eigenspace t
  · rintro _ ⟨ω, rfl⟩
    exact tetrahedronRotationMap_mem_eigenspace ω
  obtain ⟨⟨t, A⟩, rfl⟩ := tetrahedronAffineFieldEquiv.surjective u
  rw [tetrahedronAffineFieldEquiv_mem_eigenspace_zero_iff] at hu
  obtain ⟨ω, hω⟩ := (soThreeEquiv ℝ).surjective ⟨A, (mem_so (A := A)).2 hu⟩
  have hA : crossProductMatrix ℝ ω = A := (coe_soThreeEquiv ω).symm.trans (congrArg Subtype.val hω)
  refine Submodule.mem_sup.2 ⟨_, ⟨t, rfl⟩, _, ⟨ω, rfl⟩, ?_⟩
  rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply,
    tetrahedronTranslationMap_apply, tetrahedronRotationMap_apply, hA, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

/-! ### The breathing mode -/

/-- *The breathing line* $`a \mapsto (u_i = a q_i)_i`, as an intertwining map from the trivial
representation. -/
noncomputable def tetrahedronBreathingMap :
    IntertwiningMap (trivial ℝ (Perm (Fin 4)) ℝ) tetrahedronDisplacementRep :=
  (LinearMap.toSpanSingleton ℝ _ tetrahedronBreathingMode).intertwiningMap_of_isIntertwiningMap
    _ _ fun σ a ↦ by simp [tetrahedronDisplacementRep_breathingMode]

/-- The breathing map sends {lean}`a` to {lean}`a` times the breathing mode. -/
theorem tetrahedronBreathingMap_apply (a : ℝ) :
    tetrahedronBreathingMap a = a • tetrahedronBreathingMode :=
  (rfl)

/-- The breathing line lies in the eigenspace of the force matrix for $`-8`. -/
theorem tetrahedronBreathingMap_mem_eigenspace (a : ℝ) :
    tetrahedronBreathingMap a ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-8) :=
  Submodule.smul_mem _ a tetrahedronBreathingMode_mem_eigenspace

/-- *The breathing line is the eigenspace of the force matrix for $`-8`.* -/
theorem range_tetrahedronBreathingMap :
    LinearMap.range tetrahedronBreathingMap.toLinearMap =
      Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-8) := by
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨a, rfl⟩
    exact tetrahedronBreathingMap_mem_eigenspace a
  obtain ⟨⟨t, A⟩, rfl⟩ := tetrahedronAffineFieldEquiv.surjective u
  obtain ⟨rfl, a, rfl⟩ := (tetrahedronAffineFieldEquiv_mem_eigenspace_neg_eight_iff t A).1 hu
  refine ⟨a, ?_⟩
  rw [IntertwiningMap.toLinearMap_apply, tetrahedronBreathingMap_apply,
    tetrahedronBreathingMode_def, ← map_smul, Prod.smul_mk, smul_zero]

/-! ### The vibrational copy of the standard representation -/

/-- *The vibrational copy of $`V`*: a sum-zero vector $`c` on the four vertices goes to the
combination $`\sum_j c_j V_j` of the vibration seeds $`(V_j)_i = A_j q_i`, which the symmetries
permute as they permute the vertices. -/
noncomputable def tetrahedronVibrationMap :
    IntertwiningMap (standardRepresentation ℝ (Fin 4)) tetrahedronDisplacementRep :=
  (augmentationLinearCombination ℝ (Perm (Fin 4))
      tetrahedronVibrationSeed).intertwiningMap_of_isIntertwiningMap _ _ fun σ v ↦ by
    simp only [augmentationLinearCombination_apply, coe_standardRepresentation_apply,
      coeff_ofMulAction, map_sum, map_smul, tetrahedronDisplacementRep_vibrationSeed]
    rw [← Equiv.sum_comp σ]
    simp [Perm.smul_def]

/-- The vibrational copy of $`V` sends $`c` to $`\sum_j c_j V_j`. -/
theorem tetrahedronVibrationMap_apply
    (v : (augmentationSubrepresentation ℝ (Perm (Fin 4)) (Fin 4)).toSubmodule) :
    tetrahedronVibrationMap v =
      ∑ j, (v : MonoidAlgebra ℝ (Fin 4)).coeff j • tetrahedronVibrationSeed j :=
  augmentationLinearCombination_apply _ v

/-- *The vibrational copy of $`V` is the eigenspace of the force matrix for $`-4`.* -/
theorem range_tetrahedronVibrationMap :
    LinearMap.range tetrahedronVibrationMap.toLinearMap =
      Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-4) := by
  rw [← span_range_tetrahedronVibrationSeed]
  exact range_augmentationLinearCombination (by norm_num) sum_tetrahedronVibrationSeed

/-- The vibrational copy of $`V` lies in the eigenspace of the force matrix for $`-4`. -/
theorem tetrahedronVibrationMap_mem_eigenspace
    (v : (augmentationSubrepresentation ℝ (Perm (Fin 4)) (Fin 4)).toSubmodule) :
    tetrahedronVibrationMap v ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-4) :=
  range_tetrahedronVibrationMap ▸ LinearMap.mem_range_self _ v

/-! ### The two-dimensional summand -/

/-- *The summand $`E`*: a sum-zero vector $`c` on the three perfect matchings goes to the
combination $`\sum_m c_m S_m` of the matching seeds $`(S_m)_i = A_m q_i`, which the symmetries
permute as they permute the matchings. -/
noncomputable def tetrahedronMatchingMap :
    IntertwiningMap (symmetricGroupFourTwoDimensionalRepresentation ℝ)
      tetrahedronDisplacementRep :=
  (augmentationLinearCombination ℝ (Perm (Fin 3))
      tetrahedronMatchingSeed).intertwiningMap_of_isIntertwiningMap _ _ fun σ v ↦ by
    simp only [augmentationLinearCombination_apply,
      symmetricGroupFourTwoDimensionalRepresentation_apply, coe_standardRepresentation_apply,
      coeff_ofMulAction, map_sum, map_smul, tetrahedronDisplacementRep_matchingSeed]
    rw [← Equiv.sum_comp (symmetricGroupFourMatchingHom σ)]
    simp [Perm.smul_def]

/-- The summand $`E` sends $`c` to $`\sum_m c_m S_m`. -/
theorem tetrahedronMatchingMap_apply
    (v : (augmentationSubrepresentation ℝ (Perm (Fin 3)) (Fin 3)).toSubmodule) :
    tetrahedronMatchingMap v =
      ∑ m, (v : MonoidAlgebra ℝ (Fin 3)).coeff m • tetrahedronMatchingSeed m :=
  augmentationLinearCombination_apply _ v

/-- *The summand $`E` is the eigenspace of the force matrix for $`-2`.* -/
theorem range_tetrahedronMatchingMap :
    LinearMap.range tetrahedronMatchingMap.toLinearMap =
      Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-2) := by
  rw [← span_range_tetrahedronMatchingSeed]
  exact range_augmentationLinearCombination (by norm_num) sum_tetrahedronMatchingSeed

/-- The summand $`E` lies in the eigenspace of the force matrix for $`-2`. -/
theorem tetrahedronMatchingMap_mem_eigenspace
    (v : (augmentationSubrepresentation ℝ (Perm (Fin 3)) (Fin 3)).toSubmodule) :
    tetrahedronMatchingMap v ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin (-2) :=
  range_tetrahedronMatchingMap ▸ LinearMap.mem_range_self _ v

/-! ### The decomposition -/

/-- The translational copy of $`V`, through the frame map $`c \mapsto \sum_j c_j q_j`. -/
private noncomputable abbrev tetrahedronStandardTranslationMap :
    IntertwiningMap (standardRepresentation ℝ (Fin 4)) tetrahedronDisplacementRep :=
  tetrahedronTranslationMap.comp tetrahedronStandardEquiv.toIntertwiningMap

/-- The rotations as the sign twist of $`V`, through the frame map $`c \mapsto \sum_j c_j q_j`. -/
private noncomputable abbrev tetrahedronStandardRotationMap :
    IntertwiningMap (charTwist (signLinearCharacter ℝ (Fin 4)) (standardRepresentation ℝ (Fin 4)))
      tetrahedronDisplacementRep :=
  tetrahedronRotationMap.comp
    (IntertwiningMap.charTwistLinearEquiv _ tetrahedronStandardEquiv.toIntertwiningMap)

/-- The sum of the five summands, as a linear map. -/
private noncomputable abbrev tetrahedronModeMap :
    (ℝ × (augmentationSubrepresentation ℝ (Perm (Fin 3)) (Fin 3)).toSubmodule ×
      (augmentationSubrepresentation ℝ (Perm (Fin 4)) (Fin 4)).toSubmodule ×
      (augmentationSubrepresentation ℝ (Perm (Fin 4)) (Fin 4)).toSubmodule ×
      (augmentationSubrepresentation ℝ (Perm (Fin 4)) (Fin 4)).toSubmodule) →ₗ[ℝ]
      (Fin 4 × Fin 3 → ℝ) :=
  tetrahedronBreathingMap.toLinearMap.coprod <| tetrahedronMatchingMap.toLinearMap.coprod <|
    tetrahedronVibrationMap.toLinearMap.coprod <|
      tetrahedronStandardTranslationMap.toLinearMap.coprod
        tetrahedronStandardRotationMap.toLinearMap

private theorem tetrahedronModeMap_surjective : Function.Surjective tetrahedronModeMap := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← sup_eigenspace_tetrahedronSpringMatrix_eq_top,
    ← range_tetrahedronTranslationMap_sup_range_tetrahedronRotationMap,
    ← range_tetrahedronMatchingMap, ← range_tetrahedronVibrationMap,
    ← range_tetrahedronBreathingMap]
  refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨(0, 0, 0, tetrahedronStandardEquiv.symm t, 0), by simp⟩
  · rintro _ ⟨ω, rfl⟩
    exact ⟨(0, 0, 0, 0, tetrahedronStandardEquiv.symm ω), by simp⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨(0, c, 0, 0, 0), by simp⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨(0, 0, c, 0, 0), by simp⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨(a, 0, 0, 0, 0), by simp⟩

private theorem tetrahedronModeMap_bijective : Function.Bijective tetrahedronModeMap := by
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2
    tetrahedronModeMap_surjective, tetrahedronModeMap_surjective⟩
  simp [Module.finrank_prod]

/-- *The decomposition of the displacements of the spring tetrahedron into irreducibles*, the
equivalence of representations
$`1 \oplus E \oplus V \oplus V \oplus (\operatorname{sgn} \otimes V) \simeq \mathbb{R}^{12}` sending
$`(a, c, c', c'', c''')` to the sum of the breathing mode $`a q_i`, the combination
$`\sum_m c_m S_m` of matching seeds, the combination $`\sum_j c'_j V_j` of vibration seeds, the
translation by $`\sum_j c''_j q_j` and the rotation with angular velocity $`\sum_j c'''_j q_j`. -/
noncomputable def tetrahedronModeEquiv :
    ((trivial ℝ (Perm (Fin 4)) ℝ).prod <| (symmetricGroupFourTwoDimensionalRepresentation ℝ).prod <|
      (standardRepresentation ℝ (Fin 4)).prod <| (standardRepresentation ℝ (Fin 4)).prod <|
        charTwist (signLinearCharacter ℝ (Fin 4)) (standardRepresentation ℝ (Fin 4))).Equiv
      tetrahedronDisplacementRep :=
  .mk (LinearEquiv.ofBijective tetrahedronModeMap tetrahedronModeMap_bijective) fun σ ↦
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.ofBijective_apply, LinearMap.coprod_apply, prod_apply_apply,
        IntertwiningMap.toLinearMap_apply, IntertwiningMap.isIntertwining, map_add]

/-- The decomposition sends $`(a, c, c', c'', c''')` to the sum of the images of its five
components. -/
theorem tetrahedronModeEquiv_apply (a : ℝ)
    (c : (augmentationSubrepresentation ℝ (Perm (Fin 3)) (Fin 3)).toSubmodule)
    (c' c'' c''' : (augmentationSubrepresentation ℝ (Perm (Fin 4)) (Fin 4)).toSubmodule) :
    tetrahedronModeEquiv (a, c, c', c'', c''') =
      tetrahedronBreathingMap a + tetrahedronMatchingMap c + tetrahedronVibrationMap c' +
        tetrahedronTranslationMap (tetrahedronStandardEquiv c'') +
          tetrahedronRotationMap (tetrahedronStandardEquiv c''') := by
  simp [tetrahedronModeEquiv, add_assoc]

/-- *The force matrix is diagonal in the decomposition*: it acts on the breathing line by $`-8`,
on $`E` by $`-2`, on the vibrational copy of $`V` by $`-4`, and kills the translations and the
rotations. -/
theorem tetrahedronSpringMatrix_mulVec_tetrahedronModeEquiv (a : ℝ)
    (c : (augmentationSubrepresentation ℝ (Perm (Fin 3)) (Fin 3)).toSubmodule)
    (c' c'' c''' : (augmentationSubrepresentation ℝ (Perm (Fin 4)) (Fin 4)).toSubmodule) :
    tetrahedronSpringMatrix *ᵥ tetrahedronModeEquiv (a, c, c', c'', c''') =
      tetrahedronModeEquiv ((-8 : ℝ) • a, (-2 : ℝ) • c, (-4 : ℝ) • c', 0, 0) := by
  have hmem {μ : ℝ} {u : Fin 4 × Fin 3 → ℝ}
      (hu : u ∈ Module.End.eigenspace tetrahedronSpringMatrix.mulVecLin μ) :
      tetrahedronSpringMatrix *ᵥ u = μ • u := by
    rwa [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hu
  rw [tetrahedronModeEquiv_apply, tetrahedronModeEquiv_apply, mulVec_add, mulVec_add, mulVec_add,
    mulVec_add, hmem (tetrahedronBreathingMap_mem_eigenspace a),
    hmem (tetrahedronMatchingMap_mem_eigenspace c),
    hmem (tetrahedronVibrationMap_mem_eigenspace c'),
    hmem (tetrahedronTranslationMap_mem_eigenspace _),
    hmem (tetrahedronRotationMap_mem_eigenspace _)]
  simp [← map_smul]

end TauCeti
