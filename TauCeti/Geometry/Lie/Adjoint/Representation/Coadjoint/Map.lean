/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Invariance
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.GroupTheory.QuotientGroup.Congr
public import TauCeti.RepresentationTheory.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Coadjoint orbits along homomorphisms and through central covers

Let $`\varphi : K \to G` be a homomorphism of Lie groups with differential
$`d\varphi : \mathfrak{k} \to \mathfrak{g}` at the identity ({name}`MonoidHom.groupLieAlgebraMap`).
Pulling functionals back along $`d\varphi`, $`\nu \mapsto \nu \circ d\varphi`, intertwines the
coadjoint representations:

$`\operatorname{Ad}^*_k(\nu \circ d\varphi) = (\operatorname{Ad}^*_{\varphi(k)} \nu) \circ d\varphi`

({forward}`MonoidHom.coadjointRepresentation_comp_groupLieAlgebraMap`). This file draws the
consequences for coadjoint orbits and stabilizers, aimed at homomorphisms $`\varphi` whose
differential is bijective. For finite-dimensional Lie groups with connected target such a
homomorphism is a covering map
({name (scope := "TauCeti.Geometry.Lie.Covering")}`ContMDiffMonoidMorphism.isCoveringMap_of_lieMap_bijective`).
Such a $`\varphi` identifies $`\mathfrak{k}` with $`\mathfrak{g}`, and
$`\nu \mapsto \nu \circ d\varphi` identifies $`\mathfrak{g}^*` with $`\mathfrak{k}^*`.

* If $`\varphi` is surjective, the $`K`-orbit of $`\nu \circ d\varphi` is the image of the
  $`G`-orbit of $`\nu` ({forward}`MonoidHom.range_coadjointRepresentation_comp_groupLieAlgebraMap`),
  and when moreover $`d\varphi` is surjective two pulled-back functionals lie in one $`K`-orbit
  exactly when the functionals lie in one $`G`-orbit
  ({forward}`MonoidHom.exists_coadjointRepresentation_comp_groupLieAlgebraMap_eq_iff`). So a
  surjective cover has the same coadjoint orbits as its base.
* If $`d\varphi` is surjective, the coadjoint stabilizer of $`\nu \circ d\varphi` is the preimage of
  that of $`\nu`, $`K_{\nu \circ d\varphi} = \varphi^{-1}(G_{\nu})`
  ({forward}`MonoidHom.stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap`). So
  $`[k] \mapsto [\varphi k]` is a well-defined injective map
  $`K / K_{\nu \circ d\varphi} \to G / G_{\nu}` of coadjoint orbits
  ({forward}`MonoidHom.coadjointOrbitQuotientMap`,
  {forward}`MonoidHom.injective_coadjointOrbitQuotientMap`), the coset-space map
  {name}`TauCeti.QuotientGroup.mapComap` of $`\varphi`. It is equivariant along $`\varphi`
  ({forward}`MonoidHom.coadjointOrbitQuotientMap_smul`), intertwines the orbit maps into
  $`\mathfrak{k}^*` and $`\mathfrak{g}^*`
  ({forward}`MonoidHom.orbitMap_coadjointOrbitQuotientMap_comp_groupLieAlgebraMap`), and is
  surjective exactly when $`\varphi` meets every coset of $`G_{\nu}`
  ({forward}`MonoidHom.surjective_coadjointOrbitQuotientMap_iff`), for instance when $`\varphi` is
  surjective.
* If $`d\varphi` is injective, the kernel of $`\varphi` acts trivially on $`\mathfrak{k}^*`
  ({forward}`MonoidHom.coadjointRepresentation_eq_one_of_mem_ker`), so it lies in every coadjoint
  stabilizer ({forward}`MonoidHom.ker_le_stabilizer_coadjointRepresentation`). For connected $`K`
  this kernel is central
  ({name (scope := "TauCeti.Geometry.Lie.Subgroup.Center")}`MonoidHom.ker_le_center_of_injective_groupLieAlgebraMap`).

Hence for a surjective cover $`K \to G = K / \Gamma` with discrete central kernel $`\Gamma`, the
coadjoint orbit of $`K` through $`\nu \circ d\varphi` is the image of the coadjoint orbit of $`G`
through $`\nu`, and its isotropy group $`K_{\nu \circ d\varphi} = \varphi^{-1}(G_{\nu})` contains
$`\Gamma`. Passing to the cover thus changes neither the orbits nor, up to the central factor
$`\Gamma` in every isotropy group, their homogeneous models $`K / K_{\nu \circ d\varphi}` and
$`G / G_{\nu}`. At the level of Lie algebras, for a smooth homomorphism with surjective differential
the infinitesimal stabilizers correspond,
$`\mathfrak{k}_{\nu \circ d\varphi} = d\varphi^{-1}(\mathfrak{g}_{\nu})`
({forward}`ContMDiffMonoidMorphism.lieAnnihilator_comp_groupLieAlgebraMap`), and
$`[\xi] \mapsto [d\varphi(\xi)]` is a symplectomorphism of the algebraic tangent models of the two
orbits for their Kirillov–Kostant–Souriau forms
({forward}`ContMDiffMonoidMorphism.isSymplectomorphism_quotientLieAnnihilatorEquiv_groupLieAlgebraLieHom`).
The standard example is the double cover $`\operatorname{SU}(2) \to \operatorname{SO}(3)`, whose
coadjoint orbits are the same spheres, while their isotropy groups differ by the kernel
$`\{\pm 1\}`.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Sections 1.1–1.2.
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  §14.1–14.3 (coadjoint orbits and their symplectic structure).
-/

public section

noncomputable section

open Module
open scoped ContDiff

namespace MonoidHom

open TauCeti TauCeti.Lie

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
  {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]
  [LieGroup J 1 K]
  (φ : K →* G)

/-- *Pullback along a homomorphism intertwines the coadjoint representations.* For
{lean}`φ : K →* G` with differential $`d\varphi` at the identity,
$`\operatorname{Ad}^*_k(\nu \circ d\varphi) = (\operatorname{Ad}^*_{\varphi(k)} \nu) \circ d\varphi`.
-/
@[simp]
theorem coadjointRepresentation_comp_groupLieAlgebraMap (k : K)
    (ν : Dual 𝕜 (GroupLieAlgebra I G)) :
    coadjointRepresentation 𝕜 J K k (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) =
      (coadjointRepresentation 𝕜 I G (φ k) ν).comp (φ.groupLieAlgebraMap J I).toLinearMap := by
  ext ξ
  have hAd := φ.groupLieAlgebraMap_adjointContinuousLinearMap (I := I) (J := J) k⁻¹ ξ
  rw [map_inv] at hAd
  simp only [LinearMap.comp_apply, coadjointRepresentation_apply, ContinuousLinearMap.coe_coe, hAd]

/-- *Coadjoint orbits of a surjective homomorphism.* If {lean}`φ : K →* G` is surjective, the
coadjoint orbit of $`\nu \circ d\varphi` under {lean}`K` is the image of the coadjoint orbit of
{lean}`ν` under {lean}`G` by the pullback $`\nu' \mapsto \nu' \circ d\varphi`. -/
theorem range_coadjointRepresentation_comp_groupLieAlgebraMap (hφ : Function.Surjective φ)
    (ν : Dual 𝕜 (GroupLieAlgebra I G)) :
    Set.range (fun k : K ↦
        coadjointRepresentation 𝕜 J K k (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)) =
      (fun ν' : Dual 𝕜 (GroupLieAlgebra I G) ↦ ν'.comp (φ.groupLieAlgebraMap J I).toLinearMap) ''
        Set.range (fun g : G ↦ coadjointRepresentation 𝕜 I G g ν) := by
  rw [← Set.range_comp, ← hφ.range_comp]
  congr 1
  funext k
  exact φ.coadjointRepresentation_comp_groupLieAlgebraMap k ν

/-- *A surjective homomorphism with surjective differential has the same coadjoint orbits.* The
pullbacks $`\nu_1 \circ d\varphi` and $`\nu_2 \circ d\varphi` lie in one coadjoint orbit of
{lean}`K` exactly when {lean}`ν₁` and {lean}`ν₂` lie in one coadjoint orbit of {lean}`G`. -/
theorem exists_coadjointRepresentation_comp_groupLieAlgebraMap_eq_iff
    (hφ : Function.Surjective φ) (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I))
    {ν₁ ν₂ : Dual 𝕜 (GroupLieAlgebra I G)} :
    (∃ k : K, coadjointRepresentation 𝕜 J K k (ν₁.comp (φ.groupLieAlgebraMap J I).toLinearMap) =
        ν₂.comp (φ.groupLieAlgebraMap J I).toLinearMap) ↔
      ∃ g : G, coadjointRepresentation 𝕜 I G g ν₁ = ν₂ := by
  -- Pulling back along the surjective `dφ` is injective.
  have hinj : Function.Injective fun ν : Dual 𝕜 (GroupLieAlgebra I G) ↦
      ν.comp (φ.groupLieAlgebraMap J I).toLinearMap :=
    LinearMap.dualMap_injective_of_surjective (f := (φ.groupLieAlgebraMap J I).toLinearMap) hdφ
  simp only [coadjointRepresentation_comp_groupLieAlgebraMap, hinj.eq_iff]
  exact (hφ.exists (p := fun g ↦ coadjointRepresentation 𝕜 I G g ν₁ = ν₂)).symm

/-- *Coadjoint stabilizers along a homomorphism with surjective differential.* If $`d\varphi` is
surjective, the coadjoint stabilizer of $`\nu \circ d\varphi` in {lean}`K` is the preimage under
{lean}`φ` of the coadjoint stabilizer of {lean}`ν` in {lean}`G`:
$`K_{\nu \circ d\varphi} = \varphi^{-1}(G_{\nu})`. -/
theorem stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap
    (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I)) (ν : Dual 𝕜 (GroupLieAlgebra I G)) :
    (coadjointRepresentation 𝕜 J K).stabilizer (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) =
      ((coadjointRepresentation 𝕜 I G).stabilizer ν).comap φ := by
  -- Pulling back along the surjective `dφ` is injective.
  have hinj : Function.Injective fun ν : Dual 𝕜 (GroupLieAlgebra I G) ↦
      ν.comp (φ.groupLieAlgebraMap J I).toLinearMap :=
    LinearMap.dualMap_injective_of_surjective (f := (φ.groupLieAlgebraMap J I).toLinearMap) hdφ
  ext k
  simp only [Subgroup.mem_comap, Representation.mem_stabilizer,
    coadjointRepresentation_comp_groupLieAlgebraMap, hinj.eq_iff]

/-- *The kernel of a homomorphism with injective differential acts trivially on $`\mathfrak{k}^*`.*
-/
theorem coadjointRepresentation_eq_one_of_mem_ker
    (hdφ : Function.Injective (φ.groupLieAlgebraMap J I)) {k : K} (hk : k ∈ φ.ker) :
    coadjointRepresentation 𝕜 J K k = 1 := by
  ext ν ξ
  rw [coadjointRepresentation_apply,
    φ.adjointContinuousLinearMap_eq_id_of_mem_ker hdφ (inv_mem hk), ContinuousLinearMap.id_apply,
    one_apply_eq_self]

/-- *The kernel of a homomorphism with injective differential lies in every coadjoint
stabilizer.* -/
theorem ker_le_stabilizer_coadjointRepresentation
    (hdφ : Function.Injective (φ.groupLieAlgebraMap J I)) (ν : Dual 𝕜 (GroupLieAlgebra J K)) :
    φ.ker ≤ (coadjointRepresentation 𝕜 J K).stabilizer ν := fun _ hk ↦ by
  rw [Representation.mem_stabilizer, φ.coadjointRepresentation_eq_one_of_mem_ker hdφ hk,
    one_apply_eq_self]

/-! ### The induced map of coadjoint orbits -/

variable (hdφ : Function.Surjective (φ.groupLieAlgebraMap J I)) (ν : Dual 𝕜 (GroupLieAlgebra I G))

/-- *The map of coadjoint orbits induced by a homomorphism.* For {lean}`φ : K →* G` with surjective
differential $`d\varphi` at the identity, the map $`[k] \mapsto [\varphi k]` from the coadjoint
orbit $`K / K_{\nu \circ d\varphi}` of $`\nu \circ d\varphi` to the coadjoint orbit $`G / G_{\nu}`
of {lean}`ν`. It is the coset-space map {name}`TauCeti.QuotientGroup.mapComap` of {lean}`φ`, read
through $`K_{\nu \circ d\varphi} = \varphi^{-1}(G_{\nu})`
({name}`MonoidHom.stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap`). -/
def coadjointOrbitQuotientMap :
    K ⧸ (coadjointRepresentation 𝕜 J K).stabilizer (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) →
      G ⧸ (coadjointRepresentation 𝕜 I G).stabilizer ν :=
  QuotientGroup.mapComap φ _ ∘
    Subgroup.quotientEquivOfEq (φ.stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap hdφ ν)

/-- The induced map of coadjoint orbits sends the coset of {lean}`k` to the coset of {lean}`φ k`. -/
@[simp]
theorem coadjointOrbitQuotientMap_mk (k : K) :
    φ.coadjointOrbitQuotientMap hdφ ν (k : K ⧸ (coadjointRepresentation 𝕜 J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)) =
      (φ k : G ⧸ (coadjointRepresentation 𝕜 I G).stabilizer ν) := by
  rw [coadjointOrbitQuotientMap, Function.comp_apply, Subgroup.quotientEquivOfEq_mk,
    QuotientGroup.mapComap_mk]

/-- The induced map of coadjoint orbits composed with the projection of {lean}`K` is the projection
of {lean}`G` composed with {lean}`φ`. -/
@[simp]
theorem coadjointOrbitQuotientMap_comp_mk :
    φ.coadjointOrbitQuotientMap hdφ ν ∘ (QuotientGroup.mk : K → K ⧸
        (coadjointRepresentation 𝕜 J K).stabilizer
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)) =
      (QuotientGroup.mk : G → G ⧸ (coadjointRepresentation 𝕜 I G).stabilizer ν) ∘ φ :=
  funext fun k ↦ φ.coadjointOrbitQuotientMap_mk hdφ ν k

/-- *The induced map of coadjoint orbits is equivariant along {lean}`φ`:*
$`[\varphi(k k')] = \varphi(k) \cdot [\varphi(k')]`.
-/
@[simp]
theorem coadjointOrbitQuotientMap_smul (k : K)
    (x : K ⧸ (coadjointRepresentation 𝕜 J K).stabilizer
      (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)) :
    φ.coadjointOrbitQuotientMap hdφ ν (k • x) = φ k • φ.coadjointOrbitQuotientMap hdφ ν x := by
  induction x using QuotientGroup.induction_on with
  | H a => exact QuotientGroup.mapComap_smul φ ((coadjointRepresentation 𝕜 I G).stabilizer ν) k a

/-- *The induced map intertwines the orbit maps.* The image in $`\mathfrak{k}^*` of a point
{lean}`x` of the coadjoint orbit of $`\nu \circ d\varphi` is the pullback along $`d\varphi` of the
image in $`\mathfrak{g}^*` of its image in the coadjoint orbit of {lean}`ν`:
$`\operatorname{Ad}^*_k(\nu \circ d\varphi) = (\operatorname{Ad}^*_{\varphi(k)} \nu) \circ d\varphi`.
-/
@[simp]
theorem orbitMap_coadjointOrbitQuotientMap_comp_groupLieAlgebraMap
    (x : K ⧸ (coadjointRepresentation 𝕜 J K).stabilizer
      (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)) :
    ((coadjointRepresentation 𝕜 I G).orbitMap ν (φ.coadjointOrbitQuotientMap hdφ ν x)).comp
        (φ.groupLieAlgebraMap J I).toLinearMap =
      (coadjointRepresentation 𝕜 J K).orbitMap
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) x := by
  induction x using QuotientGroup.induction_on with
  | H k => simp only [coadjointOrbitQuotientMap_mk, Representation.orbitMap_mk,
      coadjointRepresentation_comp_groupLieAlgebraMap]

/-- *The induced map of coadjoint orbits is injective*, since $`K_{\nu \circ d\varphi}` is the full
preimage $`\varphi^{-1}(G_{\nu})`. -/
theorem injective_coadjointOrbitQuotientMap :
    Function.Injective (φ.coadjointOrbitQuotientMap hdφ ν) :=
  (QuotientGroup.injective_mapComap φ _).comp (Subgroup.quotientEquivOfEq _).injective

/-- *The induced map of coadjoint orbits is surjective exactly when {lean}`φ` meets every coset of
$`G_{\nu}`*, as it does for instance when {lean}`φ` is surjective. -/
theorem surjective_coadjointOrbitQuotientMap_iff :
    Function.Surjective (φ.coadjointOrbitQuotientMap hdφ ν) ↔
      Function.Surjective
        ((QuotientGroup.mk : G → G ⧸ (coadjointRepresentation 𝕜 I G).stabilizer ν) ∘ φ) :=
  ((Subgroup.quotientEquivOfEq _).surjective.of_comp_iff _).trans
    (QuotientGroup.surjective_mapComap_iff φ _)

/-- *Bijectivity of the induced map of coadjoint orbits.* If {lean}`φ` has surjective differential
and meets every coset of $`G_{\nu}`, for instance if {lean}`φ` is surjective, then the induced map
of coadjoint orbits is a bijection. -/
theorem bijective_coadjointOrbitQuotientMap
    (hφ : Function.Surjective
      ((QuotientGroup.mk : G → G ⧸ (coadjointRepresentation 𝕜 I G).stabilizer ν) ∘ φ)) :
    Function.Bijective (φ.coadjointOrbitQuotientMap hdφ ν) := by
  rw [coadjointOrbitQuotientMap, ← QuotientGroup.coe_congrComapOfSurjectiveMk φ _ hφ]
  exact (QuotientGroup.congrComapOfSurjectiveMk φ _ hφ).bijective.comp
    (Subgroup.quotientEquivOfEq _).bijective

end General

end MonoidHom

namespace ContMDiffMonoidMorphism

open TauCeti TauCeti.Lie

section Real

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J ∞ K]
  (φ : ContMDiffMonoidMorphism J I ∞ K G)

/-- *Infinitesimal coadjoint stabilizers along a homomorphism with surjective differential.* The
infinitesimal stabilizer of $`\nu \circ d\varphi` in $`\mathfrak{k}` is the preimage under
$`d\varphi` of that of {lean}`ν` in $`\mathfrak{g}`:
$`\mathfrak{k}_{\nu \circ d\varphi} = d\varphi^{-1}(\mathfrak{g}_{\nu})`. -/
theorem lieAnnihilator_comp_groupLieAlgebraMap
    (hdφ : Function.Surjective (φ.toMonoidHom.groupLieAlgebraMap J I))
    (ν : Dual ℝ (GroupLieAlgebra I G)) :
    lieAnnihilator ℝ (GroupLieAlgebra J K)
        (ν.comp (φ.toMonoidHom.groupLieAlgebraMap J I).toLinearMap) =
      (lieAnnihilator ℝ (GroupLieAlgebra I G) ν).comap φ.groupLieAlgebraLieHom :=
  Dual.lieAnnihilator_eq_comap (by rwa [coe_groupLieAlgebraLieHom])
    (by rw [toLinearMap_groupLieAlgebraLieHom])

/-- *The Kirillov–Kostant–Souriau forms of a homomorphism with surjective differential agree.* The
equivalence $`[\xi] \mapsto [d\varphi(\xi)]` from the algebraic tangent model
$`\mathfrak{k} / \mathfrak{k}_{\nu \circ d\varphi}` of the coadjoint orbit of {lean}`K` through
$`\nu \circ d\varphi` to the algebraic tangent model $`\mathfrak{g} / \mathfrak{g}_{\nu}` of the
coadjoint orbit of {lean}`G` through {lean}`ν` is a symplectomorphism of their
Kirillov–Kostant–Souriau forms. -/
theorem isSymplectomorphism_quotientLieAnnihilatorEquiv_groupLieAlgebraLieHom
    (hdφ : Function.Surjective (φ.toMonoidHom.groupLieAlgebraMap J I))
    (ν : Dual ℝ (GroupLieAlgebra I G)) :
    SymplecticForm.IsSymplectomorphism
      (Dual.kksSymplecticForm (ν.comp (φ.toMonoidHom.groupLieAlgebraMap J I).toLinearMap))
      ν.kksSymplecticForm
      (Dual.quotientLieAnnihilatorEquiv (f := φ.groupLieAlgebraLieHom)
        (ν := ν.comp (φ.toMonoidHom.groupLieAlgebraMap J I).toLinearMap) ν
        (by rwa [coe_groupLieAlgebraLieHom]) (by rw [toLinearMap_groupLieAlgebraLieHom])) :=
  Dual.isSymplectomorphism_quotientLieAnnihilatorEquiv _ _ _

end Real

end ContMDiffMonoidMorphism
