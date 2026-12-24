/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map
public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit

import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import scripts.DocRoles

set_option doc.verso true

/-!
# Coadjoint orbits along homomorphisms of Lie groups

Let $`\varphi`, from $`K` to $`G`, be a homomorphism of real Lie groups with finite-dimensional
boundaryless models, with differential $`d\varphi : \mathfrak{k} \to \mathfrak{g}` at the identity
({name}`MonoidHom.groupLieAlgebraMap`), and let $`\nu \in \mathfrak{g}^*`. When $`d\varphi` is
surjective, $`\varphi` induces the injective map of coadjoint orbits

$`\Phi : K / K_{\nu \circ d\varphi} \to G / G_{\nu}`, $`[k] \mapsto [\varphi k]`

({name}`MonoidHom.coadjointOrbitQuotientMap`, in
{module}`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map`), well defined because
$`K_{\nu \circ d\varphi} = \varphi^{-1}(G_{\nu})`. This file upgrades it to a map of the homogeneous
symplectic manifolds of {module}`TauCeti.Geometry.Symplectic.Coadjoint.Orbit`.

*Along a homomorphism.* The map $`\Phi` is smooth, it pulls the Kirillov–Kostant–Souriau form
$`\omega_{\nu}` back to $`\omega_{\nu \circ d\varphi}`, and it is a local diffeomorphism. No
smoothness of $`\varphi` is assumed. The differential $`d\varphi` is by definition zero when
$`\varphi` is not differentiable at the identity. So when $`\mathfrak{g} \ne 0`, the surjectivity of
$`d\varphi` makes $`\varphi` differentiable at the identity, hence continuous, hence smooth
({name}`TauCeti.Lie.contMDiff_of_surjective_groupLieAlgebraMap`). The form identity is then checked
on $`K`: the KKS form is characterized by its pullback to the group
({name}`Module.Dual.eq_coadjointOrbitForm_iff`), and the smooth homomorphism $`\varphi` pulls the
left-invariant Kirillov form of $`\nu` back to that of $`\nu \circ d\varphi`
({name}`Module.Dual.mpullback_leftInvariantKirillovForm`). When $`\mathfrak{g} = 0`, $`\varphi` need
not be smooth, but then $`\nu = 0` and $`\nu \circ d\varphi = 0`, both orbits are points, and both
KKS forms vanish ({name}`Module.Dual.coadjointOrbitForm_zero`).

The two orbits have the same dimension, since $`[\xi] \mapsto [d\varphi(\xi)]` identifies their
tangent models $`\mathfrak{k} / \mathfrak{k}_{\nu \circ d\varphi}` and
$`\mathfrak{g} / \mathfrak{g}_{\nu}`, and the differentials of $`\Phi` are injective, since $`\Phi`
pulls the nondegenerate form $`\omega_{\nu}` back to the nondegenerate form
$`\omega_{\nu \circ d\varphi}`. So $`\Phi` is a local diffeomorphism.

*Homomorphisms meeting every coset.* If moreover $`\varphi` meets every coset of $`G_{\nu}`, for
instance if $`\varphi` is surjective, then $`\Phi` is bijective, hence a diffeomorphism

$`K / K_{\nu \circ d\varphi} \simeq G / G_{\nu}`

({forward}`MonoidHom.coadjointOrbitDiffeomorph`), and a symplectomorphism of the
Kirillov–Kostant–Souriau forms
({forward}`MonoidHom.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`). Besides surjective
homomorphisms, this covers the inclusion of an open subgroup $`H` with $`H \cdot G_{\nu} = G`, that
is, one meeting every coset of $`G_{\nu}`.

The main example of a surjective homomorphism with surjective differential is a covering
homomorphism $`K \to G = K / \Gamma` by a discrete central subgroup $`\Gamma`, such as
$`\operatorname{SU}(2) \to \operatorname{SO}(3)`. Then $`d\varphi` is bijective, the isotropy groups
$`K_{\nu \circ d\varphi} \supseteq \Gamma` and $`G_{\nu}` differ, but the coadjoint orbits are the
same symplectic manifolds. Injectivity of $`d\varphi` is not needed: the projection
$`G \times L \to G` of a product identifies the orbit of $`(\nu, 0)` with that of $`\nu`.

## Main definitions

* {forward}`MonoidHom.coadjointOrbitDiffeomorph`: the map $`[k] \mapsto [\varphi k]` as a
  diffeomorphism $`K / K_{\nu \circ d\varphi} \simeq G / G_{\nu}`, for $`\varphi` meeting every
  coset of $`G_{\nu}`.

## Main results

* {forward}`MonoidHom.contMDiff_coadjointOrbitQuotientMap`: the induced map of coadjoint orbits is
  smooth.
* {forward}`MonoidHom.mpullback_coadjointOrbitQuotientMap_coadjointOrbitForm`: it pulls the KKS form
  of $`\nu` back to the KKS form of $`\nu \circ d\varphi`.
* {forward}`MonoidHom.isLocalDiffeomorph_coadjointOrbitQuotientMap`: it is a local diffeomorphism.
* {forward}`MonoidHom.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`: the diffeomorphism is
  a symplectomorphism of the Kirillov–Kostant–Souriau forms.
* {forward}`MonoidHom.orbitMap_coadjointOrbitDiffeomorph_comp_groupLieAlgebraMap`: it intertwines
  the orbit maps into $`\mathfrak{k}^*` and $`\mathfrak{g}^*`.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Sections 1.1–1.2.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 14.
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace MonoidHom

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK} [J.Boundaryless]
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J ∞ K]
  (φ : K →* G) (hdφ : Surjective (φ.groupLieAlgebraMap J I))
  (ν : Dual ℝ (GroupLieAlgebra I G))

/-! ### Smoothness and the Kirillov–Kostant–Souriau forms -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [J.Boundaryless]
  [LieGroup I ∞ G] [LieGroup J ∞ K] in
/-- If the model space {lean}`E` of {lean}`G` is trivial, then $`\nu = 0`, so
$`\nu \circ d\varphi = 0`. -/
private theorem comp_groupLieAlgebraMap_eq_zero (hE : Subsingleton E) :
    ν.comp (φ.groupLieAlgebraMap J I).toLinearMap = 0 := by
  rw [Subsingleton.elim ν 0, LinearMap.zero_comp]

/-- *The induced map of coadjoint orbits is smooth.* A surjective differential at the identity
suffices: {lean}`φ` need not be smooth or surjective. -/
theorem contMDiff_coadjointOrbitQuotientMap :
    ContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞
      (φ.coadjointOrbitQuotientMap hdφ ν) :=
  -- Descend along the submersion `K → K ⧸ K_{ν ∘ dφ}`: it suffices that `π_G ∘ φ` is smooth.
  ((Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)).contMDiff_comp_iff
      QuotientGroup.mk_surjective le_rfl).1 (by
      rw [coadjointOrbitQuotientMap_comp_mk]
      rcases subsingleton_or_nontrivial E with hE | hE
      · -- If `𝔤 = 0`, then `G_ν = G`, so the projection of `G` is constant.
        refine (contMDiff_const (c := ((1 : G) : G ⧸
          (coadjointRepresentation ℝ I G).stabilizer ν))).congr fun k ↦ ?_
        exact QuotientGroup.eq.2 (Representation.mem_stabilizer.2 (Subsingleton.elim _ _))
      · exact ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff.comp
          (contMDiff_of_surjective_groupLieAlgebraMap hdφ))

/-- *The induced map of coadjoint orbits is symplectic*: it pulls the Kirillov–Kostant–Souriau
form of {lean}`ν` back to the Kirillov–Kostant–Souriau form of $`\nu \circ d\varphi`. -/
@[simp]
theorem mpullback_coadjointOrbitQuotientMap_coadjointOrbitForm :
    SmoothForm.mpullback (φ.coadjointOrbitQuotientMap hdφ ν)
        (φ.contMDiff_coadjointOrbitQuotientMap hdφ ν) ν.coadjointOrbitForm =
      Dual.coadjointOrbitForm (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- If `𝔤 = 0`, then `ν = 0` and `ν ∘ dφ = 0`, whose KKS forms vanish.
    rw [Subsingleton.elim ν 0, Dual.coadjointOrbitForm_zero, map_zero, LinearMap.zero_comp,
      Dual.coadjointOrbitForm_zero]
  -- If `𝔤 ≠ 0`, then `φ` is smooth, and pulled back to `K` both sides are `φ^* σ_ν = σ_{ν ∘ dφ}`.
  have hφ := contMDiff_of_surjective_groupLieAlgebraMap hdφ
  have hπK := (Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)).contMDiff
  have hπG := ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff
  rw [Dual.eq_coadjointOrbitForm_iff _ hπK, SmoothForm.mpullback_mpullback_of_comp_eq hπK
    (φ.contMDiff_coadjointOrbitQuotientMap hdφ ν) hφ hπG
    (φ.coadjointOrbitQuotientMap_comp_mk hdφ ν),
    Dual.mpullback_quotientMk_coadjointOrbitForm]
  exact ν.mpullback_leftInvariantKirillovForm ⟨φ, hφ⟩

/-! ### The local diffeomorphism -/

include hdφ in
/-- The coadjoint orbits $`K / K_{\nu \circ d\varphi}` and $`G / G_{\nu}` have the same dimension:
$`[\xi] \mapsto [d\varphi(\xi)]` identifies their tangent models
$`\mathfrak{k} / \mathfrak{k}_{\nu \circ d\varphi}` and $`\mathfrak{g} / \mathfrak{g}_{\nu}`. -/
private theorem finrank_quotientModelSpace_eq :
    finrank ℝ (Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap))) =
      finrank ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) := by
  rw [Dual.finrank_quotientModelSpace_eq_finrank_quotient_lieAnnihilator,
    Dual.finrank_quotientModelSpace_eq_finrank_quotient_lieAnnihilator]
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- If `𝔤 = 0`, then `ν ∘ dφ = 0`, whose infinitesimal stabilizer is all of `𝔨`.
    rw [comp_groupLieAlgebraMap_eq_zero φ ν hE, lieAnnihilator_zero, LieSubalgebra.top_toSubmodule,
      finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]
  · -- If `𝔤 ≠ 0`, then `φ` is smooth, and `dφ` is a homomorphism of Lie algebras.
    let ψ : ContMDiffMonoidMorphism J I ∞ K G :=
      ⟨φ, contMDiff_of_surjective_groupLieAlgebraMap hdφ⟩
    exact (Dual.quotientLieAnnihilatorEquiv (f := ψ.groupLieAlgebraLieHom)
      (ν := ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) ν
      (by rwa [ContMDiffMonoidMorphism.coe_groupLieAlgebraLieHom])
      (by rw [ContMDiffMonoidMorphism.toLinearMap_groupLieAlgebraLieHom])).finrank_eq

/-- The differentials of the map $`[k] \mapsto [\varphi k]` of coadjoint orbits are injective: it
pulls the nondegenerate KKS form $`\omega_{\nu}` back to the nondegenerate KKS form
$`\omega_{\nu \circ d\varphi}`. -/
private theorem injective_mfderiv_coadjointOrbitQuotientMap
    (x : K ⧸ (coadjointRepresentation ℝ J K).stabilizer
      (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)) :
    Injective (mfderiv
      𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (φ.coadjointOrbitQuotientMap hdφ ν) x) :=
  ((ν.isSymplectic_coadjointOrbitForm.isNondegenerate.isNondegenerate_mpullback_iff
    (φ.contMDiff_coadjointOrbitQuotientMap hdφ ν)).1
    (φ.mpullback_coadjointOrbitQuotientMap_coadjointOrbitForm hdφ ν ▸
      (Dual.isSymplectic_coadjointOrbitForm _).isNondegenerate)).2 x

/-- *The induced map of coadjoint orbits is a local diffeomorphism.* A surjective differential at
the identity suffices: {lean}`φ` need not be smooth or surjective. -/
theorem isLocalDiffeomorph_coadjointOrbitQuotientMap :
    IsLocalDiffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞
      (φ.coadjointOrbitQuotientMap hdφ ν) := fun x ↦
  isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ)
    (φ.contMDiff_coadjointOrbitQuotientMap hdφ ν).contMDiffOn isOpen_univ
    (Set.mem_univ x) BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_coadjointOrbitQuotientMap φ hdφ ν x) (finrank_quotientModelSpace_eq φ hdφ ν)

/-! ### The diffeomorphism of coadjoint orbits -/

variable (hφ : Surjective
  ((QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) ∘ φ))

/-- *Coadjoint orbits along a homomorphism meeting every coset.* If the differential
$`d\varphi : \mathfrak{k} \to \mathfrak{g}` of {lean}`φ : K →* G` at the identity is surjective and
{lean}`φ` meets every coset of $`G_{\nu}`, for instance if {lean}`φ` is surjective, then
$`[k] \mapsto [\varphi k]` is a diffeomorphism from the coadjoint orbit
$`K / K_{\nu \circ d\varphi}` of $`\nu \circ d\varphi \in \mathfrak{k}^*` onto the coadjoint orbit
$`G / G_{\nu}` of $`\nu \in \mathfrak{g}^*`. It pulls the Kirillov–Kostant–Souriau form back to the
Kirillov–Kostant–Souriau form
({forward}`MonoidHom.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`). -/
def coadjointOrbitDiffeomorph :
    Diffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (K ⧸ (coadjointRepresentation ℝ J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap))
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) ∞ :=
  (φ.isLocalDiffeomorph_coadjointOrbitQuotientMap hdφ ν).diffeomorphOfBijective
    (φ.bijective_coadjointOrbitQuotientMap hdφ ν hφ)

/-- The diffeomorphism of coadjoint orbits is the map $`[k] \mapsto [\varphi k]` induced by
{lean}`φ`. -/
theorem coe_coadjointOrbitDiffeomorph :
    ⇑(φ.coadjointOrbitDiffeomorph hdφ ν hφ) = φ.coadjointOrbitQuotientMap hdφ ν :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism of coadjoint orbits sends the coset $`[k]` to the coset {lean}`[φ k]`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk (k : K) :
    φ.coadjointOrbitDiffeomorph hdφ ν hφ k =
      (φ k : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) := by
  rw [coe_coadjointOrbitDiffeomorph, coadjointOrbitQuotientMap_mk]

/-- The inverse of the diffeomorphism of coadjoint orbits sends the coset {lean}`[φ k]` to the coset
$`[k]`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_mk (k : K) :
    (φ.coadjointOrbitDiffeomorph hdφ ν hφ).symm
        (φ k : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) = k := by
  rw [← φ.coadjointOrbitDiffeomorph_mk hdφ ν hφ k, Diffeomorph.symm_apply_apply]

/-- The diffeomorphism of coadjoint orbits is equivariant along {lean}`φ`:
$`[\varphi(k k')] = \varphi(k) \cdot [\varphi(k')]`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul (k : K)
    (x : K ⧸ (coadjointRepresentation ℝ J K).stabilizer
      (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)) :
    φ.coadjointOrbitDiffeomorph hdφ ν hφ (k • x) =
      φ k • φ.coadjointOrbitDiffeomorph hdφ ν hφ x := by
  rw [coe_coadjointOrbitDiffeomorph, coadjointOrbitQuotientMap_smul]

/-- *The diffeomorphism of coadjoint orbits intertwines the orbit maps.* The image in
$`\mathfrak{k}^*` of a point {lean}`x` of the coadjoint orbit of $`\nu \circ d\varphi` is the
pullback along $`d\varphi` of the image in $`\mathfrak{g}^*` of the corresponding point of the
coadjoint orbit of {lean}`ν`:
$`\operatorname{Ad}^*_k (\nu \circ d\varphi) = (\operatorname{Ad}^*_{\varphi(k)} \nu) \circ d\varphi`.
-/
@[simp]
theorem orbitMap_coadjointOrbitDiffeomorph_comp_groupLieAlgebraMap
    (x : K ⧸ (coadjointRepresentation ℝ J K).stabilizer
      (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)) :
    ((coadjointRepresentation ℝ I G).orbitMap ν (φ.coadjointOrbitDiffeomorph hdφ ν hφ x)).comp
        (φ.groupLieAlgebraMap J I).toLinearMap =
      (coadjointRepresentation ℝ J K).orbitMap
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) x := by
  rw [coe_coadjointOrbitDiffeomorph, orbitMap_coadjointOrbitQuotientMap_comp_groupLieAlgebraMap]

/-- *The diffeomorphism of coadjoint orbits is a symplectomorphism.* It pulls the
Kirillov–Kostant–Souriau form of $`G / G_{\nu}` back to that of $`K / K_{\nu \circ d\varphi}`. -/
@[simp]
theorem mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm :
    SmoothForm.mpullback (φ.coadjointOrbitDiffeomorph hdφ ν hφ)
        (φ.coadjointOrbitDiffeomorph hdφ ν hφ).contMDiff ν.coadjointOrbitForm =
      Dual.coadjointOrbitForm (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) := by
  -- The diffeomorphism is the induced map of coadjoint orbits, which is symplectic.
  simp_rw [coe_coadjointOrbitDiffeomorph]
  exact φ.mpullback_coadjointOrbitQuotientMap_coadjointOrbitForm hdφ ν

end MonoidHom
