/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.LocallyFree
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman variation on the slice presentations of locally free levels

Let a compact Lie group $`G` act smoothly on a σ-compact boundaryless manifold $`M`, preserving a
closed two-form $`\sigma`, with a $`G`-invariant proper moment map $`\mu : M \to \mathfrak{g}^*`,
$`\iota_{\xi_M} \sigma = d \mu_{\xi}`, and let the segment $`[c_0, c_1]` of $`\mathfrak{g}^*` lie in
an open set of values over which every point is a regular point of $`\mu`. Then $`G` acts locally
freely, but possibly not freely, on the levels $`L_i = \mu^{-1}(c_i)`, and the reduced spaces
$`L_i / G` are orbifolds. Such an orbifold is presented by étale groupoids built from slices: for a
map $`s : X \to L_0` whose slice map $`(g, x) \mapsto g \cdot s x` is a local diffeomorphism
$`G \times X \to L_0`, the pullback of the action groupoid $`G \ltimes L_0` along $`s` has the
points of $`X` as objects and the elements $`g` with $`g \cdot s x = s y` as arrows from $`x` to
$`y`. It presents the open subset $`G \cdot s(X) / G` of $`L_0 / G`, which is all of $`L_0 / G` when
$`s` meets every orbit. The forms on this open subset are the invariant forms of the presentation,
the forms on $`X` with equal pullbacks along the source and the target
({name}`TauCeti.Quiver.invariantForms`). This file carries the Duistermaat–Heckman variation from
the levels to these presentations.

* *Reduced forms of a level on a presentation.* If $`f : P \to M` is a smooth $`G`-equivariant map
  into one level of $`\mu`, such as the inclusion of a level, then for every family of slices $`s`
  of $`P`, the form $`(f \circ s)^* \sigma` is an invariant form of the slice presentation along
  $`s`
  ({name (full := TauCeti.SmoothTwoForm.IsMomentMap.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul)}`mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul`).
  This is the reduced form of the level, read on the presentation.
* *Identifying the two presentations.* The equivariant transport of levels along a smooth
  equivariant homotopy $`\Phi` through the levels gives a $`G`-equivariant diffeomorphism
  $`e : L_0 \simeq L_1`, the end of $`\Phi`. A family of slices $`s` of $`L_0` is carried to the
  family of slices $`e \circ s` of $`L_1`
  ({name}`TauCeti.isLocalDiffeomorph_smul_comp_of_isLocalDiffeomorph_smul`), whose slice
  presentation has the same objects and the same arrows; it has the same invariant forms
  ({name (scope := "TauCeti.Geometry.Manifold.Etale.Proper.Slice.Map")}`CategoryTheory.InducedCategory.invariantForms_comp_eq_of_injective`).
  So $`e` identifies the orbifold presentations of the open subsets $`G \cdot s(X) / G` of
  $`L_0 / G` and $`G \cdot e(s(X)) / G` of $`L_1 / G` built from corresponding slices, every label
  being kept, including those acting trivially on the slices. The reduced form of $`L_1` on this
  common presentation is $`(\iota_1 \circ e \circ s)^* \sigma`, that of $`L_0` is
  $`(\iota_0 \circ s)^* \sigma`.
* *The variation.* If $`c_1 - c_0` is fixed by the coadjoint action, as for every value of a torus,
  then for every connection form $`A` on $`L_0`, $`A(\xi_{L_0}) = -\xi` and
  $`(g \cdot {-})^* A = \operatorname{Ad}(g) \circ A`,

  $`(\iota_1 \circ e \circ s)^* \sigma = (\iota_0 \circ s)^* \sigma + \langle c_1 - c_0, d(s^* A)\rangle + d \beta`

  for an invariant one-form $`\beta` of the presentation, and the curvature term
  $`\langle c_1 - c_0, d(s^* A)\rangle` is an invariant form of the presentation as well
  ({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_mem_invariantForms_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ)}`exists_mem_invariantForms_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`).

The declarations named without a namespace above are in the namespace
{name}`TauCeti.SmoothTwoForm.IsMomentMap`; the reduced forms of a level are treated in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation`.

All the forms in the variation identity are invariant forms of the slice presentation, and $`\beta`
is one too, so this is the identity
$`[\omega_{c_1}] = [\omega_{c_0}] + \langle c_1 - c_0, [F]\rangle` in the cohomology of the complex
of invariant forms of the slice presentation of the open subset $`G \cdot s(X) / G` of the reduced
space, with $`F` the curvature read on the slices; for a torus $`F = d A`. On the principal bundle
$`X \times G` of the presentation the form $`s^* A` is the restriction of the slice connection
{name (scope := "TauCeti.Geometry.Manifold.Etale.Proper.Slice.Connection")}`TauCeti.sliceConnectionForm`
to the unit section
({name (scope := "TauCeti.Geometry.Manifold.Etale.Proper.Slice.Connection")}`TauCeti.mpullback_prodMk_one_sliceConnectionForm`).
The sign is that of the conventions $`\iota_{\xi_M} \sigma = d \mu_{\xi}` and $`A(\xi_L) = -\xi`. No
freeness of the action is assumed, and nondegeneracy of $`\sigma` is not used.

## Main results

The result is in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_mem_invariantForms_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ)}`exists_mem_invariantForms_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ`:
  the Duistermaat–Heckman variation on the slice presentation of a locally free level.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2 (symplectic reduction at
  values where the action is locally free).
* I. Moerdijk, _Orbifolds as groupoids: an introduction_, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M] [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {U : Set (StrongDual ℝ E)} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  [ChartedSpace H' {x : M // μ x = c₀}] [IsManifold I' ∞ {x : M // μ x = c₀}]
  [MulAction G {x : M // μ x = c₀}] [ContMDiffSMul I I' ∞ G {x : M // μ x = c₀}]
  [ChartedSpace H' {x : M // μ x = c₁}] [IsManifold I' ∞ {x : M // μ x = c₁}]
  [MulAction G {x : M // μ x = c₁}]

/-- *The Duistermaat–Heckman variation on the slice presentations of a locally free level.* Let a
compact Lie group {lean}`G` act smoothly on a σ-compact boundaryless manifold {lean}`M`, preserving
a closed two-form {lean}`σ`, with a {lean}`G`-invariant moment map {lean}`μ` for the fundamental
vector fields which is proper when read in the continuous dual $`\mathfrak{g}^*`. Let the segment
$`[c_0, c_1]` lie in an open set {lean}`U` of values over which every point is a regular point of
{lean}`μ`, and let the levels $`L_i = \mu^{-1}(c_i)` carry manifold structures for which their
inclusions $`\iota_i` are equivariant smooth embeddings. Suppose $`c_1 - c_0` is fixed by the
coadjoint action, as for every value of a torus. The action on the levels need not be free.

Then there is a {lean}`G`-equivariant diffeomorphism $`e : L_0 \simeq L_1`, joined to the inclusion
of $`L_0` by a smooth equivariant homotopy $`\Phi : L_0 \times [0, 1] \to M` through the levels,
$`\mu (\Phi (z, t)) = c_0 + t (c_1 - c_0)`, with the following property. Let $`A` be a
$`\mathfrak{g}`-valued one-form on $`L_0` with $`(g \cdot {-})^* A = \operatorname{Ad}(g) \circ A`
and $`A(\xi_{L_0}) = -\xi`, and let $`s : X \to L_0`, on any manifold $`X`, be a family of slices:
its slice map $`(g, x) \mapsto g \cdot s x` is a smooth local diffeomorphism $`G \times X \to L_0`.
Then the curvature term $`\langle c_1 - c_0, d(s^* A)\rangle` is an invariant form of the slice
presentation along $`s`, and

$`(\iota_1 \circ e \circ s)^* \sigma = (\iota_0 \circ s)^* \sigma + \langle c_1 - c_0, d(s^* A)\rangle + d \beta`

for an invariant one-form $`\beta` of that presentation. The reduced forms
$`(\iota_0 \circ s)^* \sigma` and $`(\iota_1 \circ e \circ s)^* \sigma` are invariant forms of the
presentation by
{name}`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul`,
and $`e \circ s` is a family of slices of $`L_1` whose slice presentation has the same invariant
forms by
{name (scope := "TauCeti.Geometry.Manifold.Etale.Proper.Slice.Map")}`CategoryTheory.InducedCategory.invariantForms_comp_eq_of_injective`.
-/
theorem exists_mem_invariantForms_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hσ : σ.IsClosed)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) g) σ = σ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x)
    (hμp : IsProperMap fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
    (hU : IsOpen U)
    (hreg : ∀ x, (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U →
      IsRegularPoint J 𝓘(ℝ, StrongDual ℝ E)
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) x)
    (hseg : segment ℝ (LinearMap.toContinuousLinearMap c₀ : StrongDual ℝ E)
      (LinearMap.toContinuousLinearMap c₁) ⊆ U)
    (h₀ : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c₀} → M))
    (h₁ : Manifold.IsSmoothEmbedding I' J ∞ (Subtype.val : {x : M // μ x = c₁} → M))
    (hG₀ : ∀ (g : G) (z : {x : M // μ x = c₀}),
      ((g • z : {x : M // μ x = c₀}) : M) = g • (z : M))
    (hG₁ : ∀ (g : G) (z : {x : M // μ x = c₁}),
      ((g • z : {x : M // μ x = c₁}) : M) = g • (z : M))
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (c₁ - c₀) = c₁ - c₀) :
    ∃ (e : {x : M // μ x = c₀} ≃ₘ⟮I', I'⟯ {x : M // μ x = c₁})
      (_ : ∀ (g : G) z, e (g • z) = g • e z),
      (∃ Φ : {x : M // μ x = c₀} × Icc (0 : ℝ) 1 → M, ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ ∧
        (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
        (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
        ∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧
      ∀ A : SmoothForm I' {x : M // μ x = c₀} E 1,
        (∀ g : G, SmoothForm.mpullback (fun z : {x : M // μ x = c₀} ↦ g • z)
            (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
          SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A) →
        (∀ (z : {x : M // μ x = c₀}) (ξ : GroupLieAlgebra I G),
          A.val z ![fundamentalVectorField I' ξ z] = -ξ) →
        ∀ {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
          {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'}
          {X : Type*} [TopologicalSpace X] [ChartedSpace K' X] [IsManifold J' ∞ X]
          (s : X → {x : M // μ x = c₀})
          (hs : IsLocalDiffeomorph (I.prod J') I' ∞ fun p : G × X ↦ p.1 • s p.2),
          haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
          letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
            hs.isLocalHomeomorph).chartedSpaceComap (H := K')
          letI : IsManifold J' ∞ (Quiver.Total (InducedCategory
              (ActionCategory G {x : M // μ x = c₀})
              fun x : X ↦ ActionCategory.objEquiv G _ (s x))) :=
            (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
              hs.isLocalHomeomorph).isManifold_chartedSpaceComap
          SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
              (mextDerivₗ J' 1 (SmoothForm.mpullback s
                (contMDiff_of_contMDiff_smul_slice hs.contMDiff) A)) ∈
            TauCeti.Quiver.invariantForms J' J'
              ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
                hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
              (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 ∧
          ∃ β : SmoothForm J' X ℝ 1, β ∈ TauCeti.Quiver.invariantForms J' J'
              ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
                hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
              (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 1 ∧
            SmoothForm.mpullback (fun x ↦ (e (s x) : M))
                (h₁.contMDiff.comp (e.contMDiff.comp
                  (contMDiff_of_contMDiff_smul_slice hs.contMDiff))) σ =
              SmoothForm.mpullback (fun x ↦ (s x : M))
                  (h₀.contMDiff.comp (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ +
                SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
                  (mextDerivₗ J' 1 (SmoothForm.mpullback s
                    (contMDiff_of_contMDiff_smul_slice hs.contMDiff) A)) +
                mextDerivₗ J' 1 β := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨e, he, hΦ, hvar⟩ := h.exists_mpullback_eq_add_mapCoeff_mextDerivₗ_add_mextDerivₗ hσ
    hσinv hμG hμp hU hreg hseg h₀ h₁ hG₀ hG₁ hc
  refine ⟨e, he, hΦ, fun A hAinv hA ↦ ?_⟩
  intro F' _ _ K' _ J' X _ _ _ s hs
  obtain ⟨β, hβinv, hβ, hβeq⟩ := hvar A hAinv hA
  set hs' := contMDiff_of_contMDiff_smul_slice hs.contMDiff
  set hsrc := InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hs.isLocalHomeomorph
  let := hsrc.chartedSpaceComap (H := K')
  let : IsManifold J' ∞ (Quiver.Total (InducedCategory (ActionCategory G {x : M // μ x = c₀})
      fun x : X ↦ ActionCategory.objEquiv G _ (s x))) := hsrc.isManifold_chartedSpaceComap
  -- Pull the variation on the level `L₀` back along the slices.
  have heq : SmoothForm.mpullback (fun x ↦ (e (s x) : M)) (h₁.contMDiff.comp (e.contMDiff.comp hs'))
        σ = SmoothForm.mpullback (fun x ↦ (s x : M)) (h₀.contMDiff.comp hs') σ +
        SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
          (mextDerivₗ J' 1 (SmoothForm.mpullback s hs' A)) +
        mextDerivₗ J' 1 (SmoothForm.mpullback s hs' β) := by
    simpa only [map_add, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mapCoeff,
      Function.comp_def, ← SmoothForm.mextDerivₗ_mpullback] using
      congrArg (SmoothForm.mpullback s hs') hβeq
  -- The slice form `s^* β` of the basic form `β` is invariant.
  have hβmem := InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hs hβinv
    (fun z v j hj ↦ by
      obtain rfl : j = 0 := Subsingleton.elim j 0
      obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ z).1 hj
      rw [InfinitesimalAction.fundamental_apply] at hξ
      have hv : v = ![fundamentalVectorField I' ξ z] := funext fun i ↦ by
        fin_cases i
        exact hξ.symm
      rw [hv, hβ])
  -- The reduced forms of both levels are invariant forms of the presentation.
  have hω₀ := h.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul hσinv h₀.contMDiff
    hG₀ (fun z ↦ z.property) hs
  have hω₁ := h.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul hσinv
    (f := fun z ↦ (e z : M)) (h₁.contMDiff.comp e.contMDiff)
    (fun g z ↦ by simp only [he, hG₁]) (fun z ↦ (e z).property) hs
  refine ⟨?_, _, hβmem, heq⟩
  -- The curvature term is the difference of invariant forms.
  have hcurv : SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap (c₁ - c₀))
        (mextDerivₗ J' 1 (SmoothForm.mpullback s hs' A)) =
      SmoothForm.mpullback (fun x ↦ (e (s x) : M)) (h₁.contMDiff.comp (e.contMDiff.comp hs')) σ -
        SmoothForm.mpullback (fun x ↦ (s x : M)) (h₀.contMDiff.comp hs') σ -
        mextDerivₗ J' 1 (SmoothForm.mpullback s hs' β) := by
    rw [heq]
    abel
  rw [hcurv]
  exact sub_mem (sub_mem hω₁ hω₀) (Quiver.mextDerivₗ_mem_invariantForms hβmem)

end IsMomentMap

end SmoothTwoForm

end TauCeti
