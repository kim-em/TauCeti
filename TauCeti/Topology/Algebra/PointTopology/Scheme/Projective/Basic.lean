/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
public import TauCeti.Geometry.Toric.Analytic.Fan.Comparison.SchemePoints
public import TauCeti.Topology.Algebra.PointTopology.Scheme.ClosedImmersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.FiberProduct
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Space
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of projective schemes over a topological field

Let $`K` be a topological field and $`A` a $`K`-algebra, and let $`X` be a scheme projective over
$`A`, in the sense of {name}`AlgebraicGeometry.Scheme.IsProjectiveOver`: a closed subscheme over
$`A` of $`\operatorname{Proj}(\operatorname{Sym}_A M)` for a finite $`A`-module $`M`. Give the
$`K`-points of $`X` and of $`\operatorname{Spec} A`, the morphisms from $`\operatorname{Spec} K`
over $`\operatorname{Spec} K`, the chart topology {name}`TauCeti.SchemePointTopology.topology`.
Suppose that the $`K`-points of every projective space
$`\mathbb{P}^n_K = \operatorname{Proj}(\operatorname{Sym}_K K^{n+1})` form a compact space. Then the
structure morphism $`X \longrightarrow \operatorname{Spec} A` induces a proper map
$`X(K) \to (\operatorname{Spec} A)(K)`, in the sense of Mathlib's {name}`IsProperMap`. Over $`A = K`
this says that the $`K`-points of a projective $`K`-scheme form a compact space.

The compactness of $`\mathbb{P}^n(K)` holds for $`K = \mathbb{C}`
({name}`TauCeti.Toric.compactSpace_points_projToSpec`, through toric geometry) and for every
nonarchimedean local field $`K` in {lean}`Type`
({name}`TauCeti.SchemePointTopology.compactSpace_points_projToSpec_of_isNonarchimedeanLocalField`,
by normalizing homogeneous coordinates), so both cases are covered.

The proof factors the structure morphism through closed immersions
$`X \longrightarrow \operatorname{Proj}(\operatorname{Sym}_A M) \longrightarrow \mathbb{P}^n_A`,
where $`\mathbb{P}^n_A = \operatorname{Proj} (\operatorname{Sym}_A (A \otimes_{K} K^{n+1}))` is
induced by a surjection $`A \otimes_{K} K^{n+1} \to M`. Closed immersions induce closed embeddings
of $`K`-points ({name}`TauCeti.SchemePointTopology.isClosedEmbedding_of_isClosedImmersion`), and
these are proper maps. The projective space $`\mathbb{P}^n_A` is the base change of
$`\mathbb{P}^n_K` along $`\operatorname{Spec} A \longrightarrow \operatorname{Spec} K`
({name}`AlgebraicGeometry.Proj.isPullback_symmetricAlgebra_baseChange`), so its $`K`-points are the
product of those of $`\mathbb{P}^n_K` and of $`\operatorname{Spec} A`
({name}`TauCeti.SchemePointTopology.pointsProdHomeomorphOfIsPullback`). The projection from this
product is proper because $`\mathbb{P}^n(K)` is compact.

## Main results

All three assume that the $`K`-points of every $`\mathbb{P}^n_K` are compact.

* {forward}`TauCeti.SchemePointTopology.isProperMap_map_projToSpec`: for a finite $`A`-module $`M`,
  the projection $`\operatorname{Proj}(\operatorname{Sym}_A M)(K) \to (\operatorname{Spec} A)(K)` is
  proper.
* {forward}`TauCeti.SchemePointTopology.isProperMap_map_of_isProjectiveOver`: a projective scheme
  over a $`K`-algebra $`A` has a proper map of $`K`-points to $`\operatorname{Spec} A`.
* {forward}`TauCeti.SchemePointTopology.compactSpace_of_isProjectiveOver`: the $`K`-points of a
  projective $`K`-scheme are compact; in particular the complex points of a projective
  $`\mathbb{C}`-scheme and the $`K`-points of a projective scheme over a nonarchimedean local field
  $`K` in {lean}`Type`.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé XII, Propositions
  3.1(viii) and 3.2(v).
* J.-P. Serre, _Géométrie algébrique et géométrie analytique_, Ann. Inst. Fourier 6 (1956), §2.
* B. Conrad, _Weil and Grothendieck approaches to adelic points_, Enseign. Math. (2) 58 (2012),
  proof of Prop. 4.4, p. 11, and Cor. 5.6, p. 16.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace TauCeti.SchemePointTopology

attribute [local instance] topology

universe u

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T1Space K]
  [∀ n : ℕ, CompactSpace (Points (R := K) (projToSpec K (Option (Fin n) → K)))]
  {A : Type u} [CommRing A] [Algebra K A]

/-- The projection from
$`\mathbb{P}^n_A = \operatorname{Proj} (\operatorname{Sym}_A (A \otimes_{K} K^{n+1}))` is proper on
{lean}`K`-points: these points are the product of those of $`\mathbb{P}^n_K`, which are compact, and
those of $`\operatorname{Spec} A`. -/
private theorem isProperMap_map_projToSpec_tensorProduct (n : ℕ) :
    IsProperMap (map (R := K) (projToSpec A (A ⊗[K] (Option (Fin n) → K)))
      (fX := projToSpec A (A ⊗[K] (Option (Fin n) → K)) ≫ Spec.algebraMap K A) rfl) := by
  have hP := Proj.isPullback_symmetricAlgebra_baseChange K A (Option (Fin n) → K)
  let e := pointsProdHomeomorphOfIsPullback (R := K) hP hP.w
  have he : map (R := K) (projToSpec A (A ⊗[K] (Option (Fin n) → K)))
      (fX := projToSpec A (A ⊗[K] (Option (Fin n) → K)) ≫ Spec.algebraMap K A) rfl =
        Prod.snd ∘ e := by
    funext x
    simp [e]
  rw [he]
  exact isProperMap_snd_of_compactSpace.comp e.isProperMap

/-- *Projective space over a {lean}`K`-algebra is proper on {lean}`K`-points.* When the
{lean}`K`-points of every $`\mathbb{P}^n_K` are compact, for a finite module {lean}`M` over a
{lean}`K`-algebra {lean}`A`, the structure morphism of
$`\operatorname{Proj}(\operatorname{Sym}_A M)` induces a proper map of {lean}`K`-points
$`\operatorname{Proj}(\operatorname{Sym}_A M)(K) \to (\operatorname{Spec} A)(K)`. -/
theorem isProperMap_map_projToSpec (M : Type u) [AddCommMonoid M] [Module A M]
    [Module.Finite A M] :
    IsProperMap (map (R := K) (projToSpec A M)
      (fX := projToSpec A M ≫ Spec.algebraMap K A) rfl) := by
  -- A surjection `A ⊗[K] K^{n+1} → M` embeds `Proj (Sym_A M)` as a closed subscheme of `ℙⁿ_A`.
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' A M
  let ψ : A ⊗[K] (Option (Fin n) → K) →ₗ[A] M := φ ∘ₗ LinearMap.funLeft A A Option.some ∘ₗ
    (TensorProduct.piScalarRight K A A (Option (Fin n))).toLinearMap
  have hψ : Function.Surjective ψ := hφ.comp <|
    (LinearMap.funLeft_surjective_of_injective A A _ (Option.some_injective _)).comp
      (TensorProduct.piScalarRight K A A (Option (Fin n))).surjective
  have hsurj := SymmetricAlgebra.gradedMap_surjective A ψ hψ
  let q := Proj.map (SymmetricAlgebra.gradedMap A ψ)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
  have : IsClosedImmersion q := Proj.isClosedImmersion_map _ _ hsurj
  have hqP : q ≫ projToSpec A (A ⊗[K] (Option (Fin n) → K)) = projToSpec A M :=
    Proj.map_gradedMap_projToSpec A ψ _
  have hq : q ≫ projToSpec A (A ⊗[K] (Option (Fin n) → K)) ≫ Spec.algebraMap K A =
      projToSpec A M ≫ Spec.algebraMap K A := by
    rw [← Category.assoc, hqP]
  have hcomp : map (R := K) (projToSpec A M) (fX := projToSpec A M ≫ Spec.algebraMap K A) rfl =
      map (R := K) (projToSpec A (A ⊗[K] (Option (Fin n) → K))) rfl ∘ map q hq := by
    funext x
    rw [Function.comp_apply, map_map]
    congr 1
    rw [hqP]
  rw [hcomp]
  exact (isProperMap_map_projToSpec_tensorProduct n).comp
    (isClosedEmbedding_of_isClosedImmersion q hq).isProperMap

/-- *Projective schemes are proper on {lean}`K`-points.* When the {lean}`K`-points of every
$`\mathbb{P}^n_K` are compact, if {lean}`X` is projective over a {lean}`K`-algebra {lean}`A`, its
structure morphism induces a proper map of {lean}`K`-points $`X(K) \to (\operatorname{Spec} A)(K)`.
-/
theorem isProperMap_map_of_isProjectiveOver {X : Scheme.{u}} [X.Over (Spec (.of A))]
    [X.IsProjectiveOver A] :
    IsProperMap (map (R := K) (X ↘ Spec (.of A))
      (fX := (X ↘ Spec (.of A)) ≫ Spec.algebraMap K A) rfl) := by
  obtain ⟨M, _, _, _, j, hj, hjA⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion (R := A)
    (X := X)
  have hjq : j ≫ projToSpec A M = X ↘ Spec (.of A) := by
    rw [← over_eq_projToSpec, comp_over]
  have hj' : j ≫ projToSpec A M ≫ Spec.algebraMap K A = (X ↘ Spec (.of A)) ≫
      Spec.algebraMap K A := by
    rw [← Category.assoc, hjq]
  have hcomp : map (R := K) (X ↘ Spec (.of A)) (fX := (X ↘ Spec (.of A)) ≫ Spec.algebraMap K A)
      rfl = map (R := K) (projToSpec A M) rfl ∘ map j hj' := by
    funext x
    rw [Function.comp_apply, map_map]
    congr 1
    rw [hjq]
  rw [hcomp]
  exact (isProperMap_map_projToSpec M).comp
    (isClosedEmbedding_of_isClosedImmersion j hj').isProperMap

/-- *The {lean}`K`-points of a projective {lean}`K`-scheme are compact.* When the {lean}`K`-points
of every $`\mathbb{P}^n_K` are compact, the {lean}`K`-points of a projective {lean}`K`-scheme are
compact. This applies to $`K = \mathbb{C}` and to every nonarchimedean local field {lean}`K : Type`.
-/
instance compactSpace_of_isProjectiveOver {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProjectiveOver K] : CompactSpace (Points (R := K) (X ↘ Spec (.of K))) := by
  have hid : Spec.algebraMap K K = 𝟙 _ := by simp
  have : IsIso (Spec.algebraMap K K) := by rw [hid]; infer_instance
  -- The `K`-points of `Spec K` form a single point, so properness over it is compactness.
  have hc := (isProperMap_map_of_isProjectiveOver (K := K) (A := K) (X := X)).isCompact_preimage
    isCompact_univ
  have h : CompactSpace (Points (R := K) ((X ↘ Spec (.of K)) ≫ Spec.algebraMap K K)) :=
    ⟨by simpa using hc⟩
  rwa [hid, Category.comp_id] at h

end TauCeti.SchemePointTopology
