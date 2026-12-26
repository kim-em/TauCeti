/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.Prod
import TauCeti.Geometry.Manifold.Boundary.Corner
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of implicit atlases with boundary

Let $`\mathcal{A}_1` be an implicit atlas with boundary of virtual dimension $`d_1` on
$`(X_1, \partial X_1)`, indexed by $`A_1`, and $`\mathcal{A}_2` one of virtual dimension $`d_2` on
$`(X_2, \partial X_2)`, indexed by $`A_2`. Their _product_
$`\operatorname{prod}(\mathcal{A}_1, \mathcal{A}_2)`
({forward}`TauCeti.ImplicitAtlasWithBoundary.prod`, Pardon, Definition 6.3.1) is an implicit atlas
with boundary of virtual dimension $`d_1 + d_2` on $`X_1 \times X_2`, indexed by $`A_1 \oplus A_2`,
with boundary

$`\partial(X_1 \times X_2) = \partial X_1 \times X_2 \cup X_1 \times \partial X_2`.

Its data and all axioms but the boundaries and the local product models are those of the product of
the underlying atlases, {name}`TauCeti.ImplicitAtlas.Core.prod`: at a finite
$`I \subseteq A_1 \oplus A_2` the thickening is $`{X_1}_{I_1} \times {X_2}_{I_2}`, for the left and
right parts $`I_1` (the {name}`Finset.toLeft` of $`I`) and $`I_2` of $`I`. Its boundary there is
$`\partial{X_1}_{I_1} \times {X_2}_{I_2} \cup {X_1}_{I_1} \times \partial{X_2}_{I_2}`, which is
closed, invariant and compatible with the footprint maps because the boundaries of the factors are.

The local product models of the product are built from those of the factors by
{name}`TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_prod`, in four cases according to whether
the models of the factors are Euclidean spaces, away from the boundary, or half-spaces:

* $`\mathbb{R}^{n_1} \times \mathbb{R}^{n_2} = \mathbb{R}^{n_1 + n_2}`, away from the boundary of
  the product;
* $`\mathbb{R}^{n_1} \times H^{n_2 + 1} \cong H^{n_1 + n_2 + 1}` and
  $`H^{n_1 + 1} \times \mathbb{R}^{n_2} \cong H^{n_1 + n_2 + 1}`, by linear rearrangements of the
  coordinates ({name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`,
  {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph`) which keep the normal coordinate
  of the half-space factor, so that the boundary of the product is that of the half-space factor;
* $`H^{n_1 + 1} \times H^{n_2 + 1} \cong H^{n_1 + n_2 + 2}` at a corner, by the homeomorphism
  {name}`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph`, which smooths the corner by
  $`(x_0, y_0) \mapsto (2 x_0 y_0, x_0^2 - y_0^2)` in the two normal coordinates and so carries the
  union of the two boundary faces onto the boundary hyperplane.

The atlas with boundary forgets the corners of the product: the faces $`\partial X_1 \times X_2`,
$`X_1 \times \partial X_2` and their intersection $`\partial X_1 \times \partial X_2` are recorded
by a cell-like stratification
({name (scope := "TauCeti.Topology.ImplicitAtlas.CellLike.Basic")}`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`)
on top of this atlas: the product of cell-like stratifications of the factors is one
({name (scope := "TauCeti.Topology.ImplicitAtlas.CellLike.Prod")}`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.prod`).

## Main definitions

* {forward}`TauCeti.ImplicitAtlasWithBoundary.prod`: the product of two implicit atlases with
  boundary.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1 (implicit atlases
  with boundary) and 6.3.1 (product implicit atlases).
-/

public section

open Set Topology

namespace TauCeti.ImplicitAtlasWithBoundary

universe u v

variable {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁] {bd₁ : Set X₁} {d₁ : ℤ}
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂] {bd₂ : Set X₂} {d₂ : ℤ}

/-- The *product* of implicit atlases with boundary {lean}`𝒜₁` of virtual dimension {lean}`d₁` on
$`(X_1, \partial X_1)`, indexed by {lean}`A₁`, and {lean}`𝒜₂` of virtual dimension {lean}`d₂` on
$`(X_2, \partial X_2)`, indexed by {lean}`A₂`: an implicit atlas with boundary of virtual dimension
$`d_1 + d_2` on $`X_1 \times X_2` with boundary
$`\partial X_1 \times X_2 \cup X_1 \times \partial X_2`, indexed by $`A_1 \oplus A_2` (Pardon,
Definition 6.3.1). Its data and all axioms but the boundaries and the local product models are
{name}`TauCeti.ImplicitAtlas.Core.prod`; its boundaries are
$`\partial{X_1}_{I_1} \times {X_2}_{I_2} \cup {X_1}_{I_1} \times \partial{X_2}_{I_2}`, and at a
corner its local product model is the product of two half-space models, identified with a half-space
by {name}`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph`. -/
noncomputable def prod (𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ X₁ bd₁ d₁)
    (𝒜₂ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ X₂ bd₂ d₂) :
    ImplicitAtlasWithBoundary (Sum.elim Γ₁ Γ₂) (Sum.elim E₁ E₂) (ImplicitAtlas.sumElimRep ρ₁ ρ₂)
      (fun I ↦ T₁ I.toLeft × T₂ I.toRight) (ImplicitAtlas.prodAct act₁ act₂) (X₁ × X₂)
      (bd₁ ×ˢ univ ∪ univ ×ˢ bd₂) (d₁ + d₂) where
  toCore := 𝒜₁.toCore.prod 𝒜₂.toCore
  boundary I := 𝒜₁.boundary I.toLeft ×ˢ univ ∪ univ ×ˢ 𝒜₂.boundary I.toRight
  isClosed_boundary I :=
    ((𝒜₁.isClosed_boundary _).prod isClosed_univ).union
      (isClosed_univ.prod (𝒜₂.isClosed_boundary _))
  act_mem_boundary I g x hx := by
    rw [ImplicitAtlas.prodAct_apply]
    rcases hx with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact Or.inl ⟨𝒜₁.act_mem_boundary _ _ _ h₁, trivial⟩
    · exact Or.inr ⟨trivial, 𝒜₂.act_mem_boundary _ _ _ h₂⟩
  boundary_empty := by
    ext x
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, mem_preimage,
      ImplicitAtlas.Core.baseHomeomorph_prod]
    -- `T₁ (∅.toLeft)` is `T₁ ∅` by definition, since `Finset.toLeft ∅` is `∅` by `rfl`.
    exact or_congr (Set.ext_iff.1 𝒜₁.boundary_empty x.1) (Set.ext_iff.1 𝒜₂.boundary_empty x.2)
  footprintMap_mem_boundary_iff I J h x := by
    rw [ImplicitAtlas.Core.footprintMap_prod]
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and]
    exact or_congr (𝒜₁.footprintMap_mem_boundary_iff _ _) (𝒜₂.footprintMap_mem_boundary_iff _ _)
  exists_openPartialHomeomorph I J h x hx := by
    rw [ImplicitAtlas.Core.regLocus_prod, ImplicitAtlas.Core.footprintMap_prod] at hx
    have hx' := (𝒜₁.toCore.kuranishiZeroSet_prod 𝒜₂.toCore I J).subset x.property
    have hsum := ImplicitAtlas.sum_finrank_sumElim (E₁ := E₁) (E₂ := E₂) I
    rcases 𝒜₁.exists_openPartialHomeomorph (Finset.toLeft_subset_toLeft h) ⟨x.val.1, hx'.1⟩
      hx.1 with
      ⟨n₁, hn₁, e₁, hxe₁, hd₁, he₁⟩ | ⟨n₁, hn₁, e₁, hxe₁, hb₁, he₁⟩ <;>
    rcases 𝒜₂.exists_openPartialHomeomorph (Finset.toRight_subset_toRight h) ⟨x.val.2, hx'.2⟩
      hx.2 with
      ⟨n₂, hn₂, e₂, hxe₂, hd₂, he₂⟩ | ⟨n₂, hn₂, e₂, hxe₂, hb₂, he₂⟩
    · -- Both models are Euclidean spaces: the chart misses the boundary of the product.
      obtain ⟨e, hes, -, he⟩ := ImplicitAtlas.exists_openPartialHomeomorph_prod e₁ e₂ he₁ he₂
        (EuclideanSpace.finAddEquivProd.symm.toHomeomorph : _ ≃ₜ EuclideanSpace ℝ (Fin (n₁ + n₂)))
      rw [← ImplicitAtlas.Core.kuranishi_prod] at he
      refine Or.inl ⟨n₁ + n₂, by rw [hsum]; push_cast; omega, e, hes ▸ ⟨hxe₁, hxe₂⟩, ?_, he⟩
      rw [hes]
      exact (disjoint_prod.2 (Or.inl hd₁)).union_right (disjoint_prod.2 (Or.inr hd₂))
    · -- A Euclidean space and a half-space: the boundary is that of the second factor.
      obtain ⟨e, hes, he₀, he⟩ := ImplicitAtlas.exists_openPartialHomeomorph_prod e₁ e₂ he₁ he₂
        (euclideanSpaceProdEuclideanHalfSpaceHomeomorph n₁ n₂)
      rw [← ImplicitAtlas.Core.kuranishi_prod] at he
      refine Or.inr ⟨n₁ + n₂, by rw [hsum]; push_cast; omega, e, hes ▸ ⟨hxe₁, hxe₂⟩,
        fun y hy ↦ ?_, he⟩
      rw [hes] at hy
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and]
      rw [he₀, euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero, ← hb₂ y.2 hy.2]
      exact or_iff_right (disjoint_left.1 hd₁ hy.1)
    · -- A half-space and a Euclidean space: the boundary is that of the first factor.
      obtain ⟨e, hes, he₀, he⟩ := ImplicitAtlas.exists_openPartialHomeomorph_prod e₁ e₂ he₁ he₂
        (euclideanHalfSpaceProdEuclideanSpaceHomeomorph n₁ n₂)
      rw [← ImplicitAtlas.Core.kuranishi_prod] at he
      refine Or.inr ⟨n₁ + n₂, by rw [hsum]; push_cast; omega, e, hes ▸ ⟨hxe₁, hxe₂⟩,
        fun y hy ↦ ?_, he⟩
      rw [hes] at hy
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and]
      rw [he₀, euclideanHalfSpaceProdEuclideanSpaceHomeomorph_apply_zero, ← hb₁ y.1 hy.1]
      exact or_iff_left (disjoint_left.1 hd₂ hy.2)
    · -- Two half-spaces: the corner is smoothed, and the boundary is the union of the two faces.
      obtain ⟨e, hes, he₀, he⟩ := ImplicitAtlas.exists_openPartialHomeomorph_prod e₁ e₂ he₁ he₂
        (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph n₁ n₂)
      rw [← ImplicitAtlas.Core.kuranishi_prod] at he
      refine Or.inr ⟨n₁ + n₂ + 1, by rw [hsum]; push_cast; omega, e, hes ▸ ⟨hxe₁, hxe₂⟩,
        fun y hy ↦ ?_, he⟩
      rw [hes] at hy
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and]
      rw [he₀, euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero_eq_zero_iff,
        ← hb₁ y.1 hy.1, ← hb₂ y.2 hy.2]

variable (𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ X₁ bd₁ d₁)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ X₂ bd₂ d₂)

/-- The product of atlases with boundary has the data of the product of the underlying atlases. -/
@[simp]
theorem toCore_prod : (𝒜₁.prod 𝒜₂).toCore = 𝒜₁.toCore.prod 𝒜₂.toCore :=
  (rfl)

/-- The boundary of a thickening of the product is
$`\partial{X_1}_{I_1} \times {X_2}_{I_2} \cup {X_1}_{I_1} \times \partial{X_2}_{I_2}`. -/
@[simp]
theorem boundary_prod (I : Finset (A₁ ⊕ A₂)) :
    (𝒜₁.prod 𝒜₂).boundary I = 𝒜₁.boundary I.toLeft ×ˢ univ ∪ univ ×ˢ 𝒜₂.boundary I.toRight :=
  (rfl)

/-- The footprint map $`\psi_{IJ}` of the product is $`{\psi_1}_{I_1J_1} \times {\psi_2}_{I_2J_2}`.
-/
@[simp]
theorem footprintMap_prod {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (x : kuranishiZeroSet (𝒜₁.prod 𝒜₂).kuranishi I J) :
    (𝒜₁.prod 𝒜₂).footprintMap h x =
      (𝒜₁.footprintMap (Finset.toLeft_subset_toLeft h)
          ⟨x.val.1, ((𝒜₁.toCore.kuranishiZeroSet_prod 𝒜₂.toCore I J).subset
            (toCore_prod 𝒜₁ 𝒜₂ ▸ x.property)).1⟩,
        𝒜₂.footprintMap (Finset.toRight_subset_toRight h)
          ⟨x.val.2, ((𝒜₁.toCore.kuranishiZeroSet_prod 𝒜₂.toCore I J).subset
            (toCore_prod 𝒜₁ 𝒜₂ ▸ x.property)).2⟩) :=
  𝒜₁.toCore.footprintMap_prod 𝒜₂.toCore h x

end TauCeti.ImplicitAtlasWithBoundary
