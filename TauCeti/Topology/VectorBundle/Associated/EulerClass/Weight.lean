/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.EulerClass
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.RepresentationTheory.Compact.Commutative
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler classes of associated bundles through weight bases

Let $`P \to B` be a principal $`G`-bundle and let $`G` act continuously and complex linearly on a
complex space $`V` of dimension $`r + 1`. A _weight basis_ of $`V` is a basis $`b_0, \ldots, b_r`
together with continuous characters $`\chi_0, \ldots, \chi_r : G \to U(1)` such that
$`g \cdot b_j = \chi_j(g) b_j`. Its coordinates identify $`V` equivariantly with the diagonal
representation $`\mathbb{C}_{\chi_0} \times \cdots \times \mathbb{C}_{\chi_r}`, so the product
formula {name}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_pi_characterLine`
transports to $`V`:

$`e(P \times_G V) = c_1(P \times_{\chi_0} \mathbb{C}) \smile \cdots \smile c_1(P \times_{\chi_r} \mathbb{C})`

({forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis`).

When $`G` is a compact commutative group, every such representation has a weight basis
({name}`Representation.exists_basis_apply_eq_smul_of_continuous`), so the Euler class of
$`P \times_G V` is always a cup product of first Chern classes of continuous characters of $`G`
({forward}`TauCeti.PrincipalBundle.exists_complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear`).
For a torus and the finite stages of its universal bundle, this is the computation of the
equivariant Euler class of a representation as the product of its weights; see
{module -checked}`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.EulerClass`.

## Main results

* {forward}`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis`:
  the Euler class of $`P \times_G V` is the product of the first Chern classes of the characters of
  a weight basis of $`V`.
* {forward}`TauCeti.PrincipalBundle.exists_complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear`:
  for a compact commutative group, the Euler class of $`P \times_G V` is a product of first Chern
  classes of some continuous characters of $`G`.

## References

* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes as products of weights).
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter II (representations of tori).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

namespace TauCeti.PrincipalBundle

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {B : Type} [TopologicalSpace B] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {r : ℕ}

section Basis

variable {G : Type} [Group G] [TopologicalSpace G]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

/-- *The Euler class of a representation with a weight basis.* Let $`b_0, \ldots, b_r` be a basis of
a complex representation {lean}`V` of {lean}`G` and $`\chi_0, \ldots, \chi_r : G \to U(1)`
continuous characters with $`g \cdot b_j = \chi_j(g) b_j`. Then the bundle $`P \times_G V` has Euler
class
$`e(P \times_G V) = c_1(P \times_{\chi_0} \mathbb{C}) \smile \cdots \smile c_1(P \times_{\chi_r} \mathbb{C})`.
-/
theorem complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis
    (b : Basis (Fin (r + 1)) ℂ V) (χ : Fin (r + 1) → G →ₜ* Circle)
    (hb : ∀ (g : G) j, g • b j = (χ j g : ℂ) • b j) (hV : finrank ℂ V = r + 1) :
    complexEulerClass V (AssociatedBundle G P V) hV =
      (TopCat.of B).degreeTwoCupMultilinear r fun j ↦ characterFirstChernClass P (χ j) := by
  -- In the basis `b`, the `j`-th coordinate of `g • v` is `χⱼ(g)` times that of `v`, so the
  -- coordinates of `b` identify `V` equivariantly with `ℂ_{χ₀} × ⋯ × ℂ_{χ_r}`.
  let L : V ≃L[ℂ] ((j : Fin (r + 1)) → CharacterLine (χ j)) :=
    b.equivFun.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.piCongrRight fun j ↦ (CharacterLine.toComplex (χ j)).symm)
  have hL (g : G) (v : V) : L (g • v) = g • L v := by
    funext j
    apply (CharacterLine.toComplex (χ j)).injective
    simpa [L, Circle.smul_def] using b.repr_apply_eq_mul_of_apply_eq_smul b
      (g := DistribSMul.toLinearMap ℂ V g) (w := fun j ↦ (χ j g : ℂ)) (hb g) v j
  have hpi : finrank ℂ ((j : Fin (r + 1)) → CharacterLine (χ j)) = r + 1 := by
    simp [Module.finrank_pi_fintype, CharacterLine.finrank_eq_one]
  rw [complexEulerClass_associatedBundle_congr P L hL hV hpi,
    complexEulerClass_associatedBundle_pi_characterLine]

end Basis

section Compact

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

/-- *The Euler class of a representation of a compact commutative group is a product of weights.*
For a compact commutative group {lean}`G` acting continuously and complex linearly on {lean}`V` of
complex dimension $`r + 1`, there are continuous characters $`\chi_0, \ldots, \chi_r : G \to U(1)`
such that
$`e(P \times_G V) = c_1(P \times_{\chi_0} \mathbb{C}) \smile \cdots \smile c_1(P \times_{\chi_r} \mathbb{C})`.
The proof takes for $`\chi` the characters of a weight basis of {lean}`V`. -/
theorem exists_complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear
    (hV : finrank ℂ V = r + 1) :
    ∃ χ : Fin (r + 1) → G →ₜ* Circle,
      complexEulerClass V (AssociatedBundle G P V) hV =
        (TopCat.of B).degreeTwoCupMultilinear r fun j ↦ characterFirstChernClass P (χ j) := by
  obtain ⟨b, χ, hχ⟩ :=
    (Representation.ofDistribMulAction ℂ G V).exists_basis_apply_eq_smul_of_continuous
      fun f v ↦ (LinearMap.continuous_of_finiteDimensional f).comp
        (continuous_id.smul continuous_const)
  refine ⟨fun j ↦ χ (finCongr hV.symm j),
    complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis P
      (b.reindex (finCongr hV)) _ (fun g j ↦ ?_) hV⟩
  -- A character of the Pontryagin dual is a continuous monoid homomorphism `G →ₜ* S¹`.
  rw [Basis.reindex_apply]
  exact hχ g _

end Compact

end TauCeti.PrincipalBundle
