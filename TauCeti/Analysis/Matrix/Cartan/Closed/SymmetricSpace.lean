/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import Mathlib.Analysis.Convex.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric space of a global matrix-cover model

Let $`G` be a topological group with a global matrix-cover model
({name}`TauCeti.FiniteCartanMatrixModel` $`G`): a finite central covering $`\pi : G \to H` of a
closed subgroup $`H` of $`\operatorname{GL}(N, \mathbb{R})` that is stable under the transpose and
has finitely many connected components. Write $`K` for the maximal compact subgroup
$`\pi^{-1}(H \cap O(N))` and $`\mathfrak{p}_H` for the symmetric part of the Lie algebra of $`H`.
The Cartan decomposition $`K \times \mathfrak{p}_H \simeq_{t} G`,
$`(k, X) \mapsto k \cdot \widetilde{\exp}(X)`
({name}`TauCeti.FiniteCartanMatrixModel.cartanHomeomorph`), has two topological consequences
recorded here.

* *The symmetric space is a vector space.* The space $`G / K` of left cosets is homeomorphic to
  $`\mathfrak{p}_H` through $`X \mapsto \widetilde{\exp}(X) \cdot K`
  ({forward}`TauCeti.FiniteCartanMatrixModel.quotientHomeomorph`). The coset $`g \cdot K` goes to
  $`-X`, where $`X` is the $`\mathfrak{p}_H`-coordinate of $`g^{-1}`; it is the unique $`X` with
  $`g \in \widetilde{\exp}(X) \cdot K`, because $`\widetilde{\exp}(-X) = (\widetilde{\exp}(X))^{-1}`
  ({name}`TauCeti.FiniteCartanMatrixModel.coverExp_neg`). In particular $`G / K` is contractible
  ({forward}`TauCeti.FiniteCartanMatrixModel.contractibleSpace_quotient`), hence path connected and
  simply connected.
* *$`K` meets every component of $`G`.* The inclusion $`K \to G` induces a bijection on connected
  components
  ({forward}`TauCeti.FiniteCartanMatrixModel.connectedComponentsMap_subtypeVal_bijective`):
  $`g = k \cdot \widetilde{\exp}(X)` is joined to $`k` by the connected set
  $`k \cdot \widetilde{\exp}(\mathfrak{p}_H)`, and the Cartan projection $`g \mapsto k` is a
  continuous retraction of $`G` onto $`K`.

For $`G = \operatorname{GL}(N, \mathbb{R})` these are the classical statements that
$`\operatorname{GL}(N, \mathbb{R}) / O(N)` is homeomorphic to the space of symmetric matrices and
that $`O(N)` meets both components of $`\operatorname{GL}(N, \mathbb{R})`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (Theorem 6.31: $`G / K` is diffeomorphic to
  $`\mathfrak{p}` and $`K` meets every component of $`G`).
* V. Platonov, A. Rapinchuk and I. Rapinchuk, _Algebraic Groups and Number Theory_, vol. 1,
  second edition, Cambridge University Press, 2023, §3.2, Proposition 3.26.
-/

public section

noncomputable section

namespace TauCeti.FiniteCartanMatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G] (M : FiniteCartanMatrixModel G)

variable [IsTopologicalGroup G]

/-- The map $`G \to \mathfrak{p}_H`, $`g \mapsto -X` for $`X` the $`\mathfrak{p}_H`-coordinate of
$`g^{-1}`, which is constant on the left cosets of $`K`. -/
private def cosetCoord (g : G) : M.H.hermitianLieSubmodule :=
  -(M.cartanHomeomorph.symm g⁻¹).2

private theorem cosetCoord_coverExp (X : M.H.hermitianLieSubmodule) :
    M.cosetCoord (M.coverExp X) = X := by
  rw [cosetCoord, ← coverExp_neg, cartanHomeomorph_symm_coverExp, neg_neg]

private theorem continuous_cosetCoord : Continuous M.cosetCoord :=
  (continuous_snd.comp (M.cartanHomeomorph.symm.continuous.comp continuous_inv)).neg

private theorem cosetCoord_mul (g : G) (k : M.compactSubgroup) :
    M.cosetCoord (g * k) = M.cosetCoord g := by
  rw [cosetCoord, cosetCoord, mul_inv_rev, ← Subgroup.coe_inv, cartanHomeomorph_symm_mul]

/-- Every $`g \in G` lies in the coset $`\widetilde{\exp}(X) \cdot K` of its coordinate $`X`. -/
private theorem coverExp_cosetCoord_mk (g : G) :
    (QuotientGroup.mk (M.coverExp (M.cosetCoord g)) : G ⧸ M.compactSubgroup) = g := by
  set p := M.cartanHomeomorph.symm g⁻¹
  have hg : g⁻¹ = p.1 * M.coverExp p.2 := by
    rw [← cartanHomeomorph_apply, Homeomorph.apply_symm_apply]
  have he : M.coverExp (M.cosetCoord g) = g * p.1 := by
    have hc : M.cosetCoord g = -p.2 := rfl
    rw [hc, coverExp_neg, ← inv_inj, inv_inv, mul_inv_rev, hg, inv_mul_cancel_left]
  rw [he, QuotientGroup.mk_mul_of_mem _ p.1.property]

/-- *The symmetric space $`G / K` of a model is homeomorphic to $`\mathfrak{p}_H`*:
$`X \in \mathfrak{p}_H` corresponds to the coset $`\widetilde{\exp}(X) \cdot K`. -/
def quotientHomeomorph : G ⧸ M.compactSubgroup ≃ₜ M.H.hermitianLieSubmodule where
  toFun := Quotient.lift M.cosetCoord fun a b hab ↦ by
    obtain ⟨k, rfl⟩ : ∃ k : M.compactSubgroup, b = a * k :=
      ⟨⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab⟩, by simp⟩
    exact (M.cosetCoord_mul a k).symm
  invFun X := QuotientGroup.mk (M.coverExp X)
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g => exact M.coverExp_cosetCoord_mk g
  right_inv X := M.cosetCoord_coverExp X
  continuous_toFun := M.continuous_cosetCoord.quotient_lift _
  continuous_invFun := continuous_quot_mk.comp M.continuous_coverExp

/-- The point of $`\mathfrak{p}_H` of the coset $`g \cdot K` is $`-X`, for $`X` the
$`\mathfrak{p}_H`-coordinate of $`g^{-1}`. -/
theorem quotientHomeomorph_mk (g : G) :
    M.quotientHomeomorph (QuotientGroup.mk g) = -(M.cartanHomeomorph.symm g⁻¹).2 :=
  (rfl)

/-- The coset corresponding to $`X \in \mathfrak{p}_H` is $`\widetilde{\exp}(X) \cdot K`. -/
@[simp]
theorem quotientHomeomorph_symm_apply (X : M.H.hermitianLieSubmodule) :
    M.quotientHomeomorph.symm X = QuotientGroup.mk (M.coverExp X) :=
  (rfl)

/-- *The symmetric space $`G / K` of a model is contractible*, being homeomorphic to the real
vector space $`\mathfrak{p}_H`; in particular it is path connected and simply connected. -/
theorem contractibleSpace_quotient : ContractibleSpace (G ⧸ M.compactSubgroup) :=
  M.quotientHomeomorph.contractibleSpace

/-- *$`K` meets every connected component of {lean}`G`*, and the inclusion $`K \to G` induces a
bijection on connected components. -/
theorem connectedComponentsMap_subtypeVal_bijective :
    Function.Bijective
      (continuous_subtypeVal (p := (· ∈ M.compactSubgroup))).connectedComponentsMap := by
  have hr : Continuous fun g ↦ (M.cartanHomeomorph.symm g).1 :=
    continuous_fst.comp M.cartanHomeomorph.symm.continuous
  -- the Cartan projection `G → K` retracts `G` onto `K`
  refine ⟨Function.LeftInverse.injective (g := hr.connectedComponentsMap) fun c ↦ ?_,
    fun c ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk, cartanHomeomorph_symm_coe]
  · obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
    set p := M.cartanHomeomorph.symm g
    refine ⟨ConnectedComponents.mk p.1, ?_⟩
    rw [Continuous.connectedComponentsMap_mk, ConnectedComponents.coe_eq_coe']
    -- `g = k * exp~ X` and `k = k * exp~ 0` lie in the connected set `k * exp~ 𝔭_H`
    have hconn : IsPreconnected (Set.range fun X ↦ M.cartanHomeomorph (p.1, X)) :=
      isPreconnected_range (M.cartanHomeomorph.continuous.comp (Continuous.prodMk_right p.1))
    refine hconn.subset_connectedComponent ⟨p.2, Homeomorph.apply_symm_apply _ g⟩ ⟨0, ?_⟩
    simp

end TauCeti.FiniteCartanMatrixModel
