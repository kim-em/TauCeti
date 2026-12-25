/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AddBasepoint.Grading
public import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Grading
public import TauCeti.LowDimTopology.Heegaard.Stabilization.Flavor
public import TauCeti.LowDimTopology.Heegaard.StableInvariant
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov grading of the hat homology under the two stabilizations

The hat homology $`\widetilde{HF}(D)` of a multipointed Heegaard diagram $`D` is unchanged by a
stabilization of type $`g` and is tensored with the two-dimensional space $`W` by a stabilization of
type $`b`, the addition of a basepoint in a region already containing one
({name}`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv`,
{name}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv`). This file records the Maslov
gradings in these identifications. For a Maslov grading $`gr` of $`D`, graded by
{name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.hatHomologyGrading`:

* *Type $`g`.* The stabilized diagram carries the Maslov grading $`x \cup \{x_0\} \mapsto gr(x)`
  ({name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.stabilize`), and the identification of hat
  homologies has degree zero
  ({forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_hatHomologyStabilizeEquiv`): the degree-$`q`
  pieces agree ({forward}`TauCeti.HeegaardRegionSystem.hatHomologyStabilizePieceEquiv`).
* *Type $`b`.* The diagram with an added basepoint carries the Maslov grading
  $`(x, k) \mapsto gr(x) - k` ({name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.addBasepoint`),
  in which the two generators of $`W` sit in degrees $`0` and $`-1`. So the degree-$`q` piece of the
  new hat homology is the product of the degree-$`q` and degree-$`(q + 1)` pieces of the old one
  ({forward}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`), and its dimension is
  the sum of theirs
  ({forward}`TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_addBasepoint_piece`). This is
  the graded form of $`\widetilde{HF}(D') \cong \widetilde{HF}(D) \otimes W`, with $`W` having its
  two generators one degree apart. For the diagram of $`S^3` with two basepoints the hat homology is
  one-dimensional in degrees $`0` and $`-1` and zero elsewhere
  ({forward}`TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_lensSpace_one_addBasepoint_piece`).

The splitting comes from the splitting of the chains of the new diagram into their components at the
generators $`(x, 0)` and $`(x, 1)`, $`\widehat{CF}_{b+1} \cong \widehat{CF}_b \times \widehat{CF}_b`
({name}`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`), which intertwines the hat
differential with two copies of the old one and has degree zero when the second copy is graded by
$`gr - 1`. As in {module}`TauCeti.LowDimTopology.Heegaard.StableInvariant`, the vanishing of
$`\partial \circ \partial` is a hypothesis, and no niceness is assumed.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.hatHomologyStabilizePieceEquiv`: the degree-$`q` pieces of
  the hat homologies before and after a stabilization of type $`g`.
* {forward}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`: the degree-$`q` piece
  of the hat homology after adding a basepoint, as the product of the degree-$`q` and
  degree-$`(q + 1)` pieces before.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.isHomogeneous_hatHomologyStabilizeEquiv`: a stabilization
  of type $`g` preserves the Maslov grading of hat homology.
* {forward}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv_coe`: on a class of degree
  $`q`, the identification $`\widetilde{HF}(D') \cong \widetilde{HF}(D) \otimes W` is given by the
  two components of {forward}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`.
* {forward}`TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_stabilize_piece` and
  {forward}`TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_addBasepoint_piece`: the graded
  dimensions after the two stabilizations.
* {forward}`TauCeti.HeegaardRegionSystem.finrank_hatHomologyGrading_lensSpace_one_addBasepoint_piece`:
  the graded dimensions of the hat homology of the twice-pointed $`S^3`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. *231* (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §§6–7 (the stable invariant, with each additional basepoint tensoring the hat homology with a
  two-dimensional factor whose generators differ in degree by one).
-/

public section

open Module

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}
  {gr : H.Generator → ℚ}

/-! ### Stabilization of type $`g` -/

section Stabilize

variable (r₀ : Region)

/-- *A stabilization of type $`g` preserves the Maslov grading of hat homology.* The identification
{name}`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv` has degree zero, for the grading of
the hat homology of the original diagram by a Maslov grading {lean}`gr` and that of the stabilized
diagram by the Maslov grading $`x \cup \{x_0\} \mapsto gr(x)`. -/
theorem isHomogeneous_hatHomologyStabilizeEquiv (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    LinearMap.IsHomogeneous (H.hatHomologyStabilizeEquiv r₀ hd).toLinearMap
      (h.hatHomologyGrading hd).piece
      ((h.stabilize r₀).hatHomologyGrading
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece 0 := by
  have hgr : (fun x => (gr ∘ (H.stabilizeGeneratorEquiv r₀).symm) (H.stabilizeGenerator r₀ x)) =
      gr := funext fun x => by simp [← stabilizeGeneratorEquiv_apply]
  have hf := H.isHomogeneous_stabilizeChainEquiv_hatGrading r₀
    (gr ∘ (H.stabilizeGeneratorEquiv r₀).symm)
  rw [hgr] at hf
  rw [hatHomologyStabilizeEquiv_def, IsMaslovGrading.hatHomologyGrading_def,
    IsMaslovGrading.hatHomologyGrading_def]
  exact (H.hatGrading (ZMod 2) gr).isHomogeneous_homologyEquiv _ _ _ hd _ _ hf

/-- *The pieces of hat homology after a stabilization of type $`g`.* The identification
{name}`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv` restricts to the degree-{lean}`q`
pieces, for the Maslov grading {lean}`gr` of the original diagram and
$`x \cup \{x_0\} \mapsto gr(x)` of the stabilized one. -/
noncomputable def hatHomologyStabilizePieceEquiv (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (q : ℚ) :
    (h.hatHomologyGrading hd).piece q ≃ₗ[ZMod 2]
      ((h.stabilize r₀).hatHomologyGrading
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece q :=
  (H.isHomogeneous_hatHomologyStabilizeEquiv r₀ h hd).pieceEquiv q

/-- The piece equivalence {name}`TauCeti.HeegaardRegionSystem.hatHomologyStabilizePieceEquiv` is
{name}`TauCeti.HeegaardRegionSystem.hatHomologyStabilizeEquiv` on underlying classes. -/
@[simp]
theorem coe_hatHomologyStabilizePieceEquiv_apply (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (q : ℚ)
    (y : (h.hatHomologyGrading hd).piece q) :
    (H.hatHomologyStabilizePieceEquiv r₀ h hd q y :
        (H.stabilize r₀).hatHomology (stabilizeEuler χ r₀)
          (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)) =
      H.hatHomologyStabilizeEquiv r₀ hd y :=
  LinearMap.IsHomogeneous.coe_pieceEquiv_apply _ q y

/-- *A stabilization of type $`g` preserves the graded dimensions of hat homology.* -/
theorem finrank_hatHomologyGrading_stabilize_piece (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (q : ℚ) :
    finrank (ZMod 2) (((h.stabilize r₀).hatHomologyGrading
        (H.hatDifferential_stabilize_comp_self_eq_zero r₀ hd)).piece q) =
      finrank (ZMod 2) ((h.hatHomologyGrading hd).piece q) :=
  (H.hatHomologyStabilizePieceEquiv r₀ h hd q).finrank_eq.symm

end Stabilize

/-! ### Stabilization of type $`b` -/

section AddBasepoint

variable {r₀ : Region}

/-- *The pieces of hat homology after adding a basepoint.* For a basepoint added in a region
containing a basepoint, a stabilization of type $`b`, and a Maslov grading {lean}`gr` of the
original diagram, the degree-{lean}`q` piece of the hat homology of the new diagram, graded by
$`(x, k) \mapsto gr(x) - k`, is the product of the degree-{lean}`q` and degree-$`(q + 1)` pieces of
the original hat homology. The first factor comes from the cycles supported on the generators
$`(x, 0)`, the second from those supported on the generators $`(x, 1)`. -/
noncomputable def hatHomologyAddBasepointPieceEquiv (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) :
    ((h.addBasepoint r₀).hatHomologyGrading
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q ≃ₗ[ZMod 2]
      (h.hatHomologyGrading hd).piece q × (h.hatHomologyGrading hd).piece (q + 1) :=
  -- The splitting of the chains is a degree-zero chain isomorphism onto two copies of `CF̂_b`,
  -- the second graded by `gr - 1`; its homology is graded componentwise.
  LinearEquiv.ofEq _ _ (by rw [IsMaslovGrading.hatHomologyGrading_def]) ≪≫ₗ
    (InternalGrading.isHomogeneous_homologyEquiv
      ((H.addBasepoint r₀).hatGrading (ZMod 2) (H.addBasepointGrading r₀ gr))
      ((H.hatGrading (ZMod 2) gr).prod ((H.hatGrading (ZMod 2) gr).shift 1))
      (h.addBasepoint r₀).isHomogeneous_hatDifferential
      ((H.hatGrading (ZMod 2) gr).prod_piece_eq ((H.hatGrading (ZMod 2) gr).shift 1) ▸
        h.isHomogeneous_hatDifferential.prodMap
          (LinearMap.isHomogeneous_shift_piece_iff.2 h.isHomogeneous_hatDifferential))
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
      (LinearMap.prodMap_comp_prodMap_eq_zero hd hd)
      (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀)
      (H.isHomogeneous_addBasepointChainProdEquiv r₀ gr)).pieceEquiv q ≪≫ₗ
    (H.hatGrading (ZMod 2) gr).homologyProdPieceEquiv ((H.hatGrading (ZMod 2) gr).shift 1)
      h.isHomogeneous_hatDifferential
      (LinearMap.isHomogeneous_shift_piece_iff.2 h.isHomogeneous_hatDifferential) hd hd q ≪≫ₗ
    LinearEquiv.prodCongr (LinearEquiv.ofEq _ _ (by rw [IsMaslovGrading.hatHomologyGrading_def]))
      (LinearEquiv.ofEq _ _ (by
        rw [InternalGrading.homology_shift, InternalGrading.shift_piece,
          IsMaslovGrading.hatHomologyGrading_def]))

/-- The first component of {name}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv` is
the class of the component at the generators $`(x, 0)`: the first component of the map induced on
homology by the splitting of the chains
({name}`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`), followed by the identification of
the homology of a product with the product of the homologies. -/
theorem coe_hatHomologyAddBasepointPieceEquiv_apply_fst (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (y : ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q y).1 : H.hatHomology χ hd) =
      ((H.hatDifferential χ).homologyProdEquiv (H.hatDifferential χ) hd hd
        ((H.addBasepointChainProdEquiv r₀).homologyEquiv
          (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
          (LinearMap.prodMap_comp_prodMap_eq_zero hd hd)
          (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀) y)).1 := by
  simp [hatHomologyAddBasepointPieceEquiv]

/-- The second component of {name}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`
is the class of the component at the generators $`(x, 1)`. -/
theorem coe_hatHomologyAddBasepointPieceEquiv_apply_snd (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (y : ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q y).2 : H.hatHomology χ hd) =
      ((H.hatDifferential χ).homologyProdEquiv (H.hatDifferential χ) hd hd
        ((H.addBasepointChainProdEquiv r₀).homologyEquiv
          (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)
          (LinearMap.prodMap_comp_prodMap_eq_zero hd hd)
          (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀) y)).2 := by
  simp [hatHomologyAddBasepointPieceEquiv]

/-- {name}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv` sends the class of a
cycle {lean}`z` of degree {lean}`q` to a pair whose first component is the class of the component of
{lean}`z` at the generators $`(x, 0)`
({name}`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`). -/
@[simp]
theorem coe_hatHomologyAddBasepointPieceEquiv_mk_fst (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (z : LinearMap.ker ((H.addBasepoint r₀).hatDifferential (addBasepointEuler χ r₀)))
    (hz : Submodule.Quotient.mk z ∈ ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q ⟨Submodule.Quotient.mk z, hz⟩).1 :
        H.hatHomology χ hd) =
      Submodule.Quotient.mk ⟨(H.addBasepointChainProdEquiv r₀ z.val).1,
        LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp
          (LinearMap.map_mem_ker_of_comp_eq (H.addBasepointChainProdEquiv r₀).toLinearMap
            (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀) z.property)) :)⟩ := by
  simp [coe_hatHomologyAddBasepointPieceEquiv_apply_fst]

/-- {name}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv` sends the class of a
cycle {lean}`z` of degree {lean}`q` to a pair whose second component is the class of the component
of {lean}`z` at the generators $`(x, 1)`
({name}`TauCeti.HeegaardRegionSystem.addBasepointChainProdEquiv`). -/
@[simp]
theorem coe_hatHomologyAddBasepointPieceEquiv_mk_snd (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (z : LinearMap.ker ((H.addBasepoint r₀).hatDifferential (addBasepointEuler χ r₀)))
    (hz : Submodule.Quotient.mk z ∈ ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q ⟨Submodule.Quotient.mk z, hz⟩).2 :
        H.hatHomology χ hd) =
      Submodule.Quotient.mk ⟨(H.addBasepointChainProdEquiv r₀ z.val).2,
        LinearMap.mem_ker.mpr (congrArg Prod.snd (LinearMap.mem_ker.mp
          (LinearMap.map_mem_ker_of_comp_eq (H.addBasepointChainProdEquiv r₀).toLinearMap
            (H.addBasepointChainProdEquiv_comp_hatDifferential r₀ hr₀) z.property)) :)⟩ := by
  simp [coe_hatHomologyAddBasepointPieceEquiv_apply_snd]

/-- *The graded and ungraded identifications agree.* For a class {lean}`y` of degree {lean}`q` in
the hat homology after adding a basepoint,
{name}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointEquiv` sends {lean}`y` to
$`y_0 \otimes (1, 0) + y_1 \otimes (0, 1)`, where $`(y_0, y_1)` is the image of {lean}`y` under
{name}`TauCeti.HeegaardRegionSystem.hatHomologyAddBasepointPieceEquiv`, of degrees {lean}`q` and
$`q + 1`. So $`\widetilde{HF}(D') \cong \widetilde{HF}(D) \otimes W` has degree zero when the
generators $`(1, 0)` and $`(0, 1)` of $`W` have degrees $`0` and $`-1`. -/
theorem hatHomologyAddBasepointEquiv_coe (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) (y : ((h.addBasepoint r₀).hatHomologyGrading
      (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) :
    H.hatHomologyAddBasepointEquiv hr₀ hd y =
      ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q y).1 : H.hatHomology χ hd) ⊗ₜ
          ((1, 0) : ZMod 2 × ZMod 2) +
        ((H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q y).2 : H.hatHomology χ hd) ⊗ₜ
          ((0, 1) : ZMod 2 × ZMod 2) := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp

/-- *The graded dimensions of hat homology after adding a basepoint.* For a basepoint added in a
region containing a basepoint, the degree-{lean}`q` piece of the new hat homology has dimension
$`\dim \widehat{HF}_q + \dim \widehat{HF}_{q+1}`: the two-dimensional factor $`W` has its generators
in degrees $`0` and $`-1`. -/
theorem finrank_hatHomologyGrading_addBasepoint_piece (h : H.IsMaslovGrading χ gr)
    (hr₀ : r₀ ∈ Set.range H.basepoint) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) :
    finrank (ZMod 2) (((h.addBasepoint r₀).hatHomologyGrading
        (H.hatDifferential_addBasepoint_comp_self_eq_zero hr₀ hd)).piece q) =
      finrank (ZMod 2) ((h.hatHomologyGrading hd).piece q) +
        finrank (ZMod 2) ((h.hatHomologyGrading hd).piece (q + 1)) := by
  rw [(H.hatHomologyAddBasepointPieceEquiv h hr₀ hd q).finrank_eq, finrank_prod]

end AddBasepoint

/-! ### The twice-pointed sphere -/

/-- *The graded hat homology of the twice-pointed $`S^3`.* Add a second basepoint to the genus-one
diagram of $`S^3 = L(1, 1)`, in the region of its basepoint. With the grading $`(x, k) \mapsto -k`,
its hat homology is one-dimensional in degrees $`0` and $`-1` and zero elsewhere: it is
$`\widetilde{HF}(S^3) \otimes W`, with the two generators of $`W` one degree apart. -/
theorem finrank_hatHomologyGrading_lensSpace_one_addBasepoint_piece (q : ℚ) :
    finrank (ZMod 2)
        ((((isMaslovGrading_lensSpace (p := 1) (q := 1) (r := 0) 0).addBasepoint
            0).hatHomologyGrading
          ((lensSpace 1 1 0).hatDifferential_addBasepoint_comp_self_eq_zero
            ⟨(), lensSpace_basepoint ()⟩
            (hatDifferential_lensSpace_comp_self_eq_zero 1 1 0))).piece q) =
      if q = 0 ∨ q = -1 then 1 else 0 := by
  rw [finrank_hatHomologyGrading_addBasepoint_piece (isMaslovGrading_lensSpace 0)
      ⟨(), lensSpace_basepoint ()⟩ (hatDifferential_lensSpace_comp_self_eq_zero 1 1 0),
    IsMaslovGrading.finrank_hatHomologyGrading_piece_of_hatDifferential_eq_zero _
      hatDifferential_lensSpace,
    IsMaslovGrading.finrank_hatHomologyGrading_piece_of_hatDifferential_eq_zero _
      hatDifferential_lensSpace]
  -- The diagram of `S³` has a single generator, of degree `0`.
  have hcard : Fintype.card (lensSpace 1 1 0).Generator = 1 := by
    rw [← Nat.card_eq_fintype_card,
      ← Nat.card_eq_of_bijective _ (lensSpaceGenerator_bijective (p := 1) (q := 1) (r := 0)),
      Nat.card_unique]
  by_cases h₀ : q = 0
  · subst h₀
    simp [hcard]
  · by_cases h₁ : q = -1
    · subst h₁
      simp [hcard]
    · have h₁' : q + 1 ≠ 0 := fun h => h₁ (eq_neg_of_add_eq_zero_left h)
      simp [Ne.symm h₀, Ne.symm h₁', h₀, h₁]

end HeegaardRegionSystem

end TauCeti
