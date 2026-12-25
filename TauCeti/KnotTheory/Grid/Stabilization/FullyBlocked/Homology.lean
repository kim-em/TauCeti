/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bigraded.Stabilization
public import TauCeti.KnotTheory.Grid.Homology.FullyBlocked.Bigraded
public import TauCeti.KnotTheory.Grid.Stabilization.FullyBlocked.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# The bigraded fully blocked stabilization factor

Let $`G'` be the stabilization of a grid diagram $`G` with an odd number of components that splits
the $`X`-marking of column $`s`. The fully blocked stabilization comparison
{name}`TauCeti.GridDiagram.fullyBlockedHomologyStabilizeXEquivProd` identifies
$`\widetilde{\operatorname{GH}}(G')` with two copies of $`\widetilde{\operatorname{GH}}(G)`. Its
first component, the center part, raises the bidegree by $`(1, 1)`, and its second component, the
reduced off-center homotopy, preserves the bidegree. Hence it commutes with the homogeneous
projections of fully blocked homology and restricts, in every bidegree $`g`, to an equivalence

$`\widetilde{\operatorname{GH}}(G')_g \simeq \widetilde{\operatorname{GH}}(G)_{g + (1, 1)} \times \widetilde{\operatorname{GH}}(G)_g`.

So $`\widetilde{\operatorname{GH}}(G') \cong \widetilde{\operatorname{GH}}(G) \otimes W` as bigraded
vector spaces, with $`W` the two-dimensional space with generators in bidegrees $`(0, 0)` and
$`(-1, -1)`: the Poincaré series of fully blocked homology is multiplied by
{name}`TauCeti.Bigraded.W`. Its class modulo $`\otimes W`-stabilization is therefore unchanged by
this stabilization. The worked $`3 \times 3` unknot example, with series $`W^2`, is in
{module -checked}`TauCeti.KnotTheory.Grid.SmallGrid.Stabilization`.

## Main definitions

* {forward}`TauCeti.OddComponentGridDiagram.fullyBlockedStabilizeXHomologyPieceEquiv`: the
  equivalence
  $`\widetilde{\operatorname{GH}}(G')_g \simeq \widetilde{\operatorname{GH}}(G)_{g + (1, 1)} \times \widetilde{\operatorname{GH}}(G)_g`.

## Main results

* {forward (full := TauCeti.OddComponentGridDiagram.fullyBlockedHomologyStabilizeXEquivProd_bigradedFullyBlockedHomologyProjection)}`fullyBlockedHomologyStabilizeXEquivProd_bigradedFullyBlockedHomologyProjection`:
  the stabilization comparison intertwines the homogeneous projections, with the shift $`(1, 1)` on
  the center component.
* {forward}`TauCeti.OddComponentGridDiagram.finrank_bigradedFullyBlockedHomologyPiece_stabilizeX`:
  the dimension of a piece of $`\widetilde{\operatorname{GH}}(G')` is the sum of the dimensions of
  two pieces of $`\widetilde{\operatorname{GH}}(G)`.
* {forward}`TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_stabilizeX`:
  stabilization multiplies the Poincaré series by $`W`.
* {forward (full := TauCeti.OddComponentGridDiagram.isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_stabilizeX)}`OddComponentGridDiagram.isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_stabilizeX`:
  the stable class of the Poincaré series is unchanged by stabilization.

## References

* Ozsváth--Stipsicz--Szabó, _Grid Homology for Knots and Links_, Section 5.2, for the bigraded
  identification
  $`\widetilde{\operatorname{GH}}(G') \cong \widetilde{\operatorname{GH}}(G) \otimes W`.
* Manolescu--Ozsváth--Szabó--Thurston, _On combinatorial link Floer homology_, Section 3.2.
-/

public section

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (s : Fin n)

local notation "F" => ZMod 2

/-- The stabilization comparison intertwines the homogeneous projections of fully blocked
homology: the center component shifts the bidegree by $`(1, 1)` and the off-center component
preserves it. -/
theorem fullyBlockedHomologyStabilizeXEquivProd_bigradedFullyBlockedHomologyProjection (g : ℤ × ℤ)
    (y : (G.stabilizeX s).val.fullyBlockedHomology) :
    G.val.fullyBlockedHomologyStabilizeXEquivProd s
        ((G.stabilizeX s).bigradedFullyBlockedHomologyProjection g y) =
      (G.bigradedFullyBlockedHomologyProjection (g + (1, 1))
          (G.val.fullyBlockedHomologyStabilizeXEquivProd s y).1,
        G.bigradedFullyBlockedHomologyProjection g
          (G.val.fullyBlockedHomologyStabilizeXEquivProd s y).2) := by
  induction y using Submodule.Quotient.induction_on with
  | H z =>
    -- The ascription states the computation lemma at `(G.stabilizeX s).1`, the diagram `z` lives
    -- over; it is only definitionally the one in the lemma, so `rw` cannot match it unannotated.
    rw [bigradedFullyBlockedHomologyProjection_mk,
      show G.val.fullyBlockedHomologyStabilizeXEquivProd s
          (Submodule.Quotient.mk z : (G.stabilizeX s).val.fullyBlockedHomology) = _ from
        G.val.fullyBlockedHomologyStabilizeXEquivProd_mk s z]
    refine (G.val.fullyBlockedHomologyStabilizeXEquivProd_mk s _).trans ?_
    simp only [bigradedFullyBlockedHomologyProjection_mk, Prod.mk.injEq]
    constructor <;> congr 1 <;> ext1
    · refine (G.val.coe_fst_fullyBlockedStabilizeXCycles s _).trans
        ((G.fst_fullyBlockedStabilizeXMap_bigradedChainInclusion s g z).trans ?_)
      simp only [G.val.coe_fst_fullyBlockedStabilizeXCycles s z]
    · refine (G.val.coe_snd_fullyBlockedStabilizeXCycles s _).trans
        ((G.snd_fullyBlockedStabilizeXMap_bigradedChainInclusion s g z).trans ?_)
      simp only [G.val.coe_snd_fullyBlockedStabilizeXCycles s z]

/-- The center component of the stabilization comparison sends the bidegree-{lean}`g` piece into the
bidegree-$`(g + (1, 1))` piece. -/
theorem fst_fullyBlockedHomologyStabilizeXEquivProd_mem {g : ℤ × ℤ}
    {y : (G.stabilizeX s).val.fullyBlockedHomology}
    (hy : y ∈ (G.stabilizeX s).bigradedFullyBlockedHomologyPiece g) :
    (G.val.fullyBlockedHomologyStabilizeXEquivProd s y).1 ∈
      G.bigradedFullyBlockedHomologyPiece (g + (1, 1)) := by
  rw [← (mem_bigradedFullyBlockedHomologyPiece_iff _).mp hy,
    fullyBlockedHomologyStabilizeXEquivProd_bigradedFullyBlockedHomologyProjection]
  exact G.bigradedFullyBlockedHomologyProjection_mem _ _

/-- The off-center component of the stabilization comparison preserves the bidegree-{lean}`g`
piece. -/
theorem snd_fullyBlockedHomologyStabilizeXEquivProd_mem {g : ℤ × ℤ}
    {y : (G.stabilizeX s).val.fullyBlockedHomology}
    (hy : y ∈ (G.stabilizeX s).bigradedFullyBlockedHomologyPiece g) :
    (G.val.fullyBlockedHomologyStabilizeXEquivProd s y).2 ∈
      G.bigradedFullyBlockedHomologyPiece g := by
  rw [← (mem_bigradedFullyBlockedHomologyPiece_iff _).mp hy,
    fullyBlockedHomologyStabilizeXEquivProd_bigradedFullyBlockedHomologyProjection]
  exact G.bigradedFullyBlockedHomologyProjection_mem _ _

/-- The restriction of the stabilization comparison to the bidegree-{lean}`g` piece. -/
private noncomputable def fullyBlockedStabilizeXHomologyPieceMap (g : ℤ × ℤ) :
    (G.stabilizeX s).bigradedFullyBlockedHomologyPiece g →ₗ[F]
      G.bigradedFullyBlockedHomologyPiece (g + (1, 1)) × G.bigradedFullyBlockedHomologyPiece g :=
  (((LinearMap.fst F _ _ ∘ₗ (G.val.fullyBlockedHomologyStabilizeXEquivProd s).toLinearMap) ∘ₗ
      ((G.stabilizeX s).bigradedFullyBlockedHomologyPiece g).subtype).codRestrict _ fun y =>
      G.fst_fullyBlockedHomologyStabilizeXEquivProd_mem s y.property).prod
    (((LinearMap.snd F _ _ ∘ₗ (G.val.fullyBlockedHomologyStabilizeXEquivProd s).toLinearMap) ∘ₗ
      ((G.stabilizeX s).bigradedFullyBlockedHomologyPiece g).subtype).codRestrict _ fun y =>
      G.snd_fullyBlockedHomologyStabilizeXEquivProd_mem s y.property)

private theorem fullyBlockedStabilizeXHomologyPieceMap_bijective (g : ℤ × ℤ) :
    Function.Bijective (G.fullyBlockedStabilizeXHomologyPieceMap s g) := by
  constructor
  · intro y y' h
    have h₁ := congrArg (fun p => (p.1 : G.val.fullyBlockedHomology)) h
    have h₂ := congrArg (fun p => (p.2 : G.val.fullyBlockedHomology)) h
    exact Subtype.ext ((G.val.fullyBlockedHomologyStabilizeXEquivProd s).injective (Prod.ext h₁ h₂))
  · rintro ⟨u, v⟩
    let y := (G.val.fullyBlockedHomologyStabilizeXEquivProd s).symm (u, v)
    refine ⟨⟨(G.stabilizeX s).bigradedFullyBlockedHomologyProjection g y,
      bigradedFullyBlockedHomologyProjection_mem _ _ _⟩, ?_⟩
    have h := G.fullyBlockedHomologyStabilizeXEquivProd_bigradedFullyBlockedHomologyProjection s g y
    rw [LinearEquiv.apply_symm_apply, (mem_bigradedFullyBlockedHomologyPiece_iff G).mp u.property,
      (mem_bigradedFullyBlockedHomologyPiece_iff G).mp v.property] at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- *The bigraded stabilization factor.* The fully blocked stabilization comparison identifies the
bidegree-{lean}`g` piece of the homology of the stabilized diagram with the product of the pieces of
bidegrees $`g + (1, 1)` and {lean}`g` of the homology of the original diagram. These are the two
summands of $`\widetilde{\operatorname{GH}}(G) \otimes W` in bidegree {lean}`g`. -/
noncomputable def fullyBlockedStabilizeXHomologyPieceEquiv (g : ℤ × ℤ) :
    (G.stabilizeX s).bigradedFullyBlockedHomologyPiece g ≃ₗ[F]
      G.bigradedFullyBlockedHomologyPiece (g + (1, 1)) × G.bigradedFullyBlockedHomologyPiece g :=
  LinearEquiv.ofBijective _ (G.fullyBlockedStabilizeXHomologyPieceMap_bijective s g)

/-- The first component of the piece equivalence is the center component of the stabilization
comparison. -/
@[simp]
theorem coe_fst_fullyBlockedStabilizeXHomologyPieceEquiv_apply (g : ℤ × ℤ)
    (y : (G.stabilizeX s).bigradedFullyBlockedHomologyPiece g) :
    ((G.fullyBlockedStabilizeXHomologyPieceEquiv s g y).1 : G.val.fullyBlockedHomology) =
      (G.val.fullyBlockedHomologyStabilizeXEquivProd s
        (y : (G.stabilizeX s).val.fullyBlockedHomology)).1 :=
  (rfl)

/-- The second component of the piece equivalence is the off-center component of the
stabilization comparison. -/
@[simp]
theorem coe_snd_fullyBlockedStabilizeXHomologyPieceEquiv_apply (g : ℤ × ℤ)
    (y : (G.stabilizeX s).bigradedFullyBlockedHomologyPiece g) :
    ((G.fullyBlockedStabilizeXHomologyPieceEquiv s g y).2 : G.val.fullyBlockedHomology) =
      (G.val.fullyBlockedHomologyStabilizeXEquivProd s
        (y : (G.stabilizeX s).val.fullyBlockedHomology)).2 :=
  (rfl)

/-- The dimension of a homogeneous piece of the fully blocked homology of the stabilized diagram
is the sum of the dimensions of the pieces of bidegrees $`g + (1, 1)` and {lean}`g` of the original
homology. -/
theorem finrank_bigradedFullyBlockedHomologyPiece_stabilizeX (g : ℤ × ℤ) :
    Module.finrank F ((G.stabilizeX s).bigradedFullyBlockedHomologyPiece g) =
      Module.finrank F (G.bigradedFullyBlockedHomologyPiece (g + (1, 1))) +
        Module.finrank F (G.bigradedFullyBlockedHomologyPiece g) := by
  rw [(G.fullyBlockedStabilizeXHomologyPieceEquiv s g).finrank_eq, Module.finrank_prod]

/-- *Stabilization multiplies the Poincaré series by $`W`.* The Poincaré series of the fully
blocked homology of the stabilization splitting an $`X`-marking is that of the original diagram
times the series $`W` of the stabilization factor. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_stabilizeX :
    (G.stabilizeX s).bigradedFullyBlockedHomologyPoincareSeries =
      G.bigradedFullyBlockedHomologyPoincareSeries * Bigraded.W := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  rw [Bigraded.coeff_mul_W, coeff_bigradedFullyBlockedHomologyPoincareSeries,
    coeff_bigradedFullyBlockedHomologyPoincareSeries,
    coeff_bigradedFullyBlockedHomologyPoincareSeries,
    finrank_bigradedFullyBlockedHomologyPiece_stabilizeX, add_comm]

/-- The class of the Poincaré series of fully blocked homology modulo $`\otimes W`-stabilization is
unchanged by the stabilization splitting an $`X`-marking. -/
theorem isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_stabilizeX :
    Bigraded.IsStablyEquiv (G.stabilizeX s).bigradedFullyBlockedHomologyPoincareSeries
      G.bigradedFullyBlockedHomologyPoincareSeries := by
  rw [bigradedFullyBlockedHomologyPoincareSeries_stabilizeX, ← pow_one Bigraded.W]
  exact Bigraded.isStablyEquiv_mul_W_pow _ 1

end TauCeti.OddComponentGridDiagram
