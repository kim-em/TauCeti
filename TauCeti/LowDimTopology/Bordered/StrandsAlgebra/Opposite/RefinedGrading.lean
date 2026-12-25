/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Opposite.Basic
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.RefinedGrading
import TauCeti.Algebra.Group.Subgroup.Pointwise
import scripts.DocRoles

set_option doc.verso true

/-!
# The refined grading under orientation reversal

The algebra of the reversed pointed matched circle is the opposite algebra,
$`A(-Z) \cong A(Z)^{\mathrm{op}}` ({name}`TauCeti.StrandsAlgebra.matchedRevAlgEquiv`), and on the
unrefined grading group the reversal is the anti-isomorphism $`R : G'(n) \simeq G'(n)^{\mathrm{op}}`
that keeps the Maslov component and negates the boundary ({name}`TauCeti.StrandGradingGroup.rev`).
The reversal $`R_{\mathrm{ch}}` keeping the boundary of a class as a $`0`-chain
({name}`TauCeti.StrandGradingGroup.revChain`), which grades type $`D` structures, differs from $`R`
by negating the boundary. This file carries $`R` over to the *refined* grading of Lipshitz, Ozsváth
and Thurston, with values in the group $`G(Z)`, which is the grading compatible with gluing bordered
Heegaard diagrams. It is the grading-level input for passing between right modules over $`A(Z)` and
left modules over $`A(-Z)`, as in the pairing of type $`A` and type $`D` invariants.

Three facts make this work, for a matching $`M` and the same matching
{forward_lean (ns := TauCeti.StrandGradingGroup)}`M ∘ OrderDual.ofDual` read on the reversed order,
and likewise for a relabelling of the points along an order isomorphism.

* The reversal carries $`\operatorname{matchedSubgroup}(M)` onto
  $`\operatorname{matchedSubgroup}(M \circ \operatorname{ofDual})`, since it negates the boundary
  and $`M_*` is linear ({forward}`TauCeti.StrandGradingGroup.unop_reverse_mem_matchedSubgroup_iff`).
  So it restricts to an anti-isomorphism $`G(Z) \simeq G(-Z)^{\mathrm{op}}`
  ({forward}`TauCeti.StrandGradingGroup.matchedRev`).
* Grading refinement data $`\psi` for $`M`, with $`M_*(\partial\psi(s)) = s - s_0`, give grading
  refinement data for the reversed matching with the same base set, $`s \mapsto R(\psi(s))^{-1}`
  ({forward}`TauCeti.MatchedGradingRefinement.reverse`): the inverse undoes the sign of the
  boundary.
* With these data, rotating a diagram by half a turn reverses its refined grading,
  $`\operatorname{gr}(\operatorname{reverse}(\varphi)) = R(\operatorname{gr}(\varphi))`
  ({forward}`TauCeti.MatchedGradingRefinement.grading_reverse`). For $`\varphi : S \to T` the
  rotated diagram runs from $`T` to $`S`, and $`R` reverses the order of the product
  $`\psi(M(S)) gr'(\varphi) \psi(M(T))^{-1}`, so the inverses in the reversed data are exactly what
  is needed.

Consequently the anti-automorphism of the strands algebra on $`\{1, \ldots, n\}` carries the part of
refined grading $`g` onto the part of refined grading $`R(g)`
({forward}`TauCeti.MatchedGradingRefinement.unop_revAlgEquiv_mem_gradedPart_iff`). Since the
isomorphism $`A(Z) \cong A(-Z)^{\mathrm{op}}` is its restriction
({name}`TauCeti.StrandsAlgebra.coe_unop_matchedRevAlgEquiv`), the same holds for the matched
subalgebras. Reversing twice gives back the original data up to the identification
$`\alpha \simeq o \alpha^{odod}` ({forward}`TauCeti.MatchedGradingRefinement.reverse_reverse`).

## Main definitions

* {forward}`TauCeti.StrandGradingGroup.matchedMap`,
  {forward}`TauCeti.StrandGradingGroup.matchedReverse`,
  {forward}`TauCeti.StrandGradingGroup.matchedRev`: the restrictions of relabelling and reversal to
  the groups $`G' \sqcap \operatorname{matchedSubgroup}(M)`, the last being the anti-isomorphism
  $`G(Z) \simeq G(-Z)^{\mathrm{op}}`. They are {name}`TauCeti.Subgroup.congrOfMapEq` applied to the
  identification of the image ({forward}`TauCeti.StrandGradingGroup.map_gPrime_inf_matchedSubgroup`,
  {forward}`TauCeti.StrandGradingGroup.map_reverse_gPrime_inf_matchedSubgroup`).
* {forward}`TauCeti.MatchedGradingRefinement.map`,
  {forward}`TauCeti.MatchedGradingRefinement.reverse`,
  {forward}`TauCeti.MatchedGradingRefinement.rev`: grading refinement data transported along a
  relabelling, along the reversal of the order, and to the reversed pointed matched circle.

## Main results

* {forward}`TauCeti.StrandGradingGroup.unop_revChain_mem_matchedSubgroup_iff`,
  {forward}`TauCeti.StrandGradingGroup.unop_revChain_mem_gPrime_inf_matchedSubgroup_iff`: the
  reversal $`R_{\mathrm{ch}}` keeping classes as chains also carries
  $`\operatorname{matchedSubgroup}(M)` onto
  $`\operatorname{matchedSubgroup}(M \circ \operatorname{Fin.rev})`, and so $`G(Z)` onto
  $`G(-Z)`.
* {forward}`TauCeti.StrandGradingGroup.unop_map_revChain_conj_smul`: $`R_{\mathrm{ch}}` turns
  conjugation by $`a` into conjugation by $`R_{\mathrm{ch}}(a)^{-1}`.
* {forward}`TauCeti.MatchedGradingRefinement.shift_compl_rev`: the data
  $`\operatorname{compl}(\operatorname{rev}(\psi))` are the reverse
  $`s \mapsto R_{\mathrm{ch}}(\psi(s^c))^{-1}` of grading refinement data of Lipshitz, Ozsváth and
  Thurston, used for the type $`D` structures over $`A(-Z)`.
* {forward}`TauCeti.MatchedGradingRefinement.grading_map`,
  {forward}`TauCeti.MatchedGradingRefinement.grading_reverse`,
  {forward}`TauCeti.MatchedGradingRefinement.grading_rev`: the refined gradings of relabelled and
  rotated diagrams.
* {forward}`TauCeti.MatchedGradingRefinement.mapAlgEquiv_mem_gradedPart_iff`,
  {forward}`TauCeti.MatchedGradingRefinement.unop_reverseAlgEquiv_mem_gradedPart_iff`,
  {forward}`TauCeti.MatchedGradingRefinement.unop_revAlgEquiv_mem_gradedPart_iff`: the isomorphisms
  of strands algebras carry refined graded parts onto refined graded parts.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math.
  Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.2 (the
  orientation reversal $`-Z`), §3.3.2 (the group $`G(Z)` and the grading refinement data (3.44)),
  §10.4 (the anti-homomorphism of grading groups induced by orientation reversal) and §10.5 (the
  reverse of grading refinement data).
-/

public section

noncomputable section

open Finset OrderDual MulOpposite

open scoped Pointwise

namespace TauCeti

variable {α γ β : Type*} [LinearOrder α] [Fintype α] [LinearOrder γ] [Fintype γ] [DecidableEq β]
  {M : α → β} {M' : γ → β}

namespace StrandGradingGroup

/-! ### The subgroup $`\operatorname{matchedSubgroup}(M)` under relabelling and reversal -/

/-- Relabelling the points along an order isomorphism carrying {lean}`M` to {lean}`M'` does not
change the sums of the boundary over the fibres of the matching. -/
theorem pushBoundary_boundary_map (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i)
    (g : StrandGradingGroup α) :
    pushBoundary M' (map e g).boundary = pushBoundary M g.boundary := by
  have hM' : M' ∘ e.toEquiv = M := funext hM
  have hb : (map e g).boundary ∘ e.toEquiv = g.boundary := by
    ext
    simp
  rw [← pushBoundary_comp_equiv e.toEquiv, hM', hb]

/-- Reversal negates the sums of the boundary over the fibres of the matching. -/
theorem pushBoundary_boundary_reverse (g : StrandGradingGroup α) :
    pushBoundary (M ∘ ofDual) (reverse g).unop.boundary = -pushBoundary M g.boundary := by
  rw [← pushBoundary_comp_equiv ofDual M, ← map_neg]
  congr 1
  ext
  simp

/-- Relabelling along an order isomorphism carrying {lean}`M` to {lean}`M'` identifies the subgroups
of classes whose boundary cancels along the matching. -/
theorem map_mem_matchedSubgroup_iff (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i)
    {g : StrandGradingGroup α} : map e g ∈ matchedSubgroup M' ↔ g ∈ matchedSubgroup M := by
  rw [mem_matchedSubgroup, mem_matchedSubgroup, pushBoundary_boundary_map e hM]

/-- Reversal carries {lean}`matchedSubgroup M` onto the subgroup of the same matching on the
reversed order. -/
@[simp]
theorem unop_reverse_mem_matchedSubgroup_iff {g : StrandGradingGroup α} :
    (reverse g).unop ∈ matchedSubgroup (M ∘ ofDual) ↔ g ∈ matchedSubgroup M := by
  rw [mem_matchedSubgroup, mem_matchedSubgroup, pushBoundary_boundary_reverse, neg_eq_zero]

/-- The orientation reversal of the grading group of $`\{1, \ldots, n\}` carries
{lean}`matchedSubgroup M` onto {lean}`matchedSubgroup (M ∘ Fin.rev)`, the subgroup for the pairs of
the reversed matched circle. -/
@[simp]
theorem unop_rev_mem_matchedSubgroup_iff {n : ℕ} {M : Fin n → β} {g : StrandGradingGroup (Fin n)} :
    (rev n g).unop ∈ matchedSubgroup (M ∘ Fin.rev) ↔ g ∈ matchedSubgroup M := by
  rw [unop_rev_apply,
    map_mem_matchedSubgroup_iff Fin.revOrderIso (M := M ∘ ofDual) (fun i ↦ by simp),
    unop_reverse_mem_matchedSubgroup_iff]

/-- The reversal keeping classes as chains keeps the sums of the boundary over the fibres of the
matching, read on the reversed matched circle. -/
theorem pushBoundary_boundary_revChain {n : ℕ} {M : Fin n → β} (g : StrandGradingGroup (Fin n)) :
    pushBoundary (M ∘ Fin.rev) (revChain n g).unop.boundary = pushBoundary M g.boundary := by
  have hb : (revChain n g).unop.boundary = g.boundary ∘ Fin.revPerm := by
    ext
    simp
  rw [hb]
  exact pushBoundary_comp_equiv Fin.revPerm M g.boundary

/-- The reversal keeping classes as chains carries {lean}`matchedSubgroup M` onto
{lean}`matchedSubgroup (M ∘ Fin.rev)`, the subgroup for the pairs of the reversed matched circle. -/
@[simp]
theorem unop_revChain_mem_matchedSubgroup_iff {n : ℕ} {M : Fin n → β}
    {g : StrandGradingGroup (Fin n)} :
    (revChain n g).unop ∈ matchedSubgroup (M ∘ Fin.rev) ↔ g ∈ matchedSubgroup M := by
  rw [mem_matchedSubgroup, mem_matchedSubgroup, pushBoundary_boundary_revChain]

/-- The reversal keeping classes as chains carries the group
$`G(Z) = G' \sqcap \operatorname{matchedSubgroup}(M)` onto the group
$`G(-Z) = G' \sqcap \operatorname{matchedSubgroup}(M \circ \operatorname{Fin.rev})` of the
reversed matched circle. -/
theorem unop_revChain_mem_gPrime_inf_matchedSubgroup_iff {n : ℕ} {M : Fin n → β}
    {g : StrandGradingGroup (Fin n)} :
    (revChain n g).unop ∈ gPrime ⊓ matchedSubgroup (M ∘ Fin.rev) ↔
      g ∈ gPrime ⊓ matchedSubgroup M := by
  rw [Subgroup.mem_inf, Subgroup.mem_inf, unop_revChain_mem_gPrime_iff,
    unop_revChain_mem_matchedSubgroup_iff]

/-- The reversal keeping classes as chains turns conjugation by {lean}`a` into conjugation by
$`R_{\mathrm{ch}}(a)^{-1}`: the image of $`aKa^{-1}` is
$`R_{\mathrm{ch}}(a)^{-1} R_{\mathrm{ch}}(K) R_{\mathrm{ch}}(a)`, since $`R_{\mathrm{ch}}` reverses
products. -/
theorem unop_map_revChain_conj_smul {n : ℕ} (a : StrandGradingGroup (Fin n))
    (K : Subgroup (StrandGradingGroup (Fin n))) :
    ((MulAut.conj a • K).map (revChain n).toMonoidHom).unop =
      MulAut.conj (revChain n a).unop⁻¹ • (K.map (revChain n).toMonoidHom).unop := by
  ext b
  rw [mem_conj_smul, Subgroup.mem_unop, Subgroup.mem_unop, Subgroup.mem_map_equiv,
    Subgroup.mem_map_equiv, mem_conj_smul]
  simp only [inv_inv, op_mul, op_inv, op_unop, map_mul, map_inv, MulEquiv.symm_apply_apply,
    mul_assoc]

/-! ### The groups $`G(Z)` under relabelling and reversal -/

/-- Relabelling along an order isomorphism carrying {lean}`M` to {lean}`M'` maps
$`G' \sqcap \operatorname{matchedSubgroup}(M)` onto $`G' \sqcap \operatorname{matchedSubgroup}(M')`.
-/
theorem map_gPrime_inf_matchedSubgroup (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i) :
    (gPrime ⊓ matchedSubgroup M).map (map e : StrandGradingGroup α →* StrandGradingGroup γ) =
      gPrime ⊓ matchedSubgroup M' := by
  ext g
  obtain ⟨g, rfl⟩ := (map e).surjective g
  simp [map_mem_matchedSubgroup_iff e hM]

/-- Reversal maps $`G' \sqcap \operatorname{matchedSubgroup}(M)` onto the opposite of the group of
the same matching on the reversed order. -/
theorem map_reverse_gPrime_inf_matchedSubgroup :
    (gPrime ⊓ matchedSubgroup M).map
        (reverse (α := α) : StrandGradingGroup α →* (StrandGradingGroup αᵒᵈ)ᵐᵒᵖ) =
      (gPrime ⊓ matchedSubgroup (M ∘ ofDual)).op := by
  ext g
  obtain ⟨g, rfl⟩ := reverse.surjective g
  simp

/-- Relabelling the points along an order isomorphism carrying {lean}`M` to {lean}`M'`, as an
isomorphism of the groups $`G' \sqcap \operatorname{matchedSubgroup}(M)` and
$`G' \sqcap \operatorname{matchedSubgroup}(M')`. -/
def matchedMap (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i) :
    ↥(gPrime ⊓ matchedSubgroup M) ≃* ↥(gPrime ⊓ matchedSubgroup M') :=
  Subgroup.congrOfMapEq (map e) (map_gPrime_inf_matchedSubgroup e hM)

@[simp]
theorem coe_matchedMap (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i)
    (g : ↥(gPrime ⊓ matchedSubgroup M)) :
    (matchedMap e hM g : StrandGradingGroup γ) = map e g :=
  Subgroup.coe_congrOfMapEq_apply _ _ g

variable (M) in
/-- *Orientation reversal of the refined grading group.* Reversal restricts to an anti-isomorphism
from $`G' \sqcap \operatorname{matchedSubgroup}(M)` onto the opposite of the group of the same
matching on the reversed order. -/
def matchedReverse :
    ↥(gPrime ⊓ matchedSubgroup M) ≃* (↥(gPrime ⊓ matchedSubgroup (M ∘ ofDual)))ᵐᵒᵖ :=
  (Subgroup.congrOfMapEq reverse map_reverse_gPrime_inf_matchedSubgroup).trans
    (Subgroup.mopMulEquivOp _).symm

@[simp]
theorem coe_unop_matchedReverse (g : ↥(gPrime ⊓ matchedSubgroup M)) :
    ((matchedReverse M g).unop : StrandGradingGroup αᵒᵈ) =
      (reverse (g : StrandGradingGroup α)).unop := by
  simp [matchedReverse]

variable (M) in
/-- *$`G(Z) \cong G(-Z)^{\mathrm{op}}`.* For a matching {lean}`M` of $`\{1, \ldots, n\}`, the
orientation reversal {name}`TauCeti.StrandGradingGroup.rev` restricts to an anti-isomorphism from
$`G' \sqcap \operatorname{matchedSubgroup}(M)` onto the opposite of
$`G' \sqcap \operatorname{matchedSubgroup}(M \circ \operatorname{Fin.rev})`. When {lean}`M` takes
the same value exactly on the pairs of a pointed matched circle $`Z`, these are the groups $`G(Z)`
and $`G(-Z)` of Lipshitz, Ozsváth and Thurston, and this is the reversal matching
{name}`TauCeti.StrandsAlgebra.matchedRevAlgEquiv`. -/
def matchedRev {n : ℕ} (M : Fin n → β) :
    ↥(gPrime ⊓ matchedSubgroup M) ≃* (↥(gPrime ⊓ matchedSubgroup (M ∘ Fin.rev)))ᵐᵒᵖ :=
  (matchedReverse M).trans (MulEquiv.op (matchedMap Fin.revOrderIso fun i ↦ by simp))

@[simp]
theorem coe_unop_matchedRev {n : ℕ} (M : Fin n → β) (g : ↥(gPrime ⊓ matchedSubgroup M)) :
    ((matchedRev M g).unop : StrandGradingGroup (Fin n)) =
      (rev n (g : StrandGradingGroup (Fin n))).unop := by
  simp [matchedRev, MulEquiv.op, unop_rev_apply]

end StrandGradingGroup

namespace MatchedGradingRefinement

open StrandDiagram StrandGradingGroup

variable {s₀ : Finset β}

/-! ### Transporting grading refinement data -/

/-- Grading refinement data transported along an order isomorphism {lean}`e` carrying the matching
{lean}`M` to {lean}`M'`: the element $`\psi(s)` is relabelled along {lean}`e`. -/
def map (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i) (ψ : MatchedGradingRefinement M s₀) :
    MatchedGradingRefinement M' s₀ where
  shiftOf s := StrandGradingGroup.map e (ψ.shiftOf s)
  shiftOf_mem_gPrime s := (map_mem_gPrime_iff e).2 (ψ.shiftOf_mem_gPrime s)
  pushBoundary_boundary_shiftOf s := by
    rw [pushBoundary_boundary_map e hM]
    exact ψ.pushBoundary_boundary_shiftOf s

@[simp]
theorem shiftOf_map (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i) (ψ : MatchedGradingRefinement M s₀)
    (s : {s : Finset β // #s = #s₀}) :
    (ψ.map e hM).shiftOf s = StrandGradingGroup.map e (ψ.shiftOf s) :=
  (rfl)

@[simp]
theorem shift_map (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i) (ψ : MatchedGradingRefinement M s₀)
    (s : Finset β) : (ψ.map e hM).shift s = StrandGradingGroup.map e (ψ.shift s) := by
  by_cases h : #s = #s₀
  · rw [shift_of_card_eq _ h, shift_of_card_eq _ h, shiftOf_map]
  · rw [shift_of_card_ne _ h, shift_of_card_ne _ h, map_one]

/-- *Relabelling transports the refined grading*: for the transported refinement data, the
refined grading of a relabelled diagram is the relabelled refined grading. -/
@[simp]
theorem grading_map (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i) (ψ : MatchedGradingRefinement M s₀)
    (φ : StrandDiagram α) :
    (ψ.map e hM).grading (φ.map e) = StrandGradingGroup.map e (ψ.grading φ) := by
  -- The relabelled ends occupy the same pairs.
  have himage (S : Finset α) : (S.map e.toEquiv.toEmbedding).image M' = S.image M := by
    rw [map_eq_image, image_image]
    simp [Function.comp_def, hM]
  simp only [grading_def, source_map, target_map, himage, shift_map, StrandDiagram.grading_map,
    map_mul, map_inv]

/-- Grading refinement data for the same matching on the reversed order: the element for $`s` is
$`R(\psi(s))^{-1}`, where $`R` is the orientation reversal of the grading group. Reversal negates
the boundary, and the inverse restores $`M_*(\partial) = s - s_0`. -/
protected def reverse (ψ : MatchedGradingRefinement M s₀) :
    MatchedGradingRefinement (M ∘ ofDual) s₀ where
  shiftOf s := (StrandGradingGroup.reverse (ψ.shiftOf s)).unop⁻¹
  shiftOf_mem_gPrime s := inv_mem (unop_reverse_mem_gPrime_iff.2 (ψ.shiftOf_mem_gPrime s))
  pushBoundary_boundary_shiftOf s := by
    rw [inv_boundary, map_neg, pushBoundary_boundary_reverse, neg_neg]
    exact ψ.pushBoundary_boundary_shiftOf s

@[simp]
theorem shiftOf_reverse (ψ : MatchedGradingRefinement M s₀) (s : {s : Finset β // #s = #s₀}) :
    ψ.reverse.shiftOf s = (StrandGradingGroup.reverse (ψ.shiftOf s)).unop⁻¹ :=
  (rfl)

@[simp]
theorem shift_reverse (ψ : MatchedGradingRefinement M s₀) (s : Finset β) :
    ψ.reverse.shift s = (StrandGradingGroup.reverse (ψ.shift s)).unop⁻¹ := by
  by_cases h : #s = #s₀
  · rw [shift_of_card_eq _ h, shift_of_card_eq _ h, shiftOf_reverse]
  · rw [shift_of_card_ne _ h, shift_of_card_ne _ h, map_one, unop_one, inv_one]

/-- *Rotation reverses the refined grading.* For the reversed refinement data, the refined
grading of a diagram rotated by half a turn is the orientation reversal of its refined grading. -/
@[simp]
theorem grading_reverse (ψ : MatchedGradingRefinement M s₀) (φ : StrandDiagram α) :
    ψ.reverse.grading φ.reverse = (StrandGradingGroup.reverse (ψ.grading φ)).unop := by
  -- The rotated diagram runs from the end points of `φ` to its starting points, occupying the
  -- same pairs, and `R` reverses the order of the product `ψ(M(S)) gr'(φ) ψ(M(T))⁻¹`.
  have himage (S : Finset α) : (S.map toDual.toEmbedding).image (M ∘ ofDual) = S.image M := by
    rw [map_eq_image, image_image]
    simp [Function.comp_def]
  simp only [grading_def, source_reverse, target_reverse, himage, shift_reverse,
    StrandDiagram.grading_reverse, map_mul, map_inv, unop_mul, unop_inv, inv_inv, mul_assoc]

/-- Reversing twice gives back the refinement data, up to the identification
$`\alpha \simeq o \alpha^{odod}`. -/
theorem reverse_reverse (ψ : MatchedGradingRefinement M s₀) :
    ψ.reverse.reverse = ψ.map (OrderIso.dualDual α) (fun _ ↦ rfl) := by
  ext s : 2
  simp only [shiftOf_reverse, map_inv, unop_inv, inv_inv, StrandGradingGroup.reverse_reverse]
  exact (shiftOf_map _ _ ψ s).symm

/-- Grading refinement data for the reversed pointed matched circle: for a matching {lean}`M` of
$`\{1, \ldots, n\}`, the reversed data relabelled along $`i \mapsto n + 1 - i` (here
{name}`Fin.rev`) are grading refinement data for {lean}`M ∘ Fin.rev`, with the same base set. -/
def rev {n : ℕ} {M : Fin n → β} (ψ : MatchedGradingRefinement M s₀) :
    MatchedGradingRefinement (M ∘ Fin.rev) s₀ :=
  ψ.reverse.map Fin.revOrderIso fun i ↦ by simp

@[simp]
theorem shiftOf_rev {n : ℕ} {M : Fin n → β} (ψ : MatchedGradingRefinement M s₀)
    (s : {s : Finset β // #s = #s₀}) :
    ψ.rev.shiftOf s = (StrandGradingGroup.rev n (ψ.shiftOf s)).unop⁻¹ := by
  rw [rev, shiftOf_map, shiftOf_reverse, map_inv, unop_rev_apply]

@[simp]
theorem shift_rev {n : ℕ} {M : Fin n → β} (ψ : MatchedGradingRefinement M s₀) (s : Finset β) :
    ψ.rev.shift s = (StrandGradingGroup.rev n (ψ.shift s)).unop⁻¹ := by
  rw [rev, shift_map, shift_reverse, map_inv, unop_rev_apply]

/-- *The reverse of grading refinement data* (Lipshitz, Ozsváth and Thurston, §10.5): the refinement
data $`\psi_{-Z}(s) = R_{\mathrm{ch}}(\psi(s^c))^{-1}` for the reversed matched circle, with base
set $`s_0^c`, where $`R_{\mathrm{ch}}` is the reversal keeping classes as chains. They are the data
{lean}`ψ.rev.compl`, used to grade the type $`D` structures over $`A(-Z)` compatibly with the type
$`A` modules over $`A(Z)`. -/
theorem shift_compl_rev [Fintype β] {n : ℕ} {M : Fin n → β} (ψ : MatchedGradingRefinement M s₀)
    (s : Finset β) :
    ψ.rev.compl.shift s = (StrandGradingGroup.revChain n (ψ.shift sᶜ)).unop⁻¹ := by
  rw [shift_compl, shift_rev, map_inv, unop_revChain_apply]

/-- *The refined grading of $`A(-Z)`.* The anti-automorphism of the strands algebra on
$`\{1, \ldots, n\}`, rotating a diagram and relabelling it along {name}`Fin.rev`, reverses the
refined grading: the refined grading for {lean}`ψ.rev` of the image of {lean}`φ` is
$`R(gr(\varphi))`. -/
@[simp]
theorem grading_rev {n : ℕ} {M : Fin n → β} (ψ : MatchedGradingRefinement M s₀)
    (φ : StrandDiagram (Fin n)) :
    ψ.rev.grading (φ.reverse.map Fin.revOrderIso) =
      (StrandGradingGroup.rev n (ψ.grading φ)).unop := by
  rw [rev, grading_map, grading_reverse, unop_rev_apply]

/-! ### Refined graded parts -/

section GradedPart

open StrandsAlgebra

variable {R : Type*} [CommSemiring R]

/-- Relabelling along an order isomorphism carrying {lean}`M` to {lean}`M'` carries the part of
refined grading {lean}`g` onto the part of the relabelled refined grading, for the transported
refinement data. -/
@[simp]
theorem mapAlgEquiv_mem_gradedPart_iff (e : α ≃o γ) (hM : ∀ i, M' (e i) = M i)
    (ψ : MatchedGradingRefinement M s₀) {g : StrandGradingGroup α} {x : StrandsAlgebra R α} :
    mapAlgEquiv e x ∈ (ψ.map e hM).gradedPart R (StrandGradingGroup.map e g) ↔
      x ∈ ψ.gradedPart R g := by
  rw [gradedPart_eq_gradedPartBy, gradedPart_eq_gradedPartBy]
  exact mem_gradedPartBy_iff_of_basis (mapAlgEquiv e).toLinearEquiv (mapEquiv e)
    (StrandGradingGroup.map e).injective (fun φ ↦ by simp [mapAlgEquiv_of])
    (fun φ ↦ by simp)

/-- *Orientation reversal of the strands algebra is graded by the reversal of the refined grading
group*: it carries the part of refined grading {lean}`g` onto the part of refined grading $`R(g)`,
for the reversed refinement data. -/
@[simp]
theorem unop_reverseAlgEquiv_mem_gradedPart_iff (ψ : MatchedGradingRefinement M s₀)
    {g : StrandGradingGroup α} {x : StrandsAlgebra R α} :
    (reverseAlgEquiv x).unop ∈ ψ.reverse.gradedPart R (StrandGradingGroup.reverse g).unop ↔
      x ∈ ψ.gradedPart R g := by
  rw [gradedPart_eq_gradedPartBy, gradedPart_eq_gradedPartBy]
  exact mem_gradedPartBy_iff_of_basis
    ((reverseAlgEquiv (R := R) (α := α)).toLinearEquiv.trans (opLinearEquiv R).symm) reverseEquiv
    (unop_injective.comp StrandGradingGroup.reverse.injective) (fun φ ↦ by simp)
    (fun φ ↦ by simp)

/-- The anti-automorphism of the strands algebra on $`\{1, \ldots, n\}` carries the part of refined
grading {lean}`g` onto the part of refined grading $`R(g)`, for the refinement data {lean}`ψ.rev`.
-/
@[simp]
theorem unop_revAlgEquiv_mem_gradedPart_iff {n : ℕ} {M : Fin n → β}
    (ψ : MatchedGradingRefinement M s₀) {g : StrandGradingGroup (Fin n)}
    {x : StrandsAlgebra R (Fin n)} :
    (revAlgEquiv n x).unop ∈ ψ.rev.gradedPart R (StrandGradingGroup.rev n g).unop ↔
      x ∈ ψ.gradedPart R g := by
  rw [unop_revAlgEquiv_apply, rev, unop_rev_apply, mapAlgEquiv_mem_gradedPart_iff,
    unop_reverseAlgEquiv_mem_gradedPart_iff]

end GradedPart

end MatchedGradingRefinement

end TauCeti
