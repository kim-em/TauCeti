/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Sum
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth collars of a disjoint union

The collars of a disjoint union of two manifolds with boundary are exactly the disjoint unions of
collars of the two summands. The boundary of $`M \oplus M'` is identified with
$`\partial M \oplus \partial M'` by {name}`TauCeti.boundarySumDiffeomorph`. Through this
identification, collars $`c` of $`M` and $`c'` of $`M'` give the collar $`c \oplus c'` of
$`M \oplus M'`, which is $`c` on the boundary of the left summand and $`c'` on the boundary of the
right summand. Conversely a collar $`C` of $`M \oplus M'` restricts to collars
{forward}`TauCeti.SmoothCollar.restrictInl` of $`M` and {forward}`TauCeti.SmoothCollar.restrictInr`
of $`M'`: since the depth parameter $`[0, 1)` is connected and the summands are clopen, the collar
sends the depth segment over a boundary point of a summand into that summand.
The two constructions are mutually inverse ({forward}`TauCeti.SmoothCollar.sumEquiv`).

This is what lets a construction that consumes a collar, such as gluing along the boundary, be
performed on each summand of a disjoint union separately.

## Main definitions

* {forward}`TauCeti.SmoothCollar.sum`: the disjoint union of collars of $`M` and $`M'`, a collar of
  $`M \oplus M'`.
* {forward}`TauCeti.SmoothCollar.restrictInl`, {forward}`TauCeti.SmoothCollar.restrictInr`: the
  restrictions of a collar of $`M \oplus M'` to collars of $`M` and of $`M'`.
* {forward}`TauCeti.SmoothCollar.sumEquiv`: collars of $`M \oplus M'` correspond to pairs of collars
  of $`M` and of $`M'`.

## Main results

* {forward}`TauCeti.SmoothCollar.sum_apply_inl`, {forward}`TauCeti.SmoothCollar.sum_apply_inr`: the
  disjoint union of collars is each collar on the boundary of its summand.
* {forward}`TauCeti.SmoothCollar.sum_apply_mk_inl`,
  {forward}`TauCeti.SmoothCollar.sum_apply_mk_inr`: the same, for boundary points of $`M \oplus M'`
  given as subtypes.
* {forward}`TauCeti.SmoothCollar.inl_restrictInl_apply`,
  {forward}`TauCeti.SmoothCollar.inr_restrictInr_apply`: a collar of $`M \oplus M'` over the
  boundary of a summand is its restriction, included in that summand.

## References

* M. Hirsch, _Differential Topology_, Springer GTM 33 (1976), Chapter 4, Section 6.
-/

public section

noncomputable section

open Function Set Topology

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

namespace SmoothCollar

variable {n : ℕ} {k : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k M']

/-- The identification `∂M ⊕ ∂M' ≃ ∂(M ⊕ M')` of the boundary of a disjoint union. -/
local notation "β" => boundarySumDiffeomorph (n := n) (k := k) M M'

/-- The map $`\partial M \times [0, 1) \to \partial(M \oplus M') \times [0, 1)` induced by the
inclusion of the boundary of the left summand is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_prodMap_boundarySumDiffeomorph_inl :
    IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) k
      (Prod.map (β ∘ Sum.inl) (id : normalIioOpens 1 → _)) :=
  IsLocalDiffeomorph.prodMap
    (fun x ↦ (isLocalDiffeomorph_sumInl x).comp _ _ ((β).isLocalDiffeomorph _))
    (Diffeomorph.refl (𝓡∂ 1) (normalIioOpens 1) k).isLocalDiffeomorph

/-- The map $`\partial M' \times [0, 1) \to \partial(M \oplus M') \times [0, 1)` induced by the
inclusion of the boundary of the right summand is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_prodMap_boundarySumDiffeomorph_inr :
    IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) k
      (Prod.map (β ∘ Sum.inr) (id : normalIioOpens 1 → _)) :=
  IsLocalDiffeomorph.prodMap
    (fun x ↦ (isLocalDiffeomorph_sumInr x).comp _ _ ((β).isLocalDiffeomorph _))
    (Diffeomorph.refl (𝓡∂ 1) (normalIioOpens 1) k).isLocalDiffeomorph

/-! ### The disjoint union of two collars -/

section Sum

variable (c : SmoothCollar n k M) (c' : SmoothCollar n k M')

/-- The underlying map of the disjoint union of two collars: a point of
$`\partial(M \oplus M') \times [0, 1)` is read in
$`(\partial M \times [0, 1)) \oplus (\partial M' \times [0, 1))` and sent by {lean}`c` or by
{lean}`c'`. -/
private def sumFun : ↥((𝓡∂ (n + 1)).boundary (M ⊕ M')) × normalIioOpens 1 → M ⊕ M' :=
  Sum.map c c' ∘ Equiv.sumProdDistrib _ _ _ ∘ Prod.map (β).symm id

private theorem sumFun_inl (x : ↥((𝓡∂ (n + 1)).boundary M)) (t : normalIioOpens 1) :
    sumFun c c' (β (.inl x), t) = .inl (c (x, t)) := by
  simp [sumFun]

private theorem sumFun_inr (x : ↥((𝓡∂ (n + 1)).boundary M')) (t : normalIioOpens 1) :
    sumFun c c' (β (.inr x), t) = .inr (c' (x, t)) := by
  simp [sumFun]

private theorem isLocalDiffeomorph_sumFun :
    IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k (sumFun c c') := by
  rintro ⟨q, t⟩
  obtain ⟨x | x, rfl⟩ : ∃ y, β y = q := ⟨_, (β).apply_symm_apply q⟩
  · have h : sumFun c c' ∘ Prod.map (β ∘ Sum.inl) id = Sum.inl ∘ c :=
      funext fun p ↦ sumFun_inl c c' p.1 p.2
    exact IsLocalDiffeomorphAt.of_comp_right (e := Prod.map _ id) (x := (x, t))
      (h ▸ (c.isLocalDiffeomorph _).comp _ _ (isLocalDiffeomorph_sumInl _))
      (isLocalDiffeomorph_prodMap_boundarySumDiffeomorph_inl _)
  · have h : sumFun c c' ∘ Prod.map (β ∘ Sum.inr) id = Sum.inr ∘ c' :=
      funext fun p ↦ sumFun_inr c c' p.1 p.2
    exact IsLocalDiffeomorphAt.of_comp_right (e := Prod.map _ id) (x := (x, t))
      (h ▸ (c'.isLocalDiffeomorph _).comp _ _ (isLocalDiffeomorph_sumInr _))
      (isLocalDiffeomorph_prodMap_boundarySumDiffeomorph_inr _)

/-- *The disjoint union of two collars.* Smooth collars {lean}`c` of {lean}`M` and {lean}`c'` of
{lean}`M'` give the smooth collar of $`M \oplus M'` which is {lean}`c` over the boundary of
{lean}`M` and {lean}`c'` over the boundary of {lean}`M'`, the boundary of $`M \oplus M'` being
identified with $`\partial M \oplus \partial M'` by {name}`boundarySumDiffeomorph`. -/
def sum : SmoothCollar n k (M ⊕ M') where
  toFun := sumFun c c'
  isLocalDiffeomorph' := isLocalDiffeomorph_sumFun c c'
  injective' := (c.injective.sumMap c'.injective).comp <| (Equiv.injective _).comp <|
    (β).symm.injective.prodMap injective_id
  apply_zero' q := by
    obtain ⟨x | x, rfl⟩ : ∃ y, β y = q := ⟨_, (β).apply_symm_apply q⟩
    · rw [sumFun_inl, apply_zero, coe_boundarySumDiffeomorph_inl]
    · rw [sumFun_inr, apply_zero, coe_boundarySumDiffeomorph_inr]

/-- The disjoint union of two collars is the first collar over the boundary of the left
summand. -/
@[simp]
theorem sum_apply_inl (x : ↥((𝓡∂ (n + 1)).boundary M)) (t : normalIioOpens 1) :
    c.sum c' (β (.inl x), t) = .inl (c (x, t)) :=
  sumFun_inl c c' x t

/-- The disjoint union of two collars is the second collar over the boundary of the right
summand. -/
@[simp]
theorem sum_apply_inr (x : ↥((𝓡∂ (n + 1)).boundary M')) (t : normalIioOpens 1) :
    c.sum c' (β (.inr x), t) = .inr (c' (x, t)) :=
  sumFun_inr c c' x t

/-- The disjoint union of two collars is the first collar over a boundary point of the left
summand, given as a boundary point of $`M \oplus M'`. -/
@[simp]
theorem sum_apply_mk_inl {x : M} (hx : (Sum.inl x : M ⊕ M') ∈ (𝓡∂ (n + 1)).boundary (M ⊕ M'))
    (t : normalIioOpens 1) :
    c.sum c' (⟨.inl x, hx⟩, t) =
      .inl (c (⟨x, ModelWithCorners.inl_mem_boundary_disjointUnion_iff.1 hx⟩, t)) :=
  (congrArg (fun q ↦ c.sum c' (q, t)) (Subtype.ext (by simp))).trans
    (c.sum_apply_inl c' _ t)

/-- The disjoint union of two collars is the second collar over a boundary point of the right
summand, given as a boundary point of $`M \oplus M'`. -/
@[simp]
theorem sum_apply_mk_inr {x : M'} (hx : (Sum.inr x : M ⊕ M') ∈ (𝓡∂ (n + 1)).boundary (M ⊕ M'))
    (t : normalIioOpens 1) :
    c.sum c' (⟨.inr x, hx⟩, t) =
      .inr (c' (⟨x, ModelWithCorners.inr_mem_boundary_disjointUnion_iff.1 hx⟩, t)) :=
  (congrArg (fun q ↦ c.sum c' (q, t)) (Subtype.ext (by simp))).trans
    (c.sum_apply_inr c' _ t)

end Sum

/-! ### Restricting a collar of a disjoint union to the summands -/

section Restrict

variable (C : SmoothCollar n k (M ⊕ M'))

private theorem apply_inl_mem_range_inl (x : ↥((𝓡∂ (n + 1)).boundary M))
    (t : normalIioOpens 1) :
    C (β (.inl x), t) ∈ range Sum.inl :=
  C.apply_mem_of_isClopen isClopen_range_inl ⟨x, (coe_boundarySumDiffeomorph_inl x).symm⟩ t

private theorem apply_inr_mem_range_inr (x : ↥((𝓡∂ (n + 1)).boundary M'))
    (t : normalIioOpens 1) :
    C (β (.inr x), t) ∈ range Sum.inr :=
  C.apply_mem_of_isClopen isClopen_range_inr ⟨x, (coe_boundarySumDiffeomorph_inr x).symm⟩ t

/-- The underlying map of the restriction of a collar of $`M \oplus M'` to the left summand. Over a
boundary point $`x` of {lean}`M` it is the collar of $`M \oplus M'` read in {lean}`M`; the value
$`x` used off the left summand is never taken. -/
private def restrictInlFun (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) : M :=
  Sum.elim id (fun _ ↦ (p.1 : M)) (C (β (.inl p.1), p.2))

/-- The underlying map of the restriction of a collar of $`M \oplus M'` to the right summand. -/
private def restrictInrFun (p : ↥((𝓡∂ (n + 1)).boundary M') × normalIioOpens 1) : M' :=
  Sum.elim (fun _ ↦ (p.1 : M')) id (C (β (.inr p.1), p.2))

private theorem inl_comp_restrictInlFun :
    Sum.inl ∘ C.restrictInlFun = C ∘ Prod.map (β ∘ Sum.inl) id := by
  funext p
  obtain ⟨y, hy⟩ := C.apply_inl_mem_range_inl p.1 p.2
  simp only [comp_apply, restrictInlFun, ← hy, Sum.elim_inl]
  exact hy

private theorem inr_comp_restrictInrFun :
    Sum.inr ∘ C.restrictInrFun = C ∘ Prod.map (β ∘ Sum.inr) id := by
  funext p
  obtain ⟨y, hy⟩ := C.apply_inr_mem_range_inr p.1 p.2
  simp only [comp_apply, restrictInrFun, ← hy, Sum.elim_inr]
  exact hy

/-- *The restriction of a collar of a disjoint union to the left summand.* A smooth collar of
$`M \oplus M'` sends $`\partial M \times [0, 1)` into {lean}`M`, where it is a smooth collar of
{lean}`M`. -/
def restrictInl : SmoothCollar n k M where
  toFun := C.restrictInlFun
  isLocalDiffeomorph' p := by
    refine IsLocalDiffeomorphAt.of_comp_left (f := (Sum.inl : M → M ⊕ M')) ?_
      (isLocalDiffeomorph_sumInl _)
      ((IsEmbedding.inl (Y := M')).continuous_iff.2 ?_).continuousAt
    · rw [C.inl_comp_restrictInlFun]
      exact (isLocalDiffeomorph_prodMap_boundarySumDiffeomorph_inl p).comp _ _
        (C.isLocalDiffeomorph _)
    · rw [C.inl_comp_restrictInlFun]
      exact C.continuous.comp (((β).continuous.comp continuous_inl).prodMap continuous_id)
  injective' := by
    refine Injective.of_comp (f := (Sum.inl : M → M ⊕ M')) ?_
    rw [C.inl_comp_restrictInlFun]
    exact C.injective.comp <| ((β).injective.comp Sum.inl_injective).prodMap injective_id
  apply_zero' x := by simp [restrictInlFun]

/-- *The restriction of a collar of a disjoint union to the right summand.* A smooth collar of
$`M \oplus M'` sends $`\partial M' \times [0, 1)` into {lean}`M'`, where it is a smooth collar of
{lean}`M'`. -/
def restrictInr : SmoothCollar n k M' where
  toFun := C.restrictInrFun
  isLocalDiffeomorph' p := by
    refine IsLocalDiffeomorphAt.of_comp_left (f := (Sum.inr : M' → M ⊕ M')) ?_
      (isLocalDiffeomorph_sumInr _)
      ((IsEmbedding.inr (X := M)).continuous_iff.2 ?_).continuousAt
    · rw [C.inr_comp_restrictInrFun]
      exact (isLocalDiffeomorph_prodMap_boundarySumDiffeomorph_inr p).comp _ _
        (C.isLocalDiffeomorph _)
    · rw [C.inr_comp_restrictInrFun]
      exact C.continuous.comp (((β).continuous.comp continuous_inr).prodMap continuous_id)
  injective' := by
    refine Injective.of_comp (f := (Sum.inr : M' → M ⊕ M')) ?_
    rw [C.inr_comp_restrictInrFun]
    exact C.injective.comp <| ((β).injective.comp Sum.inr_injective).prodMap injective_id
  apply_zero' x := by simp [restrictInrFun]

/-- A collar of $`M \oplus M'` over the boundary of the left summand is its restriction to the left
summand, included in $`M \oplus M'`. -/
@[simp]
theorem inl_restrictInl_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    Sum.inl (C.restrictInl p) = C (β (.inl p.1), p.2) :=
  congrFun C.inl_comp_restrictInlFun p

/-- A collar of $`M \oplus M'` over the boundary of the right summand is its restriction to the
right summand, included in $`M \oplus M'`. -/
@[simp]
theorem inr_restrictInr_apply (p : ↥((𝓡∂ (n + 1)).boundary M') × normalIioOpens 1) :
    Sum.inr (C.restrictInr p) = C (β (.inr p.1), p.2) :=
  congrFun C.inr_comp_restrictInrFun p

/-- The disjoint union of the restrictions of a collar of $`M \oplus M'` to the two summands is the
collar itself. -/
@[simp]
theorem sum_restrictInl_restrictInr : C.restrictInl.sum C.restrictInr = C := by
  ext ⟨q, t⟩
  obtain ⟨x | x, rfl⟩ : ∃ y, β y = q := ⟨_, (β).apply_symm_apply q⟩
  · rw [sum_apply_inl, inl_restrictInl_apply]
  · rw [sum_apply_inr, inr_restrictInr_apply]

end Restrict

/-- The restriction to the left summand of the disjoint union of two collars is the first
collar. -/
@[simp]
theorem restrictInl_sum (c : SmoothCollar n k M) (c' : SmoothCollar n k M') :
    (c.sum c').restrictInl = c :=
  ext fun p ↦ Sum.inl_injective (by rw [inl_restrictInl_apply, sum_apply_inl])

/-- The restriction to the right summand of the disjoint union of two collars is the second
collar. -/
@[simp]
theorem restrictInr_sum (c : SmoothCollar n k M) (c' : SmoothCollar n k M') :
    (c.sum c').restrictInr = c' :=
  ext fun p ↦ Sum.inr_injective (by rw [inr_restrictInr_apply, sum_apply_inr])

variable (n k M M') in
/-- *The collars of a disjoint union are the disjoint unions of collars.* Restricting to the
summands identifies the smooth collars of $`M \oplus M'` with pairs of smooth collars of {lean}`M`
and of {lean}`M'`; the inverse is the disjoint union of collars. -/
def sumEquiv : SmoothCollar n k (M ⊕ M') ≃ SmoothCollar n k M × SmoothCollar n k M' where
  toFun C := (C.restrictInl, C.restrictInr)
  invFun c := c.1.sum c.2
  left_inv := sum_restrictInl_restrictInr
  right_inv c := by simp

/-- The correspondence between collars of a disjoint union and pairs of collars restricts to
the summands. -/
@[simp]
theorem sumEquiv_apply (C : SmoothCollar n k (M ⊕ M')) :
    sumEquiv n k M M' C = (C.restrictInl, C.restrictInr) := (rfl)

/-- The inverse correspondence between collars of a disjoint union and pairs of collars is the
disjoint union of collars. -/
@[simp]
theorem sumEquiv_symm_apply (c : SmoothCollar n k M × SmoothCollar n k M') :
    (sumEquiv n k M M').symm c = c.1.sum c.2 := (rfl)

end SmoothCollar

end TauCeti
