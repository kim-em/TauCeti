/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The exceptional affine Dynkin diagrams as stars

The exceptional simply-laced affine Dynkin diagrams are three-armed stars. This file identifies the
arm-coordinate numbering of {name}`TauCeti.AffineDynkinType.graph` with the canonical star indices
used by {name}`TauCeti.starCartanMatrix`:

```
  affine E₆ = T₃,₃,₃,    affine E₇ = T₂,₄,₄,    affine E₈ = T₂,₃,₆.
```

The parameters in {name}`TauCeti.StarIndex` count vertices beyond the centre, so the corresponding
arm vectors are {lean}`![2, 2, 2]`, {lean}`![1, 3, 3]`, and {lean}`![1, 2, 5]`. The explicit
equivalences below send the star centre to affine node $`0` and number every arm outwards. They
identify both the generalized Cartan matrices and their diagram graphs, allowing results about stars
to be applied directly to the affine exceptional types.

## Main definitions

* {forward}`TauCeti.AffineDynkinType.starIndexEquivE6`,
  {forward (full := TauCeti.AffineDynkinType.starIndexEquivE7)}`starIndexEquivE7`, and
  {forward (full := TauCeti.AffineDynkinType.starIndexEquivE8)}`starIndexEquivE8` are the explicit
  relabellings from the three canonical star index types to the affine node types.
* {forward}`TauCeti.AffineDynkinType.starGraphIsoE6`,
  {forward (full := TauCeti.AffineDynkinType.starGraphIsoE7)}`starGraphIsoE7`, and
  {forward (full := TauCeti.AffineDynkinType.starGraphIsoE8)}`starGraphIsoE8` identify the
  corresponding star diagrams with the affine exceptional diagrams.

## References

The star descriptions follow V. Kac, _Infinite dimensional Lie algebras_, 3rd ed., Chapter 4 and
Table Aff 1.
-/

public section

open scoped Matrix

namespace TauCeti

namespace AffineDynkinType

private def e6StarEmbedding : StarIndex ![2, 2, 2] → Fin E6.nodes
  | none => 0
  | some ⟨i, s⟩ => ⟨2 * i + s + 1, by
      fin_cases i <;> simp at s ⊢
      all_goals omega⟩

private theorem e6StarEmbedding_injective : Function.Injective e6StarEmbedding := by
  intro v w h
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, t⟩
  · rfl
  · exfalso
    have := congrArg Fin.val h
    fin_cases j <;> simp [e6StarEmbedding] at this t
  · exfalso
    have := congrArg Fin.val h
    fin_cases i <;> simp [e6StarEmbedding] at this s
  · fin_cases i <;> fin_cases j <;>
      simp [e6StarEmbedding] at h s t ⊢ <;> try omega
    all_goals congr 1
    all_goals exact Fin.ext (by omega)

/-- The arm-coordinate relabelling from the star $`T_{3,3,3}` to affine $`E_6`. It sends the
centre to node $`0` and sends the vertices on arms $`i = 0, 1, 2`, in order away from the centre, to
$`1, 2`, to $`3, 4`, and to $`5, 6`, respectively. -/
noncomputable def starIndexEquivE6 : StarIndex ![2, 2, 2] ≃ Fin E6.nodes :=
  Equiv.ofBijective e6StarEmbedding <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨e6StarEmbedding_injective, by
      simp only [StarIndex, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
        Fin.sum_univ_three]
      norm_num [Matrix.cons_val_two]⟩

/-- The affine $`E_6` star relabelling sends the centre to node $`0`. -/
@[simp] theorem starIndexEquivE6_none :
    @DFunLike.coe (StarIndex ![2, 2, 2] ≃ Fin 7) (StarIndex ![2, 2, 2])
      (fun _ ↦ Fin 7) EquivLike.toFunLike starIndexEquivE6 none = 0 := by
  -- The normalized `Fin 7` coercion prevents `Equiv.ofBijective_apply` from matching directly.
  change e6StarEmbedding none = 0
  rfl

/-- The affine $`E_6` star relabelling sends an arm vertex to its prescribed affine node. -/
@[simp] theorem starIndexEquivE6_some (i : Fin 3) (s : Fin (![2, 2, 2] i)) :
    @DFunLike.coe (StarIndex ![2, 2, 2] ≃ Fin 7) (StarIndex ![2, 2, 2])
      (fun _ ↦ Fin 7) EquivLike.toFunLike starIndexEquivE6 (some ⟨i, s⟩) =
        ⟨2 * (i : ℕ) + (s : ℕ) + 1, by
          fin_cases i <;> simp at s ⊢
          all_goals omega⟩ := by
  -- The normalized `Fin 7` coercion prevents `Equiv.ofBijective_apply` from matching directly.
  change e6StarEmbedding (some ⟨i, s⟩) = _
  rfl

/-- The inverse affine $`E_6` relabelling, listed in affine-node order. -/
@[simp] theorem starIndexEquivE6_symm_apply (v : Fin 7) :
    (@Equiv.symm (StarIndex ![2, 2, 2]) (Fin 7) starIndexEquivE6) v =
      ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨0, ⟨1, by decide⟩⟩,
        some ⟨1, ⟨0, by decide⟩⟩, some ⟨1, ⟨1, by decide⟩⟩,
        some ⟨2, ⟨0, by decide⟩⟩, some ⟨2, ⟨1, by decide⟩⟩] v := by
  fin_cases v <;> apply starIndexEquivE6.symm_apply_eq.mpr <;> rfl

private def e7StarEmbedding : StarIndex ![1, 3, 3] → Fin E7.nodes
  | none => 0
  | some ⟨i, s⟩ =>
      ⟨if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 2 + s else 5 + s, by
        fin_cases i <;> simp at s ⊢
        all_goals omega⟩

private theorem e7StarEmbedding_injective : Function.Injective e7StarEmbedding := by
  intro v w h
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, t⟩
  · rfl
  · exfalso
    have := congrArg Fin.val h
    fin_cases j <;> simp [e7StarEmbedding] at this t
    all_goals omega
  · exfalso
    have := congrArg Fin.val h
    fin_cases i <;> simp [e7StarEmbedding] at this s
  · fin_cases i <;> fin_cases j <;>
      simp [e7StarEmbedding] at h s t ⊢ <;> try omega
    all_goals congr 1
    all_goals exact Fin.ext (by omega)

/-- The arm-coordinate relabelling from the star $`T_{2,4,4}` to affine $`E_7`. It sends the
centre to node $`0` and sends the vertices on arms $`i = 0, 1, 2`, in order away from the centre, to
$`1`, to $`2, 3, 4`, and to $`5, 6, 7`, respectively. -/
noncomputable def starIndexEquivE7 : StarIndex ![1, 3, 3] ≃ Fin E7.nodes :=
  Equiv.ofBijective e7StarEmbedding <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨e7StarEmbedding_injective, by
      simp only [StarIndex, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
        Fin.sum_univ_three]
      norm_num [Matrix.cons_val_two]⟩

/-- The affine $`E_7` star relabelling sends the centre to node $`0`. -/
@[simp] theorem starIndexEquivE7_none :
    @DFunLike.coe (StarIndex ![1, 3, 3] ≃ Fin 8) (StarIndex ![1, 3, 3])
      (fun _ ↦ Fin 8) EquivLike.toFunLike starIndexEquivE7 none = 0 := by
  -- The normalized `Fin 8` coercion prevents `Equiv.ofBijective_apply` from matching directly.
  change e7StarEmbedding none = 0
  rfl

/-- The affine $`E_7` star relabelling sends an arm vertex to its prescribed affine node. -/
@[simp] theorem starIndexEquivE7_some (i : Fin 3) (s : Fin (![1, 3, 3] i)) :
    @DFunLike.coe (StarIndex ![1, 3, 3] ≃ Fin 8) (StarIndex ![1, 3, 3])
      (fun _ ↦ Fin 8) EquivLike.toFunLike starIndexEquivE7 (some ⟨i, s⟩) =
        ⟨if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 2 + (s : ℕ) else 5 + (s : ℕ), by
          fin_cases i <;> simp at s ⊢
          all_goals omega⟩ := by
  -- The normalized `Fin 8` coercion prevents `Equiv.ofBijective_apply` from matching directly.
  change e7StarEmbedding (some ⟨i, s⟩) = _
  rfl

/-- The inverse affine $`E_7` relabelling, listed in affine-node order. -/
@[simp] theorem starIndexEquivE7_symm_apply (v : Fin 8) :
    (@Equiv.symm (StarIndex ![1, 3, 3]) (Fin 8) starIndexEquivE7) v =
      ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨1, ⟨0, by decide⟩⟩,
        some ⟨1, ⟨1, by decide⟩⟩, some ⟨1, ⟨2, by decide⟩⟩,
        some ⟨2, ⟨0, by decide⟩⟩, some ⟨2, ⟨1, by decide⟩⟩,
        some ⟨2, ⟨2, by decide⟩⟩] v := by
  fin_cases v <;> apply starIndexEquivE7.symm_apply_eq.mpr <;> rfl

private def e8StarEmbedding : StarIndex ![1, 2, 5] → Fin E8.nodes
  | none => 0
  | some ⟨i, s⟩ =>
      ⟨if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 2 + s else 4 + s, by
        fin_cases i <;> simp at s ⊢
        all_goals omega⟩

private theorem e8StarEmbedding_injective : Function.Injective e8StarEmbedding := by
  intro v w h
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, t⟩
  · rfl
  · exfalso
    have := congrArg Fin.val h
    fin_cases j <;> simp [e8StarEmbedding] at this t
    all_goals omega
  · exfalso
    have := congrArg Fin.val h
    fin_cases i <;> simp [e8StarEmbedding] at this s
  · fin_cases i <;> fin_cases j <;>
      simp [e8StarEmbedding] at h s t ⊢ <;> try omega
    all_goals congr 1
    all_goals exact Fin.ext (by omega)

/-- The arm-coordinate relabelling from the star $`T_{2,3,6}` to affine $`E_8`. It sends the
centre to node $`0` and sends the vertices on arms $`i = 0, 1, 2`, in order away from the centre, to
$`1`, to $`2, 3`, and to $`4, 5, 6, 7, 8`, respectively. -/
noncomputable def starIndexEquivE8 : StarIndex ![1, 2, 5] ≃ Fin E8.nodes :=
  Equiv.ofBijective e8StarEmbedding <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨e8StarEmbedding_injective, by
      simp only [StarIndex, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
        Fin.sum_univ_three]
      norm_num [Matrix.cons_val_two]⟩

/-- The affine $`E_8` star relabelling sends the centre to node $`0`. -/
@[simp] theorem starIndexEquivE8_none :
    @DFunLike.coe (StarIndex ![1, 2, 5] ≃ Fin 9) (StarIndex ![1, 2, 5])
      (fun _ ↦ Fin 9) EquivLike.toFunLike starIndexEquivE8 none = 0 := by
  -- The normalized `Fin 9` coercion prevents `Equiv.ofBijective_apply` from matching directly.
  change e8StarEmbedding none = 0
  rfl

/-- The affine $`E_8` star relabelling sends an arm vertex to its prescribed affine node. -/
@[simp] theorem starIndexEquivE8_some (i : Fin 3) (s : Fin (![1, 2, 5] i)) :
    @DFunLike.coe (StarIndex ![1, 2, 5] ≃ Fin 9) (StarIndex ![1, 2, 5])
      (fun _ ↦ Fin 9) EquivLike.toFunLike starIndexEquivE8 (some ⟨i, s⟩) =
        ⟨if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 2 + (s : ℕ) else 4 + (s : ℕ), by
          fin_cases i <;> simp at s ⊢
          all_goals omega⟩ := by
  -- The normalized `Fin 9` coercion prevents `Equiv.ofBijective_apply` from matching directly.
  change e8StarEmbedding (some ⟨i, s⟩) = _
  rfl

/-- The inverse affine $`E_8` relabelling, listed in affine-node order. -/
@[simp] theorem starIndexEquivE8_symm_apply (v : Fin 9) :
    (@Equiv.symm (StarIndex ![1, 2, 5]) (Fin 9) starIndexEquivE8) v =
      ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨1, ⟨0, by decide⟩⟩,
        some ⟨1, ⟨1, by decide⟩⟩, some ⟨2, ⟨0, by decide⟩⟩,
        some ⟨2, ⟨1, by decide⟩⟩, some ⟨2, ⟨2, by decide⟩⟩,
        some ⟨2, ⟨3, by decide⟩⟩, some ⟨2, ⟨4, by decide⟩⟩] v := by
  fin_cases v <;> apply starIndexEquivE8.symm_apply_eq.mpr <;> rfl

/-! ## Cartan matrix descriptions -/

/-- *Affine $`E_6` is the star $`T_{3,3,3}`*: after the explicit arm-coordinate relabelling,
its generalized Cartan matrix is the canonical star matrix with three arms of length two beyond
the centre. -/
theorem starCartanMatrix_two_two_two_eq_submatrix_E6 :
    starCartanMatrix ![2, 2, 2] =
      E6.cartanMatrix.submatrix starIndexEquivE6 starIndexEquivE6 := by
  ext v w
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, t⟩
  · norm_num [Matrix.submatrix_apply, starIndexEquivE6, e6StarEmbedding,
      cartanMatrix_apply, graph_E6_adj]
  · fin_cases j <;> fin_cases t <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE6, e6StarEmbedding,
        cartanMatrix_apply, graph_E6_adj]
  · fin_cases i <;> fin_cases s <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE6, e6StarEmbedding,
        cartanMatrix_apply, graph_E6_adj]
  · fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE6, e6StarEmbedding,
        cartanMatrix_apply, graph_E6_adj]

/-- *Affine $`E_7` is the star $`T_{2,4,4}`*: after the explicit arm-coordinate relabelling,
its generalized Cartan matrix is the canonical star matrix with arms of lengths one, three and
three beyond the centre. -/
theorem starCartanMatrix_one_three_three_eq_submatrix_E7 :
    starCartanMatrix ![1, 3, 3] =
      E7.cartanMatrix.submatrix starIndexEquivE7 starIndexEquivE7 := by
  ext v w
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, t⟩
  · norm_num [Matrix.submatrix_apply, starIndexEquivE7, e7StarEmbedding,
      cartanMatrix_apply, graph_E7_adj]
  · fin_cases j <;> fin_cases t <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE7, e7StarEmbedding,
        cartanMatrix_apply, graph_E7_adj]
  · fin_cases i <;> fin_cases s <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE7, e7StarEmbedding,
        cartanMatrix_apply, graph_E7_adj]
  · fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE7, e7StarEmbedding,
        cartanMatrix_apply, graph_E7_adj]

/-- *Affine $`E_8` is the star $`T_{2,3,6}`*: after the explicit arm-coordinate relabelling,
its generalized Cartan matrix is the canonical star matrix with arms of lengths one, two and five
beyond the centre. -/
theorem starCartanMatrix_one_two_five_eq_submatrix_E8 :
    starCartanMatrix ![1, 2, 5] =
      E8.cartanMatrix.submatrix starIndexEquivE8 starIndexEquivE8 := by
  ext v w
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, t⟩
  · norm_num [Matrix.submatrix_apply, starIndexEquivE8, e8StarEmbedding,
      cartanMatrix_apply, graph_E8_adj]
  · fin_cases j <;> fin_cases t <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE8, e8StarEmbedding,
        cartanMatrix_apply, graph_E8_adj]
  · fin_cases i <;> fin_cases s <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE8, e8StarEmbedding,
        cartanMatrix_apply, graph_E8_adj]
  · fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;>
      norm_num [Matrix.submatrix_apply, starIndexEquivE8, e8StarEmbedding,
        cartanMatrix_apply, graph_E8_adj]

private def starGraphIso (t : AffineDynkinType) {l : Fin 3 → ℕ}
    (e : StarIndex l ≃ Fin t.nodes)
    (h : starCartanMatrix l = t.cartanMatrix.submatrix e e) :
    diagramGraph (starCartanMatrix l) ≃g t.graph where
  toEquiv := e
  map_rel_iff' := by
    intro v w
    rw [h, diagramGraph_submatrix e.injective, SimpleGraph.comap_adj,
      t.graph_eq_diagramGraph_cartanMatrix]

private theorem starGraphIso_apply (t : AffineDynkinType) {l : Fin 3 → ℕ}
    (e : StarIndex l ≃ Fin t.nodes)
    (h : starCartanMatrix l = t.cartanMatrix.submatrix e e) (v : StarIndex l) :
    starGraphIso t e h v = e v := rfl

private theorem starGraphIso_symm_apply (t : AffineDynkinType) {l : Fin 3 → ℕ}
    (e : StarIndex l ≃ Fin t.nodes)
    (h : starCartanMatrix l = t.cartanMatrix.submatrix e e) (v : Fin t.nodes) :
    (starGraphIso t e h).symm v = e.symm v := rfl

/-! ## Graph descriptions -/

/-- The graph isomorphism $`T_{3,3,3} \cong \text{affine } E_6` induced by the explicit
arm-coordinate relabelling. -/
noncomputable def starGraphIsoE6 :
    diagramGraph (starCartanMatrix ![2, 2, 2]) ≃g E6.graph :=
  starGraphIso E6 starIndexEquivE6 starCartanMatrix_two_two_two_eq_submatrix_E6

/-- The star graph isomorphism for affine $`E_6` has the prescribed arm-coordinate map. -/
@[simp] theorem starGraphIsoE6_apply (v : StarIndex ![2, 2, 2]) :
    @DFunLike.coe
      (@SimpleGraph.Iso (StarIndex ![2, 2, 2]) (Fin 7)
        (diagramGraph (starCartanMatrix ![2, 2, 2])) E6.graph)
      (StarIndex ![2, 2, 2]) (fun _ ↦ Fin 7) RelIso.instFunLike starGraphIsoE6 v =
        starIndexEquivE6 v := by
  -- The normalized `Fin 7` coercion prevents `starGraphIso_apply` from matching directly.
  change starGraphIso E6 starIndexEquivE6 starCartanMatrix_two_two_two_eq_submatrix_E6 v = _
  exact starGraphIso_apply E6 starIndexEquivE6
    starCartanMatrix_two_two_two_eq_submatrix_E6 v

/-- The inverse affine $`E_6` graph isomorphism, listed in affine-node order. -/
@[simp] theorem starGraphIsoE6_symm_apply (v : Fin 7) :
    (@SimpleGraph.Iso.symm (StarIndex ![2, 2, 2]) (Fin 7)
      (diagramGraph (starCartanMatrix ![2, 2, 2])) E6.graph starGraphIsoE6) v =
      ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨0, ⟨1, by decide⟩⟩,
        some ⟨1, ⟨0, by decide⟩⟩, some ⟨1, ⟨1, by decide⟩⟩,
        some ⟨2, ⟨0, by decide⟩⟩, some ⟨2, ⟨1, by decide⟩⟩] v := by
  -- The normalized `Fin 7` coercion prevents `starGraphIso_symm_apply` from matching directly.
  change
    (starGraphIso E6 starIndexEquivE6 starCartanMatrix_two_two_two_eq_submatrix_E6).symm v = _
  exact (starGraphIso_symm_apply E6 starIndexEquivE6
    starCartanMatrix_two_two_two_eq_submatrix_E6 v).trans (starIndexEquivE6_symm_apply v)

/-- The graph isomorphism $`T_{2,4,4} \cong \text{affine } E_7` induced by the explicit
arm-coordinate relabelling. -/
noncomputable def starGraphIsoE7 :
    diagramGraph (starCartanMatrix ![1, 3, 3]) ≃g E7.graph :=
  starGraphIso E7 starIndexEquivE7 starCartanMatrix_one_three_three_eq_submatrix_E7

/-- The star graph isomorphism for affine $`E_7` has the prescribed arm-coordinate map. -/
@[simp] theorem starGraphIsoE7_apply (v : StarIndex ![1, 3, 3]) :
    @DFunLike.coe
      (@SimpleGraph.Iso (StarIndex ![1, 3, 3]) (Fin 8)
        (diagramGraph (starCartanMatrix ![1, 3, 3])) E7.graph)
      (StarIndex ![1, 3, 3]) (fun _ ↦ Fin 8) RelIso.instFunLike starGraphIsoE7 v =
        starIndexEquivE7 v := by
  -- The normalized `Fin 8` coercion prevents `starGraphIso_apply` from matching directly.
  change starGraphIso E7 starIndexEquivE7 starCartanMatrix_one_three_three_eq_submatrix_E7 v = _
  exact starGraphIso_apply E7 starIndexEquivE7
    starCartanMatrix_one_three_three_eq_submatrix_E7 v

/-- The inverse affine $`E_7` graph isomorphism, listed in affine-node order. -/
@[simp] theorem starGraphIsoE7_symm_apply (v : Fin 8) :
    (@SimpleGraph.Iso.symm (StarIndex ![1, 3, 3]) (Fin 8)
      (diagramGraph (starCartanMatrix ![1, 3, 3])) E7.graph starGraphIsoE7) v =
      ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨1, ⟨0, by decide⟩⟩,
        some ⟨1, ⟨1, by decide⟩⟩, some ⟨1, ⟨2, by decide⟩⟩,
        some ⟨2, ⟨0, by decide⟩⟩, some ⟨2, ⟨1, by decide⟩⟩,
        some ⟨2, ⟨2, by decide⟩⟩] v := by
  -- The normalized `Fin 8` coercion prevents `starGraphIso_symm_apply` from matching directly.
  change
    (starGraphIso E7 starIndexEquivE7 starCartanMatrix_one_three_three_eq_submatrix_E7).symm v = _
  exact (starGraphIso_symm_apply E7 starIndexEquivE7
    starCartanMatrix_one_three_three_eq_submatrix_E7 v).trans (starIndexEquivE7_symm_apply v)

/-- The graph isomorphism $`T_{2,3,6} \cong \text{affine } E_8` induced by the explicit
arm-coordinate relabelling. -/
noncomputable def starGraphIsoE8 :
    diagramGraph (starCartanMatrix ![1, 2, 5]) ≃g E8.graph :=
  starGraphIso E8 starIndexEquivE8 starCartanMatrix_one_two_five_eq_submatrix_E8

/-- The star graph isomorphism for affine $`E_8` has the prescribed arm-coordinate map. -/
@[simp] theorem starGraphIsoE8_apply (v : StarIndex ![1, 2, 5]) :
    @DFunLike.coe
      (@SimpleGraph.Iso (StarIndex ![1, 2, 5]) (Fin 9)
        (diagramGraph (starCartanMatrix ![1, 2, 5])) E8.graph)
      (StarIndex ![1, 2, 5]) (fun _ ↦ Fin 9) RelIso.instFunLike starGraphIsoE8 v =
        starIndexEquivE8 v := by
  -- The normalized `Fin 9` coercion prevents `starGraphIso_apply` from matching directly.
  change starGraphIso E8 starIndexEquivE8 starCartanMatrix_one_two_five_eq_submatrix_E8 v = _
  exact starGraphIso_apply E8 starIndexEquivE8
    starCartanMatrix_one_two_five_eq_submatrix_E8 v

/-- The inverse affine $`E_8` graph isomorphism, listed in affine-node order. -/
@[simp] theorem starGraphIsoE8_symm_apply (v : Fin 9) :
    (@SimpleGraph.Iso.symm (StarIndex ![1, 2, 5]) (Fin 9)
      (diagramGraph (starCartanMatrix ![1, 2, 5])) E8.graph starGraphIsoE8) v =
      ![none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨1, ⟨0, by decide⟩⟩,
        some ⟨1, ⟨1, by decide⟩⟩, some ⟨2, ⟨0, by decide⟩⟩,
        some ⟨2, ⟨1, by decide⟩⟩, some ⟨2, ⟨2, by decide⟩⟩,
        some ⟨2, ⟨3, by decide⟩⟩, some ⟨2, ⟨4, by decide⟩⟩] v := by
  -- The normalized `Fin 9` coercion prevents `starGraphIso_symm_apply` from matching directly.
  change
    (starGraphIso E8 starIndexEquivE8 starCartanMatrix_one_two_five_eq_submatrix_E8).symm v = _
  exact (starGraphIso_symm_apply E8 starIndexEquivE8
    starCartanMatrix_one_two_five_eq_submatrix_E8 v).trans (starIndexEquivE8_symm_apply v)

end AffineDynkinType

end TauCeti
