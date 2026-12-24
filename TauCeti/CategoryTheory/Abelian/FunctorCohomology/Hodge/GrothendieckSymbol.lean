/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.AffineSpace
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.Algebra.Category.Grp.Adjunctions
import TauCeti.LinearAlgebra.Matrix.Determinant.DotProductMinor
import TauCeti.RingTheory.Ideal.Maps

set_option doc.verso true

/-!
# Grothendieck's symbol $`[dT/T]` in Hodge cohomology

Let $`k` be a commutative ring and $`d` a natural number. Write $`\mathbb{A}^d` for affine
$`d`-space as a functor on $`k`-algebras and $`\mathbb{A}^d \setminus 0` for its subfunctor of
unimodular vectors ({name}`TauCeti.CommAlgCat.unimodular`). Grothendieck's symbol is the class
```
  [dT/T] ∈ H^d_Hdg(𝔸^d, 𝔸^d ∖ 0)
```
of the cocycle
$`(v, l_1, \ldots, l_d) \mapsto \det(l_1, \ldots, l_d) \cdot dT_1 \wedge \cdots \wedge dT_d` on
points $`v` of $`\mathbb{A}^d` with values in square-zero extensions $`A \oplus A^\iota` and
witnesses $`l_j` with $`l_j(v) = 1`. A point has a witness exactly when it is unimodular, so
{name}`CategoryTheory.Witnessed.cocycleClass` turns this cocycle into a class relative to
$`\mathbb{A}^d \setminus 0`. The witnesses are taken among $`d`-tuples in $`A \oplus A^\iota`,
and only their components in $`A` enter the relation and the cocycle.

## Main definitions

* {forward_lean}`TauCeti.CommAlgCat.HodgePair.symbolRel d`: the witness relation $`l(v) = 1`
  between $`d`-tuples $`v` and $`l` in the square-zero extensions, read on the components in
  the base algebra.
* {forward_lean}`TauCeti.CommAlgCat.HodgePair.symbolCochain d`: the cochain
  $`(v, l_1, \ldots, l_d) \mapsto \det(l_1, \ldots, l_d) \cdot (v_1)_\iota \wedge \cdots \wedge (v_d)_\iota`.
* {forward_lean}`TauCeti.CommAlgCat.HodgePair.symbolCocycle d`: the induced map on the cokernel
  of the witnessed boundary {name}`CategoryTheory.Witnessed.boundary`.
* {forward}`TauCeti.CommAlgCat.HodgePair.symbolClass` $`d`: the symbol $`[dT/T]`, a class in
  the Hodge cohomology ({name}`CategoryTheory.Functor.HodgeCohomology`) of
  $`\mathbb{Z}[\mathbb{A}^d] / \mathbb{Z}[\mathbb{A}^d \setminus 0]` in degree $`d`.

## Main results

* {forward}`TauCeti.CommAlgCat.HodgePair.exists_symbolRel`: every unimodular point has a witness.
* {forward}`TauCeti.CommAlgCat.HodgePair.symbolCochain_app_freeMk`: the value of the cochain on a
  generator.
* {forward}`TauCeti.CommAlgCat.HodgePair.boundary_comp_symbolCochain`: the cochain is a cocycle,
  by the vanishing of the alternating sum of maximal minors
  ({name}`Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one`).
* {forward}`TauCeti.CommAlgCat.HodgePair.toExt_symbolClass`,
  {forward}`TauCeti.CommAlgCat.HodgePair.symbolClass_def`: the symbol is the cocycle class of
  {forward_lean (ns := TauCeti.CommAlgCat.HodgePair)}`symbolCocycle d`, transported along the
  identification {name}`CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso` of
  $`\mathbb{Z}[\mathbb{A}^d] / \mathbb{Z}[\mathbb{A}^d \setminus 0]` restricted to Hodge pairs
  with the relative chains of the restricted subfunctor.

## References

* R. Hartshorne, _Residues and Duality_, Lecture Notes in Math. 20, Springer, 1966, III.9
  (Grothendieck's residue symbol). The cocycle presentation here follows \[ShortProof\].
* \[ShortProof\]: Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean][GrothendieckSymbol], declarations
  [New.Variety.jouanolouRel][GrothendieckSymbol-161],
  [New.Variety.exists\_jouanolouRel\_of\_unimodular][GrothendieckSymbol-175],
  [New.Variety.detCochain][GrothendieckSymbol-194],
  [New.Variety.detCocycle][GrothendieckSymbol-221],
  [New.Variety.volumeForm][GrothendieckSymbol-249],
  [New.Variety.symbolClass][GrothendieckSymbol-255]; generalized from fields to commutative
  rings, with the witnesses taken in the square-zero extensions.

[GrothendieckSymbol]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean
[GrothendieckSymbol-161]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean#L161
[GrothendieckSymbol-175]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean#L175
[GrothendieckSymbol-194]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean#L194
[GrothendieckSymbol-221]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean#L221
[GrothendieckSymbol-249]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean#L249
[GrothendieckSymbol-255]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean#L255
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian TauCeti.Abelian TauCeti.FunctorOfPoints
open TrivSqZeroExt

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k]

/-- Affine `d`-space evaluated on the square-zero extensions `A ⊕ A^ι` of Hodge pairs. -/
local notation "𝔸ₕ" d:max =>
  sqZeroExt ⋙ opOp (_root_.CommAlgCat _) ⋙ affineSpaceFunctor _ (Fin d)

/-- The witness relation of Grothendieck's symbol: pairs $`(v, l)` of {lean}`d`-tuples in
$`A \oplus A^{\iota}` whose components in $`A` satisfy $`l(v) = \sum_j l_j v_j = 1`. -/
def symbolRel (d : ℕ) : Subfunctor ((𝔸ₕ d) ⊗ (𝔸ₕ d) : HodgePair.{u} k ⥤ Type u) where
  obj X := {p | (fun j ↦ (p.2 j).fst) ⬝ᵥ (fun j ↦ (p.1 j).fst) = 1}
  map {X Y} f p hp := by
    -- `(𝔸ₕ d ⊗ 𝔸ₕ d).map f` is `(sqZeroExt.map f).hom` on each coordinate by definition, but the
    -- tensor of type-valued functors and `affineSpaceFunctor` expose no lemma rewriting to it.
    change (fun j ↦ ((sqZeroExt.map f).hom (p.2 j)).fst) ⬝ᵥ
      (fun j ↦ ((sqZeroExt.map f).hom (p.1 j)).fst) = 1
    refine Eq.trans ?_ ((congrArg f.alg.hom hp).trans (map_one _))
    simp only [dotProduct, map_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg₂ (· * ·) (AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod (p.2 j))
        (AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod (p.1 j))

/-- Membership in {lean}`symbolRel (k := k) d`. -/
@[simp]
lemma mem_symbolRel_iff {d : ℕ} {X : HodgePair.{u} k} {p : ((𝔸ₕ d) ⊗ (𝔸ₕ d)).obj X} :
    p ∈ (symbolRel d).obj X ↔ (fun j ↦ (p.2 j).fst) ⬝ᵥ (fun j ↦ (p.1 j).fst) = 1 :=
  Iff.rfl

/-- Every unimodular {lean}`d`-tuple {lean}`v` in $`A \oplus A^{\iota}` has a witness for
{lean}`symbolRel (k := k) d`: the components of {lean}`v` in $`A` generate the unit ideal, so some
$`l \in A^d` has $`l(v) = 1`. -/
lemma exists_symbolRel (d : ℕ) (X : HodgePair.{u} k) (v : (𝔸ₕ d).obj X)
    (hv : v ∈ ((unimodular k (Fin d)).whiskerLeft sqZeroExt).obj X) :
    ∃ l : (𝔸ₕ d).obj X, (v, l) ∈ (symbolRel d).obj X := by
  have h_top := Ideal.span_range_comp_eq_top (fstHom k X.baseAlg (X.Index → X.baseAlg)).toRingHom
    ((mem_unimodular_iff k).mp ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).mp hv))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (h_top.ge Submodule.mem_top)
  exact ⟨fun j ↦ inl (c j), mem_symbolRel_iff.mpr (by simp only [dotProduct, fst_inl]; exact hc)⟩

/-- The value of the cochain of Grothendieck's symbol on a generator $`(v, l_1, \ldots, l_d)`. -/
private noncomputable def symbolCochainFun (d : ℕ) (X : HodgePair.{u} k)
    (t : (Witnessed.functor (symbolRel (k := k) d) d).obj X) :
    ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) :=
  Matrix.det (fun i j ↦ (t.val.2 i j).fst) •
    ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1 j).snd)

/-- The cochain of Grothendieck's symbol: a point $`v` with {lean}`d` witnesses $`l_1, \ldots, l_d`
goes to
$`\det(l_1, \ldots, l_d) \cdot (v_1)_{\iota} \wedge \cdots \wedge (v_d)_{\iota} \in \bigwedge_A A^{\iota}`,
the determinant taken on the components in $`A` and the exterior product on the components in
$`A^{\iota}`. -/
noncomputable def symbolCochain (d : ℕ) :
    Witnessed.functor (symbolRel (k := k) d) d ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp where
  app X := AddCommGrpCat.freeDesc (symbolCochainFun d X)
  naturality X Y f := AddCommGrpCat.freeDesc_naturality
    (F := Witnessed.functor (symbolRel d) d) (H := exteriorAddCommGrp) (symbolCochainFun d) f
    fun t ↦ by
    rw [symbolCochainFun, symbolCochainFun, exteriorAddCommGrp_map_apply,
      ExteriorAlgebra.semilinearMap_smul, ExteriorAlgebra.semilinearMap_ιMulti]
    refine congrArg₂ (· • ·) ((congrArg Matrix.det ?_).trans (AlgHom.map_det _ _).symm)
      (congrArg _ (funext fun j ↦ ?_))
    · ext i j
      exact AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod _
    · exact AlgHom.snd_trivSqZeroExtMapAlgHom f.alg.hom f.mod _

/-- The value of {lean}`symbolCochain (k := k) d` on a generator. -/
lemma symbolCochain_app_freeMk (d : ℕ) {X : HodgePair.{u} k}
    (t : (Witnessed.functor (symbolRel (k := k) d) d).obj X) :
    (symbolCochain d).app X (AddCommGrpCat.freeMk t) =
      (Matrix.det (fun i j ↦ (t.val.2 i j).fst) •
        ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1 j).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
  dsimp only [symbolCochain]
  exact AddCommGrpCat.freeDesc_apply _ t

/-- The cochain of Grothendieck's symbol is a cocycle: the alternating sum of the maximal minors
of a $`(d + 1) \times d` matrix whose rows all take the value $`1` on a vector vanishes. -/
lemma boundary_comp_symbolCochain (d : ℕ) :
    Witnessed.boundary (symbolRel (k := k) d) d ≫ symbolCochain d = 0 := by
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  have h := Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one
    (fun i j ↦ (t.val.2 i j).fst) (fun j ↦ (t.val.1 j).fst) fun i ↦ t.property i
  have h' : ∑ j : Fin (d + 1), ((-1 : ℤ) ^ (j : ℕ) •
      (Matrix.submatrix (fun i l ↦ (t.val.2 i l).fst) j.succAbove id).det) = 0 := by
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
  rw [NatTrans.comp_app, AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.free_comp_apply,
    Witnessed.boundary_app_of]
  refine (map_sum ((symbolCochain d).app X).hom _ _).trans ?_
  have e (j : Fin (d + 1)) : ((symbolCochain d).app X).hom ((-1 : ℤ) ^ (j : ℕ) •
      (FreeAddCommGroup.of ((Witnessed.reindex _ j.succAbove).app X t) :
        (Witnessed.functor (symbolRel d) d ⋙ AddCommGrpCat.free).obj X)) =
      ((-1 : ℤ) ^ (j : ℕ) • (Matrix.submatrix (fun i l ↦ (t.val.2 i l).fst) j.succAbove id).det) •
        (ExteriorAlgebra.ιMulti X.baseAlg d (fun l ↦ (t.val.1 l).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
    refine (map_zsmul ((symbolCochain d).app X).hom _ _).trans
      ((congrArg _ ?_).trans (smul_assoc (_ : ℤ) (_ : X.baseAlg)
        (_ : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))).symm)
    refine (congrArg _ (AddCommGrpCat.freeMk_eq_of _)).symm.trans
      ((symbolCochain_app_freeMk d _).trans ?_)
    simp only [Witnessed.reindex_app_fst, Witnessed.reindex_app_snd]
    rfl
  have hz : ∑ j : Fin (d + 1), ((-1 : ℤ) ^ (j : ℕ) •
      (Matrix.submatrix (fun i l ↦ (t.val.2 i l).fst) j.succAbove id).det) •
        (ExteriorAlgebra.ιMulti X.baseAlg d (fun l ↦ (t.val.1 l).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) = 0 := by
    rw [← Finset.sum_smul, h', zero_smul]
  exact (Finset.sum_congr rfl fun j _ ↦ e j).trans hz

/-- The cocycle of Grothendieck's symbol, on the cokernel of the witnessed boundary in degree
{lean}`d`. -/
noncomputable def symbolCocycle (d : ℕ) :
    cokernel (Witnessed.boundary (symbolRel (k := k) d) d) ⟶ exteriorAddCommGrp :=
  cokernel.desc _ (symbolCochain d) (boundary_comp_symbolCochain d)

/-- {lean}`symbolCocycle (k := k) d` is induced by {lean}`symbolCochain (k := k) d`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_symbolCocycle (d : ℕ) :
    cokernel.π _ ≫ symbolCocycle (k := k) d = symbolCochain d :=
  cokernel.π_desc _ _ _

variable [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- Grothendieck's symbol
$`[dT/T] \in H^d_{\operatorname{Hdg}}(\mathbb{A}^d, \mathbb{A}^d \setminus 0)`: the class of the
cocycle $`(v, l_1, \ldots, l_d) \mapsto \det(l_1, \ldots, l_d) \cdot dT_1 \wedge \cdots \wedge dT_d`
relative to the unimodular vectors. -/
noncomputable def symbolClass (d : ℕ) :
    (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin d)).ι
      AddCommGrpCat.free)).HodgeCohomology.{t} d :=
  (ExtWithAction.toExt _).symm ((Ext.mk₀
    ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
    (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
    (zero_add d))

/-- Grothendieck's symbol is the cocycle class of {lean}`symbolCocycle (k := k) d`
({name}`CategoryTheory.Witnessed.cocycleClass`), transported along
{name}`CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso`. -/
lemma toExt_symbolClass (d : ℕ) :
    ExtWithAction.toExt _ (symbolClass.{t} (k := k) d) =
      (Ext.mk₀ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
        (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
        (zero_add d) :=
  AddEquiv.apply_symm_apply _ _

/-- {lean}`symbolClass.{t} (k := k) d` is the preimage under {name}`ExtWithAction.toExt` of the
transported cocycle class of {lean}`symbolCocycle (k := k) d`. -/
lemma symbolClass_def (d : ℕ) :
    symbolClass.{t} (k := k) d = (ExtWithAction.toExt _).symm ((Ext.mk₀
      ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
      (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
      (zero_add d)) :=
  (AddEquiv.eq_symm_apply _).2 (toExt_symbolClass d)

end TauCeti.CommAlgCat.HodgePair
