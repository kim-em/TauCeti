/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# The differential of a tensor product of complexes

For two complexes $`X` and $`Y` whose tensor product exists, {name}`HomologicalComplex.HasTensor`
for $`X` and $`Y`, Mathlib's {name}`HomologicalComplex.tensorObj` of $`X` and $`Y` totalizes their
degreewise tensor product. Its signs are the tensor signs of the complex shape,
$`\varepsilon_1 (p, q) = 1` and $`\varepsilon_2 (p, q) = \varepsilon p`: this is
{name}`Int.negOnePow` of $`p` for cochain complexes indexed by $`\mathbb{Z}` and $`(-1)^p` for chain
complexes indexed by $`\mathbb{N}`. Mathlib's {name}`HomologicalComplex.monoidalCategoryStruct`,
under the conditions on all graded objects listed in the implementation notes, takes
$`\operatorname{tensorObj}(X, Y)` as the tensor product $`X \otimes Y`. The full monoidal instance
{name}`HomologicalComplex.monoidalCategory` assumes further conditions, and when it is available its
tensor product is this same $`X \otimes Y`. This file records the resulting differential on a
homogeneous summand, $`d (x \otimes y) = d x \otimes y + \varepsilon p \cdot x \otimes d y` for $`x`
of degree $`p`, in any preadditive monoidal category whose tensor product is additive in each
variable, as Mathlib's construction assumes. For complexes of any shape with tensor signs it is a
rewrite rule that applies when both factors have a differential out of their degrees,
$`\operatorname{Rel}_c(p, p')` and $`\operatorname{Rel}_c(q, q')`, towards the total degree $`j'`
given by $`p' + q = j'`; the tensor signs then force $`p + q' = j'` as well, so both terms land in
$`j'`. Two boundary rules cover a summand where one factor has no differential out of its degree,
such as degree $`0` of a chain complex indexed by $`\mathbb{N}`, while the other factor has one,
{name}`ComplexShape.Rel` of $`c` at $`q` and $`q'` or {name}`ComplexShape.Rel` of $`c` at $`p` and
$`p'`, landing in the target degree, $`p + q' = j'` or $`p' + q = j'`: only the term of that other
factor remains. When neither factor has a differential out of its degree, the differential vanishes
on the summand. For cochain complexes indexed by $`\mathbb{Z}`, the sign is evaluated to $`(-1)^p`.
For chain complexes indexed by $`\mathbb{N}`, the differential is also given as its two parts
{name}`HomologicalComplex.mapBifunctor.D₁` and {name}`HomologicalComplex.mapBifunctor.D₂`, where a
part vanishes on a summand whose factor of degree zero it would differentiate.

## Main results

* {forward}`HomologicalComplex.ιTensorObj_d_of_rel`: the differential of
  $`\operatorname{tensorObj}(X, Y)` restricted to the summand $`X_p \otimes Y_q`, for complexes of
  any shape $`c` with tensor signs whose tensor product exists, given $`\operatorname{Rel}_c(p, p')`
  and $`\operatorname{Rel}_c(q, q')` and the target degree $`j'` with $`p' + q = j'`.
* {forward}`HomologicalComplex.ιTensorObj_d_of_not_rel_left` and
  {forward}`HomologicalComplex.ιTensorObj_d_of_not_rel_right`: the same differential on a summand
  where the first, respectively second, factor has no differential out of its degree, while the
  other factor has a differential, {name}`ComplexShape.Rel` of $`c` at $`q` and $`q'` or
  {name}`ComplexShape.Rel` of $`c` at $`p` and $`p'`, landing in the target degree, $`p + q' = j'`
  or $`p' + q = j'`.
* {forward}`HomologicalComplex.ιTensorObj_d_eq_zero`: the same differential vanishes on a summand
  where neither factor has a differential out of its degree.
* {forward}`HomologicalComplex.ιTensorObj_d`: the differential of $`\operatorname{tensorObj}(X, Y)`
  restricted to the summand $`X_p \otimes Y_q`, for cochain complexes indexed by $`\mathbb{Z}` whose
  tensor product exists.
* {forward}`HomologicalComplex.tensor_d`: the differential of the monoidal tensor product
  $`X \otimes Y` is that of $`\operatorname{tensorObj}(X, Y)`, for complexes of any shape with
  tensor signs.
* {forward}`HomologicalComplex.ιTensorObj_tensor_d` and
  {forward}`HomologicalComplex.ιTensorObj_tensor_d'`: the formula for the monoidal tensor product
  $`X \otimes Y` of cochain complexes indexed by $`\mathbb{Z}`, through
  {forward}`HomologicalComplex.tensor_d`; the primed form takes arbitrary names for the successor
  degrees.
* {forward}`ChainComplex.ιTensorObj_D₁_succ`, {forward}`ChainComplex.ιTensorObj_D₁_zero`,
  {forward}`ChainComplex.ιTensorObj_D₂_succ` and {forward}`ChainComplex.ιTensorObj_D₂_zero`: the two
  parts of the differential of $`\operatorname{tensorObj}(K_1, K_2)` on a homogeneous summand, for
  chain complexes indexed by $`\mathbb{N}` whose tensor product exists.

## Implementation notes

The rules for {name}`HomologicalComplex.tensorObj` of $`X` and $`Y` only assume that the tensor
product of the given pair of complexes exists, {name}`HomologicalComplex.HasTensor` for $`X` and
$`Y`. A monoidal structure on all complexes needs much more, and it can fail where pairwise tensor
products exist: for bounded complexes of finite-dimensional vector spaces, the tensor product of two
arbitrary graded objects can need infinite coproducts. The corollaries
{forward}`HomologicalComplex.ιTensorObj_tensor_d` and
{forward}`HomologicalComplex.ιTensorObj_tensor_d'` restate only the specializations to cochain
complexes indexed by $`\mathbb{Z}` for $`X \otimes Y` in Mathlib's
{name}`HomologicalComplex.monoidalCategoryStruct`: the first is
{forward}`HomologicalComplex.ιTensorObj_d`, the second
{forward}`HomologicalComplex.ιTensorObj_d_of_rel` at {lean}`ComplexShape.up ℤ` with the sign
evaluated. They exist because {tactic}`rw` and {tactic}`simp` do not see through $`X \otimes Y` to
{name}`HomologicalComplex.tensorObj` of $`X` and $`Y`; for other shapes, rewrite with
{forward}`HomologicalComplex.tensor_d`, which records that identification for complexes of any
shape. Their section variables are exactly the instances that structure takes: a zero object, the
coproducts {name (full := CategoryTheory.GradedObject.HasTensor)}`GradedObject.HasTensor`,
preservation of the initial object by $`- \otimes X_2`, and the conditions
{name (full := CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor)}`GradedObject.HasGoodTensor₁₂Tensor`
and
{name (full := CategoryTheory.GradedObject.HasGoodTensorTensor₂₃)}`GradedObject.HasGoodTensorTensor₂₃`.
For the category of $`R`-modules, instance search finds all of them once
{module -checked}`Mathlib.Algebra.Category.ModuleCat.Colimits`,
{module -checked}`Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed` and
{module -checked}`Mathlib.CategoryTheory.Monoidal.Closed.Braided` are imported.

The unprimed cochain formulas are {tactic}`simp` lemmas, derived from
{forward}`HomologicalComplex.ιTensorObj_d_of_rel`, which needs the target degrees as arguments. That
lemma, the boundary rules and the primed cochain formula, whose successor degrees are arbitrary, are
meant to be passed explicitly to {tactic}`rw` or {tactic}`simp only` with the hypotheses that fix
those degrees. The vanishing rule {forward}`HomologicalComplex.ιTensorObj_d_eq_zero` fixes no
degree, so it is a {tactic}`simp` lemma; it fires when {tactic}`simp` proves that neither factor has
a differential out of its degree.
-/

public section

open CategoryTheory Limits MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]

namespace HomologicalComplex

section HasTensor

section Shape

variable {I : Type*} [AddMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
  (X Y : HomologicalComplex C c) [X.HasTensor Y]

/-- The differential of the tensor product {lean}`HomologicalComplex.tensorObj X Y` of two complexes
of any shape with tensor signs, on the summand {lean}`X.X p ⊗ Y.X q`, is the sum of the two factor
differentials towards degrees {lean}`p'` and {lean}`q'`, with the sign {lean}`c.ε p` on the second
term. It applies when both factors have a differential out of their degrees, {lean}`c.Rel p p'` and
{lean}`c.Rel q q'`; the target degree {lean}`j'` is fixed by $`p' + q = j'`, and then $`p + q' = j'`
holds as well, since the tensor signs make $`p + q` related to both $`p' + q` and $`p + q'`. Where
one factor has no differential out of its degree and the other has one landing in {lean}`j'`, use
{forward}`HomologicalComplex.ιTensorObj_d_of_not_rel_left` or
{forward}`HomologicalComplex.ιTensorObj_d_of_not_rel_right`, and where neither factor has one,
{forward}`HomologicalComplex.ιTensorObj_d_eq_zero`. -/
@[reassoc]
lemma ιTensorObj_d_of_rel {p q j p' q' j' : I} (hpq : p + q = j) (hp : c.Rel p p')
    (hq : c.Rel q q') (hp' : p' + q = j') :
    ιTensorObj X Y p q j hpq ≫ (tensorObj X Y).d j j' =
      (X.d p p' ▷ Y.X q) ≫ ιTensorObj X Y p' q j' hp' +
        c.ε p • ((X.X p ◁ Y.d q q') ≫
          ιTensorObj X Y p q' j' ((c.next_eq (c.add_rel p hq) (c.rel_add hp q)).trans hp')) := by
  simp [mapBifunctor.d_eq, mapBifunctor.d₁_eq X Y _ c hp q j' hp',
    mapBifunctor.d₂_eq X Y _ c p hq j' ((c.next_eq (c.add_rel p hq) (c.rel_add hp q)).trans hp')]

/-- The differential of the tensor product {lean}`HomologicalComplex.tensorObj X Y` on the summand
{lean}`X.X p ⊗ Y.X q`, when the first factor has no differential out of degree {lean}`p` but the
second has one, {lean}`c.Rel q q'`, landing in the target degree, $`p + q' = j'`: only the
differential of the second factor towards degree {lean}`q'` remains, with the sign {lean}`c.ε p`. -/
@[reassoc]
lemma ιTensorObj_d_of_not_rel_left {p q j q' j' : I} (hpq : p + q = j)
    (hp : ¬ c.Rel p (c.next p)) (hq : c.Rel q q') (hq' : p + q' = j') :
    ιTensorObj X Y p q j hpq ≫ (tensorObj X Y).d j j' =
      c.ε p • ((X.X p ◁ Y.d q q') ≫ ιTensorObj X Y p q' j' hq') := by
  simp [mapBifunctor.d_eq, mapBifunctor.d₁_eq_zero X Y _ c p q j' hp,
    mapBifunctor.d₂_eq X Y _ c p hq j' hq']

/-- The differential of the tensor product {lean}`HomologicalComplex.tensorObj X Y` on the summand
{lean}`X.X p ⊗ Y.X q`, when the second factor has no differential out of degree {lean}`q` but the
first has one, {lean}`c.Rel p p'`, landing in the target degree, $`p' + q = j'`: only the
differential of the first factor towards degree {lean}`p'` remains. -/
@[reassoc]
lemma ιTensorObj_d_of_not_rel_right {p q j p' j' : I} (hpq : p + q = j) (hp : c.Rel p p')
    (hq : ¬ c.Rel q (c.next q)) (hp' : p' + q = j') :
    ιTensorObj X Y p q j hpq ≫ (tensorObj X Y).d j j' =
      (X.d p p' ▷ Y.X q) ≫ ιTensorObj X Y p' q j' hp' := by
  simp [mapBifunctor.d_eq, mapBifunctor.d₁_eq X Y _ c hp q j' hp',
    mapBifunctor.d₂_eq_zero X Y _ c p q j' hq]

/-- The differential of the tensor product {lean}`HomologicalComplex.tensorObj X Y` vanishes on the
summand {lean}`X.X p ⊗ Y.X q` when neither factor has a differential out of its degree. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_d_eq_zero {p q j : I} (hpq : p + q = j) (hp : ¬ c.Rel p (c.next p))
    (hq : ¬ c.Rel q (c.next q)) (j' : I) :
    ιTensorObj X Y p q j hpq ≫ (tensorObj X Y).d j j' = 0 := by
  simp [mapBifunctor.d_eq, mapBifunctor.d₁_eq_zero X Y _ c p q j' hp,
    mapBifunctor.d₂_eq_zero X Y _ c p q j' hq]

end Shape

variable (X Y : CochainComplex C ℤ) [X.HasTensor Y]

/-- The differential of the tensor product {lean}`HomologicalComplex.tensorObj X Y` of two cochain
complexes on a homogeneous summand is the sum of the two factor differentials, with the Koszul
sign on the second term. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_d (p q j : ℤ) (hpq : p + q = j) :
    ιTensorObj X Y p q j hpq ≫ (tensorObj X Y).d j (j + 1) =
      (X.d p (p + 1) ▷ Y.X q) ≫ ιTensorObj X Y (p + 1) q (j + 1) (by omega) +
        p.negOnePow • ((X.X p ◁ Y.d q (q + 1)) ≫ ιTensorObj X Y p (q + 1) (j + 1) (by omega)) := by
  simpa only [ComplexShape.ε_up_ℤ] using ιTensorObj_d_of_rel X Y hpq (p' := p + 1)
    (q' := q + 1) (j' := j + 1) (ComplexShape.up_mk _ _ rfl) (ComplexShape.up_mk _ _ rfl)
    (by omega)

end HasTensor

section Monoidal

variable {I : Type*} [AddMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
  [HasZeroObject C] [∀ X₁ X₂ : GradedObject I C, GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁ X₂ X₃ : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The differential of the monoidal tensor product $`X \otimes Y` of
{name}`HomologicalComplex.monoidalCategoryStruct` is the differential of
{lean}`HomologicalComplex.tensorObj X Y`. -/
lemma tensor_d (X Y : HomologicalComplex C c) (i j : I) :
    (X ⊗ Y).d i j = (tensorObj X Y).d i j :=
  (rfl)

end Monoidal

variable [HasZeroObject C] [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- {name}`HomologicalComplex.ιTensorObj_d` for the monoidal tensor product $`X \otimes Y` of
{name}`HomologicalComplex.monoidalCategoryStruct`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_tensor_d (X Y : CochainComplex C ℤ) (p q j : ℤ) (hpq : p + q = j) :
    ιTensorObj X Y p q j hpq ≫ (X ⊗ Y).d j (j + 1) =
      (X.d p (p + 1) ▷ Y.X q) ≫ ιTensorObj X Y (p + 1) q (j + 1) (by omega) +
        p.negOnePow • ((X.X p ◁ Y.d q (q + 1)) ≫ ιTensorObj X Y p (q + 1) (j + 1) (by omega)) := by
  rw [tensor_d]
  exact ιTensorObj_d X Y p q j hpq

/-- {name}`HomologicalComplex.ιTensorObj_d_of_rel` for the monoidal tensor product $`X \otimes Y` of
{name}`HomologicalComplex.monoidalCategoryStruct` of cochain complexes indexed by $`\mathbb{Z}`,
with the sign evaluated: {name}`HomologicalComplex.ιTensorObj_tensor_d` with arbitrary indices
{lean}`p'`, {lean}`q'` and {lean}`j'` for the successors of {lean}`p`, {lean}`q` and {lean}`j`.
Unlike {name}`HomologicalComplex.ιTensorObj_tensor_d`, it is not a {tactic}`simp` lemma: pass it
explicitly to {tactic}`rw` or {tactic}`simp only`. -/
@[reassoc]
lemma ιTensorObj_tensor_d' (X Y : CochainComplex C ℤ) {p q j p' q' j' : ℤ}
    (hpq : p + q = j) (hp : p + 1 = p') (hq : q + 1 = q') (hj : j + 1 = j') :
    ιTensorObj X Y p q j hpq ≫ (X ⊗ Y).d j j' =
      (X.d p p' ▷ Y.X q) ≫ ιTensorObj X Y p' q j' (by omega) +
        p.negOnePow • ((X.X p ◁ Y.d q q') ≫ ιTensorObj X Y p q' j' (by omega)) := by
  rw [tensor_d]
  simpa only [ComplexShape.ε_up_ℤ] using ιTensorObj_d_of_rel X Y hpq (ComplexShape.up_mk _ _ hp)
    (ComplexShape.up_mk _ _ hq) (by omega)

end HomologicalComplex

namespace ChainComplex

open HomologicalComplex

variable (K₁ K₂ : ChainComplex C ℕ) [K₁.HasTensor K₂]

/-- The first part of the differential of a tensor product of chain complexes, on a summand whose
first factor has positive degree, is the differential of the first factor. -/
@[reassoc]
lemma ιTensorObj_D₁_succ (r s n : ℕ) (h : r + 1 + s = n + 1) :
    ιTensorObj K₁ K₂ (r + 1) s (n + 1) h ≫
        mapBifunctor.D₁ K₁ K₂ (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n =
      (K₁.d (r + 1) r ▷ K₂.X s) ≫ ιTensorObj K₁ K₂ r s n (by omega) := by
  have hr : (ComplexShape.down ℕ).Rel (r + 1) r := by simp
  rw [mapBifunctor.ι_D₁, mapBifunctor.d₁_eq _ _ _ _
    hr _ _ (by simp; omega)]
  simp

/-- The first part of the differential of a tensor product of chain complexes vanishes on a
summand whose first factor has degree zero. -/
@[reassoc]
lemma ιTensorObj_D₁_zero (n : ℕ) :
    ιTensorObj K₁ K₂ 0 (n + 1) (n + 1) (by omega) ≫
        mapBifunctor.D₁ K₁ K₂ (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n = 0 := by
  rw [mapBifunctor.ι_D₁, mapBifunctor.d₁_eq_zero]
  simp

/-- The second part of the differential of a tensor product of chain complexes, on a summand whose
second factor has positive degree, is the differential of the second factor with the Koszul sign
$`(-1)^r` of the degree {lean}`r` of the first factor. -/
@[reassoc]
lemma ιTensorObj_D₂_succ (r s n : ℕ) (h : r + (s + 1) = n + 1) :
    ιTensorObj K₁ K₂ r (s + 1) (n + 1) h ≫
        mapBifunctor.D₂ K₁ K₂ (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n =
      ((-1 : ℤ) ^ r) •
        (K₁.X r ◁ K₂.d (s + 1) s) ≫ ιTensorObj K₁ K₂ r s n (by omega) := by
  have hs : (ComplexShape.down ℕ).Rel (s + 1) s := by simp
  rw [mapBifunctor.ι_D₂, mapBifunctor.d₂_eq _ _ _ _ _
    hs _ (by simp; omega)]
  simp [Units.smul_def]

/-- The second part of the differential of a tensor product of chain complexes vanishes on a
summand whose second factor has degree zero. -/
@[reassoc]
lemma ιTensorObj_D₂_zero (n : ℕ) :
    ιTensorObj K₁ K₂ (n + 1) 0 (n + 1) (by omega) ≫
        mapBifunctor.D₂ K₁ K₂ (curriedTensor C) (ComplexShape.down ℕ) (n + 1) n = 0 := by
  rw [mapBifunctor.ι_D₂, mapBifunctor.d₂_eq_zero]
  simp

end ChainComplex
