/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Picard group of a numerical type

Let $`T` be a numerical type, with components $`i`, multiplicities $`m_i`, weights $`w_i` and
intersection matrix $`A = (a_{ij})`. A _multidegree_ of $`T` is a tuple
$`d \colon \operatorname{Component}(T) \to \mathbb{Z}`, and the Picard group of $`T` is the cokernel
of

$`e_i \mapsto \sum_j (a_{ij} / w_j) e_j`,

as in [Stacks, Tag 0C7H](https://stacks.math.columbia.edu/tag/0C7H). Everything in this file is
purely numerical: it is a construction on the combinatorial datum $`T` alone, and no model, line
bundle or realisation statement occurs in any definition or proof below.

The geometry the construction abstracts, and from which the terminology is borrowed, is the
following. On the special fibre of a regular model realising $`T`, a line bundle has a multidegree:
the tuple of the degrees of its restrictions to the components, each taken over the constant field
$`\kappa_i` of its own component. The degree over $`\kappa_j` of the restriction to $`C_j` of the
line bundle attached to $`C_i` is $`a_{ij} / w_j`, so the bundles coming from the components
themselves have multidegrees spanning the image of the map above.

The divisions $`a_{ij} / w_j` are exact: the defining axiom of a numerical type gives
$`w_j \mid a_{ji}`, and the intersection matrix is symmetric. Performing them is not cosmetic. The
cokernel $`\operatorname{Coker}(A)` of the intersection matrix itself is a _different_ group, and
the comparison map $`\operatorname{Pic}(T) \to \operatorname{Coker}(A)` induced by
$`e_j \mapsto w_je_j` is injective but, as soon as one weight exceeds one, not surjective. Both
halves of that statement are proved below.

## Main definitions

* {forward}`TauCeti.NumericalType.weightedIntersection`: the matrix $`a'_{ij} = a_{ij} / w_j`.
* {forward}`TauCeti.NumericalType.principalDivisors`: the subgroup of multidegrees spanned by the
  rows of $`A'`, and {forward}`TauCeti.NumericalType.intersectionRelations`, the subgroup spanned by
  the rows of $`A` itself.
* {forward}`TauCeti.NumericalType.Pic`: the Picard group of a numerical type, the cokernel of $`A'`,
  and {forward}`TauCeti.NumericalType.Coker`, the cokernel of $`A`.
* {forward}`TauCeti.NumericalType.picToCoker`: the comparison map
  $`\operatorname{Pic}(T) \to \operatorname{Coker}(A)` induced by $`e_j \mapsto w_je_j`.
* {forward}`TauCeti.NumericalType.degree`: the total degree $`\sum_j m_j w_j d_j` of a multidegree,
  as a homomorphism on $`\operatorname{Pic}(T)`.
* {forward}`TauCeti.NumericalType.Equiv.picCongr`: the isomorphism of Picard groups induced by an
  equivalence of numerical types.

## Main results

* {forward}`TauCeti.NumericalType.picToCoker_injective`: the comparison map is injective, which is
  the assertion of [Stacks, Tag 0CE7](https://stacks.math.columbia.edu/tag/0CE7).
* {forward}`TauCeti.NumericalType.picToCoker_surjective_iff`: it is surjective exactly when every
  weight is one, so $`\operatorname{Pic}(T)` is a strictly finer invariant than
  $`\operatorname{Coker}(A)`.
* {forward}`TauCeti.NumericalType.smul_ne_zero_of_degree_ne_zero`: a class of nonzero total degree
  has infinite order, and {forward}`TauCeti.NumericalType.smul_mk_single_ne_zero`, its special case
  for the class of the unit multidegree supported at a component, whose total degree is
  $`m_iw_i \ne 0`. With the finite generation that $`\operatorname{Pic}(T)` inherits from
  $`\mathbb{Z}^{\operatorname{Component}}` this is half of the assertion that
  $`\operatorname{Pic}(T)` is finitely generated of rank one.
* {forward}`TauCeti.NumericalType.Equiv.picCongr` and
  {forward}`TauCeti.NumericalType.Equiv.degree_picCongr`: the Picard group and the total degree do
  not depend on the chosen indexing of the components.

## Implementation notes

Multidegrees are plain functions $`\operatorname{Component}(T) \to \mathbb{Z}`, and the two relation
subgroups are ranges of {name}`Matrix.vecMulLinear`, so $`\operatorname{Pic}(T)` and
$`\operatorname{Coker}(A)` are literally cokernels of $`\mathbb{Z}`-linear maps and inherit their
module structure from {name}`Submodule.Quotient.module`. Invariance under reindexing of the
component set, in the sense of {name}`TauCeti.NumericalType.reindex`, is the special case of
{forward}`TauCeti.NumericalType.Equiv.picCongr` at {name}`TauCeti.NumericalType.equivReindex`; it is
transport along {name}`LinearEquiv.funCongrLeft`.
-/

public section

namespace TauCeti

open Finset Matrix

namespace NumericalType

universe u v w

variable (T : NumericalType.{u})

/-! ### The weighted intersection matrix -/

/-- The weighted intersection matrix $`a'_{ij} = a_{ij} / w_j` of a numerical type. Its $`i`-th row
is the multidegree attached to the $`i`-th component: geometrically, the $`j`-th entry is the
degree, over the constant field $`\kappa_j` of the $`j`-th component, of the restriction to $`C_j`
of the line bundle attached to $`C_i`.

The division is exact by {name}`TauCeti.NumericalType.weight_dvd_intersection`; see
{forward}`TauCeti.NumericalType.weightedIntersection_mul_weight`. -/
def weightedIntersection : Matrix T.Component T.Component ℤ :=
  .of fun i j ↦ T.intersection i j / (T.weight j : ℤ)

/-- The entries of the weighted intersection matrix. -/
@[simp]
lemma weightedIntersection_apply (i j : T.Component) :
    T.weightedIntersection i j = T.intersection i j / (T.weight j : ℤ) := (rfl)

/-- The division defining the weighted intersection matrix is exact.

This is not a {tactic}`simp` lemma: {name}`TauCeti.NumericalType.weightedIntersection_apply`
rewrites the left-hand side to $`a_{ij} / w_j \cdot w_j`, so the statement is not in
{tactic}`simp`-normal form. -/
lemma weightedIntersection_mul_weight (i j : T.Component) :
    T.weightedIntersection i j * (T.weight j : ℤ) = T.intersection i j :=
  Int.ediv_mul_cancel (T.weight_dvd_intersection i j)

/-- Rescaling the columns of the weighted intersection matrix by the weights returns the
intersection matrix. -/
lemma weightedIntersection_mul_diagonal :
    T.weightedIntersection * Matrix.diagonal (fun i ↦ (T.weight i : ℤ)) = T.intersection := by
  ext i j
  rw [Matrix.mul_diagonal, weightedIntersection_mul_weight]

/-! ### Multidegrees and the two relation subgroups -/

/-- Rescaling the $`j`-th coordinate of a multidegree by the weight $`w_j`, that is, the map
$`e_j \mapsto w_je_j`. Geometrically it converts a degree measured over the constant field
$`\kappa_j` into a degree measured over the residue field. -/
def weightScaling : (T.Component → ℤ) →ₗ[ℤ] T.Component → ℤ :=
  (Matrix.diagonal fun i ↦ (T.weight i : ℤ)).vecMulLinear

/-- The coordinates of a weight-rescaled multidegree. -/
@[simp]
lemma weightScaling_apply (d : T.Component → ℤ) (j : T.Component) :
    T.weightScaling d j = d j * (T.weight j : ℤ) :=
  Matrix.vecMul_diagonal _ _ _

private lemma weight_ne_zero (j : T.Component) : (T.weight j : ℤ) ≠ 0 :=
  (Int.natCast_pos.mpr (T.weight j).pos).ne'

/-- Rescaling by the weights is injective, the weights being positive. -/
lemma weightScaling_injective : Function.Injective T.weightScaling := fun _ _ h ↦
  funext fun j ↦ mul_right_cancel₀ (T.weight_ne_zero j) (by simpa using congrFun h j)

/-- Rescaling by the weights carries the rows of the weighted intersection matrix to the rows of
the intersection matrix, at the level of the linear maps they induce. -/
lemma weightScaling_comp_weightedIntersection :
    T.weightScaling ∘ₗ T.weightedIntersection.vecMulLinear = T.intersection.vecMulLinear :=
  LinearMap.ext fun d ↦ by
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, weightScaling, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, weightedIntersection_mul_diagonal, Matrix.vecMulLinear_apply]

/-- The principal multidegrees of a numerical type: the subgroup spanned by the rows
$`j \mapsto a_{ij} / w_j` of the weighted intersection matrix, that is, by the multidegrees attached
to the components. -/
def principalDivisors : Submodule ℤ (T.Component → ℤ) :=
  LinearMap.range T.weightedIntersection.vecMulLinear

/-- The subgroup spanned by the rows of the intersection matrix itself, the unweighted analogue of
{name}`TauCeti.NumericalType.principalDivisors`. -/
def intersectionRelations : Submodule ℤ (T.Component → ℤ) :=
  LinearMap.range T.intersection.vecMulLinear

/-- Membership in the principal multidegrees, spelled out. -/
lemma mem_principalDivisors_iff {d : T.Component → ℤ} :
    d ∈ T.principalDivisors ↔ ∃ v, v ᵥ* T.weightedIntersection = d :=
  LinearMap.mem_range

/-- Membership in the span of the rows of the intersection matrix, spelled out. -/
lemma mem_intersectionRelations_iff {d : T.Component → ℤ} :
    d ∈ T.intersectionRelations ↔ ∃ v, v ᵥ* T.intersection = d :=
  LinearMap.mem_range

/-- Rescaling by the weights carries the principal multidegrees exactly onto the span of the rows
of the intersection matrix. -/
lemma map_weightScaling_principalDivisors :
    T.principalDivisors.map T.weightScaling = T.intersectionRelations := by
  rw [principalDivisors, ← LinearMap.range_comp, weightScaling_comp_weightedIntersection,
    intersectionRelations]

/-- Every row of the intersection matrix is divisible by the weights, so the relations it spans
are themselves weight-rescaled multidegrees. -/
lemma intersectionRelations_le_range_weightScaling :
    T.intersectionRelations ≤ LinearMap.range T.weightScaling := by
  rw [← map_weightScaling_principalDivisors]
  exact LinearMap.map_le_range

/-- Rescaling by the weights descends to the quotients defining $`\operatorname{Pic}(T)` and
$`\operatorname{Coker}(A)`. -/
lemma principalDivisors_le_comap_intersectionRelations :
    T.principalDivisors ≤ T.intersectionRelations.comap T.weightScaling :=
  Submodule.map_le_iff_le_comap.mp T.map_weightScaling_principalDivisors.le

/-! ### The Picard group and the cokernel of the intersection matrix -/

/-- The Picard group of a numerical type: the cokernel of $`e_i \mapsto \sum_j (a_{ij}/w_j) e_j`, as
in [Stacks, Tag 0C7H](https://stacks.math.columbia.edu/tag/0C7H). Its elements are multidegrees
{lean}`T.Component → ℤ` modulo the principal ones, the rows of the weighted intersection matrix. -/
abbrev Pic := (T.Component → ℤ) ⧸ T.principalDivisors

/-- The cokernel of the intersection matrix of a numerical type. It is a coarser invariant than
{name}`TauCeti.NumericalType.Pic`; see {forward}`TauCeti.NumericalType.picToCoker_surjective_iff`.
-/
abbrev Coker := (T.Component → ℤ) ⧸ T.intersectionRelations

/-- The comparison map $`\operatorname{Pic}(T) \to \operatorname{Coker}(A)` induced by
$`e_j \mapsto w_je_j`, from [Stacks, Tag 0CE7](https://stacks.math.columbia.edu/tag/0CE7). -/
def picToCoker : T.Pic →ₗ[ℤ] T.Coker :=
  Submodule.mapQ _ _ T.weightScaling T.principalDivisors_le_comap_intersectionRelations

/-- The comparison map on the class of a multidegree. -/
@[simp]
lemma picToCoker_mk (d : T.Component → ℤ) :
    T.picToCoker (Submodule.Quotient.mk d) = Submodule.Quotient.mk (T.weightScaling d) := (rfl)

/-- The comparison map of [Stacks, Tag 0CE7](https://stacks.math.columbia.edu/tag/0CE7) is
injective: a multidegree whose weight rescaling is a combination of the rows of $`A` is itself the
same combination of the rows of $`A'`. -/
theorem picToCoker_injective : Function.Injective T.picToCoker := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H d =>
    rw [picToCoker_mk, Submodule.Quotient.mk_eq_zero, mem_intersectionRelations_iff] at hx
    obtain ⟨v, hv⟩ := hx
    refine (Submodule.Quotient.mk_eq_zero _).2 (T.mem_principalDivisors_iff.2 ⟨v, ?_⟩)
    refine T.weightScaling_injective ?_
    rw [← Matrix.vecMulLinear_apply, ← LinearMap.comp_apply,
      weightScaling_comp_weightedIntersection, Matrix.vecMulLinear_apply, hv]

/-- The image of the comparison map consists of the classes of the weight-rescaled
multidegrees. -/
lemma range_picToCoker :
    LinearMap.range T.picToCoker =
      (LinearMap.range T.weightScaling).map T.intersectionRelations.mkQ :=
  Submodule.range_mapQ _ _ _ _

/-- The comparison map $`\operatorname{Pic}(T) \to \operatorname{Coker}(A)` is surjective exactly
when every component has weight one, that is, exactly when no division by a weight took place. So
the weighted cokernel is a strictly finer invariant than the cokernel of the intersection matrix. -/
theorem picToCoker_surjective_iff :
    Function.Surjective T.picToCoker ↔ ∀ i, T.weight i = 1 := by
  rw [← LinearMap.range_eq_top, range_picToCoker, Submodule.map_mkQ_eq_top,
    sup_eq_right.mpr T.intersectionRelations_le_range_weightScaling]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨d, hd⟩ : Pi.single i (1 : ℤ) ∈ LinearMap.range T.weightScaling := h ▸ Submodule.mem_top
    have hdi : d i * (T.weight i : ℤ) = 1 := by simpa using congrFun hd i
    have hdvd : (T.weight i : ℕ) ∣ 1 := by
      have hz : ((T.weight i : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by
        simpa using Dvd.intro_left (d i) hdi
      exact_mod_cast hz
    exact PNat.coe_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  · rw [LinearMap.range_eq_top]
    exact fun y ↦ ⟨y, funext fun j ↦ by simp [h j]⟩

/-! ### The total degree -/

/-- The total degree $`\sum_j m_j w_j d_j` of a multidegree $`d`, before passing to the Picard
group.

The $`j`-th component contributes its multiplicity times its coordinate, rescaled by $`w_j` so as to
be measured over the residue field rather than over the constant field $`\kappa_j`. This is the
numerical counterpart of the degree over the residue field of a line bundle on the whole special
fibre $`\sum_j m_j C_j`. -/
def totalDegree : (T.Component → ℤ) →ₗ[ℤ] ℤ :=
  Fintype.linearCombination ℤ fun j ↦ (T.multiplicity j : ℤ) * (T.weight j : ℤ)

/-- The total degree, written out as a sum over the components. -/
lemma totalDegree_apply (d : T.Component → ℤ) :
    T.totalDegree d = ∑ j, d j * ((T.multiplicity j : ℤ) * (T.weight j : ℤ)) := by
  simp [totalDegree, Fintype.linearCombination_apply]

/-- The total degree kills the multidegrees coming from the components: this is exactly the fibre
relation $`\sum_j m_j a_{ij} = 0` of a numerical type. -/
lemma totalDegree_comp_weightedIntersection :
    T.totalDegree ∘ₗ T.weightedIntersection.vecMulLinear = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, totalDegree_apply, LinearMap.zero_apply]
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have key : ∀ j, v i * T.weightedIntersection i j * ((T.multiplicity j : ℤ) * (T.weight j : ℤ))
      = v i * ((T.multiplicity j : ℤ) * T.intersection i j) := fun j ↦ by
    rw [← T.weightedIntersection_mul_weight i j]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ key j, ← Finset.mul_sum, T.fiber_relation i, mul_zero]

/-- The total degree of a class in the Picard group of a numerical type. The fibre relation makes
{name}`TauCeti.NumericalType.totalDegree` vanish on the principal multidegrees, so it descends to
$`\operatorname{Pic}(T)`. -/
def degree : T.Pic →ₗ[ℤ] ℤ :=
  Submodule.liftQ _ T.totalDegree <| by
    rw [principalDivisors, LinearMap.range_le_ker_iff]
    exact T.totalDegree_comp_weightedIntersection

/-- The degree of the class of a multidegree is its total degree. -/
@[simp]
lemma degree_mk (d : T.Component → ℤ) :
    T.degree (Submodule.Quotient.mk d) = T.totalDegree d := (rfl)

/-- The degree of the unit multidegree supported at a component. -/
lemma degree_mk_single (i : T.Component) :
    T.degree (Submodule.Quotient.mk (Pi.single i 1)) =
      (T.multiplicity i : ℤ) * (T.weight i : ℤ) := by
  rw [degree_mk, totalDegree, Fintype.linearCombination_apply_single, smul_eq_mul, one_mul]

/-- A class of nonzero total degree has infinite order in $`\operatorname{Pic}(T)`: no nonzero
multiple of it vanishes. -/
theorem smul_ne_zero_of_degree_ne_zero {x : T.Pic} (hx : T.degree x ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    n • x ≠ 0 := by
  intro h
  have hdeg : n * T.degree x = 0 := by
    have := congrArg T.degree h
    rwa [map_smul, map_zero, smul_eq_mul] at this
  exact (mul_eq_zero.mp hdeg).elim hn hx

/-- No nonzero multiple of the class of the unit multidegree supported at the {lean}`i`-th component
vanishes in $`\operatorname{Pic}(T)`, because its total degree is $`m_iw_i \ne 0`. This class is not
the class of the {lean}`i`-th component itself: that is the {lean}`i`-th row of the weighted
intersection matrix, hence principal and zero in $`\operatorname{Pic}(T)`.

Together with the finite generation that $`\operatorname{Pic}(T)` inherits from
$`\mathbb{Z}^{\operatorname{Component}}`, this is half of the assertion that
$`\operatorname{Pic}(T)` is a finitely generated abelian group of rank one. -/
theorem smul_mk_single_ne_zero (i : T.Component) {n : ℤ} (hn : n ≠ 0) :
    n • (Submodule.Quotient.mk (Pi.single i 1) : T.Pic) ≠ 0 := by
  refine T.smul_ne_zero_of_degree_ne_zero ?_ hn
  rw [T.degree_mk_single]
  exact mul_ne_zero (Int.natCast_pos.mpr (T.multiplicity i).pos).ne' (T.weight_ne_zero i)

/-! ### Invariance under equivalences of numerical types -/

namespace Equiv

variable {T} {T' : NumericalType.{v}} {T'' : NumericalType.{w}}

/-- An equivalence of numerical types matches the weighted intersection matrices. -/
lemma weightedIntersection_eq (f : T.Equiv T') :
    T'.weightedIntersection = T.weightedIntersection.submatrix f.toEquiv.symm f.toEquiv.symm := by
  ext a b
  have hA := f.intersection_apply (f.toEquiv.symm a) (f.toEquiv.symm b)
  have hw := f.weight_apply (f.toEquiv.symm b)
  rw [_root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply] at hA
  rw [_root_.Equiv.apply_symm_apply] at hw
  rw [Matrix.submatrix_apply, weightedIntersection_apply, weightedIntersection_apply, hA, hw]

/-- Transporting multidegrees along an equivalence of numerical types intertwines the two maps
whose cokernels are the Picard groups. -/
lemma vecMulLinear_weightedIntersection (f : T.Equiv T') :
    T'.weightedIntersection.vecMulLinear =
      (LinearEquiv.funCongrLeft ℤ ℤ f.toEquiv.symm : (T.Component → ℤ) →ₗ[ℤ] T'.Component → ℤ) ∘ₗ
        T.weightedIntersection.vecMulLinear ∘ₗ
        (LinearEquiv.funCongrLeft ℤ ℤ f.toEquiv : (T'.Component → ℤ) →ₗ[ℤ] T.Component → ℤ) := by
  refine LinearMap.ext fun v ↦ funext fun b ↦ ?_
  rw [f.weightedIntersection_eq]
  simp [Matrix.submatrix_vecMul_equiv, LinearMap.funLeft, Function.comp_def]

/-- An equivalence of numerical types matches the principal multidegrees. -/
lemma map_principalDivisors (f : T.Equiv T') :
    T.principalDivisors.map
        (LinearEquiv.funCongrLeft ℤ ℤ f.toEquiv.symm : (T.Component → ℤ) →ₗ[ℤ] T'.Component → ℤ) =
      T'.principalDivisors := by
  have hT' : T'.principalDivisors =
      LinearMap.range
        ((LinearEquiv.funCongrLeft ℤ ℤ f.toEquiv.symm :
            (T.Component → ℤ) →ₗ[ℤ] T'.Component → ℤ) ∘ₗ
          T.weightedIntersection.vecMulLinear ∘ₗ
          (LinearEquiv.funCongrLeft ℤ ℤ f.toEquiv : (T'.Component → ℤ) →ₗ[ℤ] T.Component → ℤ)) := by
    rw [principalDivisors, f.vecMulLinear_weightedIntersection]
  rw [hT', LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    principalDivisors]

/-- Equivalent numerical types have isomorphic Picard groups. -/
def picCongr (f : T.Equiv T') : T.Pic ≃ₗ[ℤ] T'.Pic :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.funCongrLeft ℤ ℤ f.toEquiv.symm) f.map_principalDivisors

/-- The transported Picard class of a multidegree is the class of the transported
multidegree. -/
@[simp]
lemma picCongr_mk (f : T.Equiv T') (d : T.Component → ℤ) :
    f.picCongr (Submodule.Quotient.mk d) =
      Submodule.Quotient.mk (fun b ↦ d (f.toEquiv.symm b)) := (rfl)

/-- The identity equivalence induces the identity of Picard groups. -/
@[simp]
lemma picCongr_refl : (refl : T.Equiv T).picCongr = LinearEquiv.refl ℤ T.Pic := by
  unfold picCongr
  simp only [refl_toEquiv, _root_.Equiv.refl_symm, LinearEquiv.funCongrLeft_id]
  rw [Submodule.Quotient.equiv_refl]
  apply LinearEquiv.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H d => rfl

/-- A composite of equivalences induces the composite isomorphism of Picard groups. -/
@[simp]
lemma picCongr_trans (f : T.Equiv T') (g : T'.Equiv T'') :
    (f.trans g).picCongr = f.picCongr.trans g.picCongr := by
  unfold picCongr
  simp only [trans_toEquiv, _root_.Equiv.symm_trans, LinearEquiv.funCongrLeft_comp]
  rw [Submodule.Quotient.equiv_trans]

/-- The inverse of an equivalence induces the inverse isomorphism of Picard groups. -/
@[simp]
lemma picCongr_symm (f : T.Equiv T') : f.picCongr.symm = f.symm.picCongr := by
  unfold picCongr
  rw [Submodule.Quotient.equiv_symm]
  simp only [symm_toEquiv, LinearEquiv.funCongrLeft_symm, _root_.Equiv.symm_symm]

/-- The total degree of a class in $`\operatorname{Pic}(T)` does not change under transport along an
equivalence of numerical types. -/
@[simp]
lemma degree_picCongr (f : T.Equiv T') (x : T.Pic) : T'.degree (f.picCongr x) = T.degree x := by
  induction x using Submodule.Quotient.induction_on with
  | H d =>
    rw [picCongr_mk, degree_mk, degree_mk, totalDegree_apply, totalDegree_apply]
    refine (Fintype.sum_equiv f.toEquiv _ _ fun i ↦ ?_).symm
    simp

end Equiv

end NumericalType

end TauCeti
