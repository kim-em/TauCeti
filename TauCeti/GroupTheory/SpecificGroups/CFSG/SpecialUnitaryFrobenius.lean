/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.GroupTheory.SpecificGroups.CFSG.SpecialLinearFrobenius
public import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.GraphAutomorphism
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Elementary
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Primitive
import TauCeti.FieldTheory.Finite.PowAddSelf
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite-field descent of the graph-twisted Frobenius of the special linear group

Let $`d` be a valid Lie-type index with characteristic $`p` and field order $`q = p^e`, and let
$`\theta` be the signed reverse-inverse-transpose automorphism
{name}`Matrix.SpecialLinearGroup.typeAGraphAutomorphism` of $`\operatorname{SL}_{r+1}`. The
graph-twisted Frobenius $`g \mapsto \theta (g^q)` of $`\operatorname{SL}_{r+1}` over the algebraic
closure
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.Closure")}`TauCeti.ValidLieTypeIndex.Closure`
of $`d` is the standard Steinberg map of the unitary groups $`{}^2A_r(q)`. This file identifies its
fixed points with a group of matrices over the field of $`q^2` elements: the points of
$`\operatorname{SL}_{r+1}(\mathbb{F}_{q^2})` fixed by the same formula, with $`x \mapsto x^q` now
the involutive field automorphism of $`\mathbb{F}_{q^2}`. This finite fixed subgroup is the standard
matrix model of the special unitary group $`\operatorname{SU}_{r+1}(q)`, the description of the
twisted groups of type $`A` in Carter's _Simple Groups of Lie Type_, §§13.1 and 14.1.

A point fixed by the twisted Frobenius over the closure is fixed by its square, the entrywise
$`q^2`-power Frobenius, because $`\theta` is an involution commuting with entrywise ring maps. So
its entries lie in the subfield with $`q^2` elements, which is the image of the chosen embedding
{forward_lean}`TauCeti.ValidLieTypeIndex.extensionGaloisFieldEmbedding d 2`, and the coefficient
extension along that embedding is an isomorphism from the finite fixed subgroup onto the fixed
subgroup over the closure.

By {name}`TauCeti.typeAGraphAutomorphism_eq_iff_transpose_mul_conjugator_mul_eq`, the finite fixed
subgroup consists of the determinant-one matrices $`g` with $`(g^q)^T \cdot Q \cdot g = Q`, where
$`Q` is the signed reversal matrix: the isometries of determinant one of the sesquilinear form of
Gram matrix $`Q` relative to $`x \mapsto x^q`
({forward (full := TauCeti.ValidLieTypeIndex.mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff)}`mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff`).
Since $`Q^T = (-1)^r \cdot Q`, this form is Hermitian for even $`r` or in characteristic two, and
skew-Hermitian otherwise. It is {forward}`TauCeti.ValidLieTypeIndex.unitaryForm`, Mathlib's
sesquilinear map {name}`Matrix.toLinearMapₛₗ₂'` of Gram matrix $`Q`, and
$`\operatorname{SU}_{r+1}(q)` preserves it.

For $`\varepsilon = (-1)^r`, the trace $`t \mapsto t + \varepsilon t^q` of the field with $`q^2`
elements is onto the elements $`s` with $`s^q = \varepsilon s` and has a nonzero kernel element
({name}`TauCeti.FiniteField.exists_add_neg_one_pow_mul_pow_eq` and
{name}`TauCeti.FiniteField.exists_ne_zero_add_neg_one_pow_mul_pow_eq_zero`). These are the
hypotheses of {name}`Matrix.isPreprimitive_isotropicPoints` and
{name}`Matrix.mem_center_specialIsometryGroup_of_forall_smul_eq`, so $`\operatorname{SU}_{r+1}(q)`
acts primitively on the isotropic points of projective space and an element fixing all of them is
central (trivially so in rank $`0`, where the group is trivial).

The field with $`q^2` elements and its embedding come from
{module}`TauCeti.GroupTheory.SpecificGroups.CFSG.Frobenius`, and the entrywise description of the
special linear matrices with coordinates in it from
{module}`TauCeti.GroupTheory.SpecificGroups.CFSG.SpecialLinearFrobenius`. The square relation for
the twisted Frobenius is
{name}`Matrix.SpecialLinearGroup.typeAGraphAutomorphism_comp_map_comp_self`.

## Main definitions

* {forward}`TauCeti.ValidLieTypeIndex.galoisFieldTwistedFrobenius`: the graph-twisted $`q`-power
  Frobenius of $`\operatorname{SL}_{r+1}(\mathbb{F}_{q^2})`.
* {forward}`TauCeti.ValidLieTypeIndex.unitaryForm`: the form $`B(x, y) = \sigma(x)^T Q y` of
  $`\operatorname{SU}_{r+1}(q)`, with $`\sigma : x \mapsto x^q`.
* {forward}`TauCeti.ValidLieTypeIndex.specialUnitaryEquivFrobeniusFixedPoints`: the isomorphism
  between its fixed subgroup and the fixed subgroup of the graph-twisted Frobenius over the closure.

## Main results

* {forward}`TauCeti.ValidLieTypeIndex.coe_iterateFrobenius_galoisField`: the $`q`-power Frobenius of
  the field with $`q^2` elements is $`x \mapsto x^q`.
* {forward}`TauCeti.ValidLieTypeIndex.mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff`: the finite
  fixed points are the isometries of determinant one of the form of Gram matrix $`Q`.
* {forward}`TauCeti.ValidLieTypeIndex.fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup`:
  the same statement as an equality with the special isometry group
  {name}`Matrix.specialIsometryGroup`.
* {forward}`TauCeti.ValidLieTypeIndex.unitaryForm_apply`: the form is the dot product
  $`\sigma(x) \cdot (Q y)`.
* {forward}`TauCeti.ValidLieTypeIndex.unitaryForm_smul_left`: semilinearity in the first argument,
  $`B(c x, y) = c^q B(x, y)`.
* {forward}`TauCeti.ValidLieTypeIndex.unitaryForm_swap`: the form is $`(-1)^r`-Hermitian.
* {forward}`TauCeti.ValidLieTypeIndex.unitaryForm_mulVec_mulVec`: $`\operatorname{SU}_{r+1}(q)`
  preserves the form.
* {forward}`TauCeti.ValidLieTypeIndex.unitaryForm_single_single_eq_zero_of_ne`: coordinate vectors
  $`e_i` and $`e_j` are orthogonal for the unitary form whenever
  {forward_lean (ns := TauCeti.ValidLieTypeIndex)}`(j : Fin (r + 1)) ≠ (i : Fin (r + 1)).rev` (and
  $`e_i` is isotropic off the middle coordinate).
* {forward}`TauCeti.ValidLieTypeIndex.exists_notMem_span_and_comp_dotProduct_mulVec_eq_zero_of_three_le`:
  in rank $`3 \le r`, there exist two linearly independent orthogonal isotropic vectors for the
  unitary form.
* {forward}`TauCeti.ValidLieTypeIndex.isPretransitive_elementaryUnitaryGroup_galoisField`: the
  subgroup generated by unitary transvections already acts transitively on the isotropic points.
* {forward}`TauCeti.ValidLieTypeIndex.isPreprimitive_isotropicPoints_galoisField`:
  $`\operatorname{SU}_{r+1}(q)` acts primitively on its isotropic points.
* {forward}`TauCeti.ValidLieTypeIndex.mem_center_specialIsometryGroup_of_forall_smul_eq_galoisField`:
  an element of $`\operatorname{SU}_{r+1}(q)` fixing every isotropic point is central (trivially so
  in rank $`0`).
* {forward}`TauCeti.ValidLieTypeIndex.specialLinear_map_extensionGaloisFieldEmbedding_fixedSubgroup`:
  the coefficient extension carries the finite fixed subgroup onto the fixed subgroup over the
  closure.

## References

* R. W. Carter, _Simple Groups of Lie Type_, Wiley (1972), §§13.1 and 14.1.
* R. Steinberg, _Endomorphisms of linear algebraic groups_, Memoirs AMS *80* (1968), §11.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.ValidLieTypeIndex

variable {d : ValidLieTypeIndex}

/-! ### The graph-twisted Frobenius over the field with $`q^2` elements -/

variable (d) in
/-- *The graph-twisted $`q`-power Frobenius of $`\operatorname{SL}_{r+1}(\mathbb{F}_{q^2})`*,
$`g \mapsto \theta (g^q)`, with $`\theta` the signed reverse-inverse-transpose automorphism and
$`x \mapsto x^q` the involutive automorphism of the field with $`q^2` elements. Its fixed subgroup
is the special unitary group $`\operatorname{SU}_{r+1}(q)` of the form described in
{forward}`mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff`. -/
def galoisFieldTwistedFrobenius (r : ℕ) :
    SpecialLinearGroup (Fin (r + 1)) (GaloisField d.characteristic (d.fieldExponent * 2)) →*
      SpecialLinearGroup (Fin (r + 1)) (GaloisField d.characteristic (d.fieldExponent * 2)) :=
  (SpecialLinearGroup.typeAGraphAutomorphism r _).toMonoidHom.comp
    (SpecialLinearGroup.map
      (iterateFrobenius (GaloisField d.characteristic (d.fieldExponent * 2)) d.characteristic
        d.fieldExponent))

/-- The graph-twisted Frobenius applies signed reverse inverse transpose to the entrywise
$`q`-th power. -/
theorem galoisFieldTwistedFrobenius_apply (r : ℕ)
    (g : SpecialLinearGroup (Fin (r + 1))
      (GaloisField d.characteristic (d.fieldExponent * 2))) :
    d.galoisFieldTwistedFrobenius r g =
      SpecialLinearGroup.typeAGraphAutomorphism r _
        (SpecialLinearGroup.map
          (iterateFrobenius (GaloisField d.characteristic (d.fieldExponent * 2))
            d.characteristic d.fieldExponent) g) :=
  (rfl)

/-- The $`q`-power Frobenius of the field with $`q^2` elements, which the graph-twisted Frobenius
applies entrywise, is $`x \mapsto x^q`. -/
@[simp]
theorem coe_iterateFrobenius_galoisField :
    ⇑(iterateFrobenius (GaloisField d.characteristic (d.fieldExponent * 2)) d.characteristic
      d.fieldExponent) = (· ^ d.fieldOrder) :=
  funext fun x ↦ by rw [iterateFrobenius_def, d.fieldOrder_eq_characteristic_pow]

/-- *The fixed points of the graph-twisted Frobenius are special unitary matrices.* A matrix
{lean}`g` of $`\operatorname{SL}_{r+1}(\mathbb{F}_{q^2})` is fixed exactly when
$`(g^q)^T \cdot Q \cdot g = Q`, with $`Q` the signed reversal matrix: {lean}`g` preserves the
sesquilinear form of Gram matrix $`Q` relative to $`x \mapsto x^q`.
-/
theorem mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff (r : ℕ)
    (g : SpecialLinearGroup (Fin (r + 1))
      (GaloisField d.characteristic (d.fieldExponent * 2))) :
    g ∈ fixedSubgroup (d.galoisFieldTwistedFrobenius r) ↔
      ((g : Matrix (Fin (r + 1)) (Fin (r + 1))
            (GaloisField d.characteristic (d.fieldExponent * 2))).map (· ^ d.fieldOrder))ᵀ *
          (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
            Matrix (Fin (r + 1)) (Fin (r + 1))
              (GaloisField d.characteristic (d.fieldExponent * 2))) * g =
        (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
          Matrix (Fin (r + 1)) (Fin (r + 1))
            (GaloisField d.characteristic (d.fieldExponent * 2))) := by
  rw [mem_fixedSubgroup, galoisFieldTwistedFrobenius_apply,
    ← SpecialLinearGroup.toGL_injective.eq_iff, SpecialLinearGroup.toGL_typeAGraphAutomorphism,
    typeAGraphAutomorphism_eq_iff_transpose_mul_conjugator_mul_eq,
    SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.coe_GL_coe_matrix,
    SpecialLinearGroup.map_apply_coe, coe_iterateFrobenius_galoisField]

/-- *The finite special unitary group is a special isometry group.* The fixed points of the
graph-twisted Frobenius of $`\operatorname{SL}_{r+1}(\mathbb{F}_{q^2})` are the special isometries
of the sesquilinear form of Gram matrix $`Q` relative to the involution $`x \mapsto x^q`, with $`Q`
the signed reversal matrix. Since $`Q^T = (-1)^r \cdot Q`
({name}`TauCeti.transpose_typeAGraphConjugator`), this form is $`(-1)^r`-Hermitian. -/
theorem fixedSubgroup_galoisFieldTwistedFrobenius_eq_specialIsometryGroup (r : ℕ) :
    fixedSubgroup (d.galoisFieldTwistedFrobenius r) =
      (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
          Matrix (Fin (r + 1)) (Fin (r + 1))
            (GaloisField d.characteristic (d.fieldExponent * 2))).specialIsometryGroup
        (iterateFrobenius (GaloisField d.characteristic (d.fieldExponent * 2)) d.characteristic
          d.fieldExponent) := by
  ext g
  rw [mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff, Matrix.mem_specialIsometryGroup_iff,
    coe_iterateFrobenius_galoisField]

/-! ### The unitary form -/

section UnitaryForm

variable {r : ℕ}

/-- The $`q`-power Frobenius $`\sigma` of the field with $`q^2` elements is an involution, an
instance of {name}`TauCeti.FiniteField.iterateFrobenius_involutive`. -/
theorem involutive_iterateFrobenius_galoisField :
    Function.Involutive (iterateFrobenius (GaloisField d.characteristic (d.fieldExponent * 2))
      d.characteristic d.fieldExponent) :=
  FiniteField.iterateFrobenius_involutive
    (GaloisField.card _ _ (Nat.mul_ne_zero d.fieldExponent_pos.ne' two_ne_zero))

/-- The $`\sigma`-sesquilinear form of Gram matrix $`Q` is $`(-1)^r`-Hermitian:
$`\sigma(Q)^T = (-1)^r \cdot Q`, with $`\sigma` the $`q`-power Frobenius and $`Q` the signed
reversal matrix. -/
theorem transpose_map_typeAGraphConjugator_galoisField :
    ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) _).map
        (iterateFrobenius (GaloisField d.characteristic (d.fieldExponent * 2)) d.characteristic
          d.fieldExponent))ᵀ =
      (-1 : GaloisField d.characteristic (d.fieldExponent * 2)) ^ r •
        (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) _) := by
  rw [map_coe_typeAGraphConjugator, transpose_typeAGraphConjugator]

variable (d r) in
/-- *The form of the special unitary group* $`\operatorname{SU}_{r+1}(q)`: the sesquilinear form
$`B(x, y) = \sigma(x)^T Q y` on $`\mathbb{F}_{q^2}^{r + 1}`, with $`\sigma : x \mapsto x^q` and $`Q`
the signed reversal matrix, as Mathlib's sesquilinear map {name}`Matrix.toLinearMapₛₗ₂'` of Gram
matrix $`Q`. It is $`\sigma`-semilinear in $`x` and linear in $`y`, and
$`B(y, x) = (-1)^r \sigma(B(x, y))` ({forward}`TauCeti.ValidLieTypeIndex.unitaryForm_swap`). -/
def unitaryForm :
    (Fin (r + 1) → GaloisField d.characteristic (d.fieldExponent * 2))
      →ₛₗ[iterateFrobenius (GaloisField d.characteristic (d.fieldExponent * 2)) d.characteristic
        d.fieldExponent]
      (Fin (r + 1) → GaloisField d.characteristic (d.fieldExponent * 2))
        →ₗ[GaloisField d.characteristic (d.fieldExponent * 2)]
        GaloisField d.characteristic (d.fieldExponent * 2) :=
  toLinearMapₛₗ₂' (GaloisField d.characteristic (d.fieldExponent * 2))
    (iterateFrobenius _ d.characteristic d.fieldExponent) (RingHom.id _)
    (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) (GaloisField d.characteristic (d.fieldExponent * 2)))

/-- The form is the dot product $`B(x, y) = \sigma(x) \cdot (Q y)`. -/
theorem unitaryForm_apply
    (x y : Fin (r + 1) → GaloisField d.characteristic (d.fieldExponent * 2)) :
    unitaryForm d r x y =
      (iterateFrobenius _ d.characteristic d.fieldExponent ∘ x) ⬝ᵥ
        ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) _) *ᵥ y) := by
  simp only [unitaryForm, toLinearMapₛₗ₂'_apply, dotProduct, mulVec, Finset.mul_sum,
    Function.comp_apply, RingHom.id_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- *The form is $`(-1)^r`-Hermitian*: $`B(y, x) = (-1)^r B(x, y)^q`. -/
theorem unitaryForm_swap (x y : Fin (r + 1) → GaloisField d.characteristic (d.fieldExponent * 2)) :
    unitaryForm d r y x = (-1) ^ r * unitaryForm d r x y ^ d.fieldOrder := by
  have hσ := apply_comp_dotProduct_mulVec involutive_iterateFrobenius_galoisField
    transpose_map_typeAGraphConjugator_galoisField x y
  rw [← unitaryForm_apply, ← unitaryForm_apply, coe_iterateFrobenius_galoisField] at hσ
  beta_reduce at hσ
  rw [hσ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- An element {lean}`g` of $`\operatorname{SU}_{r+1}(q)` satisfies $`\sigma(g)^T Q g = Q`, with
$`\sigma` the $`q`-power Frobenius: {name}`mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff` with
$`\sigma` in place of $`x \mapsto x^q`. -/
theorem transpose_map_mul_mul_self_of_mem
    (g : fixedSubgroup (d.galoisFieldTwistedFrobenius r)) :
    ((g : Matrix (Fin (r + 1)) (Fin (r + 1)) _).map
        (iterateFrobenius (GaloisField d.characteristic (d.fieldExponent * 2)) d.characteristic
          d.fieldExponent))ᵀ *
        (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
          Matrix (Fin (r + 1)) (Fin (r + 1)) _) * (g : Matrix (Fin (r + 1)) (Fin (r + 1)) _) =
      (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) _) := by
  rw [coe_iterateFrobenius_galoisField, ← mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff]
  exact g.property

/-- *The special unitary group preserves its form*: $`B(g x, g y) = B(x, y)` for every {lean}`g` in
$`\operatorname{SU}_{r+1}(q)`. -/
@[simp]
theorem unitaryForm_mulVec_mulVec (g : fixedSubgroup (d.galoisFieldTwistedFrobenius r))
    (x y : Fin (r + 1) → GaloisField d.characteristic (d.fieldExponent * 2)) :
    unitaryForm d r ((g : Matrix (Fin (r + 1)) (Fin (r + 1)) _) *ᵥ x)
        ((g : Matrix (Fin (r + 1)) (Fin (r + 1)) _) *ᵥ y) =
      unitaryForm d r x y := by
  rw [unitaryForm_apply, unitaryForm_apply]
  exact comp_mulVec_dotProduct_mulVec_mulVec (transpose_map_mul_mul_self_of_mem g) x y

/-- The form is semilinear in its first argument: $`B(c x, y) = c^q B(x, y)`. -/
theorem unitaryForm_smul_left (c : GaloisField d.characteristic (d.fieldExponent * 2))
    (x y : Fin (r + 1) → GaloisField d.characteristic (d.fieldExponent * 2)) :
    unitaryForm d r (c • x) y = c ^ d.fieldOrder * unitaryForm d r x y := by
  rw [LinearMap.map_smulₛₗ₂, coe_iterateFrobenius_galoisField, smul_eq_mul]

/-- *Orthogonality and isotropy of coordinate vectors.* The coordinate vectors $`e_i` and $`e_j` are
orthogonal for the form $`B(x, y) = \sigma(x)^T Q y` whenever {lean}`j ≠ i.rev` (in particular,
$`e_i` is isotropic unless {lean}`i = i.rev`): the entry $`Q_{ij}` vanishes off the anti-diagonal.
-/
theorem unitaryForm_single_single_eq_zero_of_ne {i j : Fin (r + 1)} (hij : j ≠ i.rev) :
    unitaryForm d r (Pi.single i 1) (Pi.single j 1) = 0 := by
  rw [unitaryForm, toLinearMapₛₗ₂'_single, typeAGraphConjugator_apply]
  simp only [hij, ↓reduceIte]

/-- In rank $`3 \le r`, there exist two linearly independent orthogonal isotropic vectors for the
form $`B(x, y) = \sigma(x)^T Q y`. -/
theorem exists_notMem_span_and_comp_dotProduct_mulVec_eq_zero_of_three_le (hr : 3 ≤ r) :
    ∃ u w : Fin (r + 1) → GaloisField d.characteristic (d.fieldExponent * 2),
      u ≠ 0 ∧ w ∉ GaloisField d.characteristic (d.fieldExponent * 2) ∙ u ∧
        (iterateFrobenius _ d.characteristic d.fieldExponent ∘ u) ⬝ᵥ
          ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
            Matrix (Fin (r + 1)) (Fin (r + 1)) _) *ᵥ u) = 0 ∧
        (iterateFrobenius _ d.characteristic d.fieldExponent ∘ w) ⬝ᵥ
          ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
            Matrix (Fin (r + 1)) (Fin (r + 1)) _) *ᵥ w) = 0 ∧
        (iterateFrobenius _ d.characteristic d.fieldExponent ∘ u) ⬝ᵥ
          ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
            Matrix (Fin (r + 1)) (Fin (r + 1)) _) *ᵥ w) = 0 := by
  let i₀ : Fin (r + 1) := ⟨0, by omega⟩; let i₁ : Fin (r + 1) := ⟨1, by omega⟩
  refine ⟨Pi.single i₀ 1, Pi.single i₁ 1, Pi.single_ne_zero_iff.mpr one_ne_zero, ?_, ?_, ?_, ?_⟩
  · intro h; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    simpa [i₀, i₁] using congrFun ha i₁
  · exact d.unitaryForm_apply _ _ ▸
      d.unitaryForm_single_single_eq_zero_of_ne (by simp [i₀, Fin.ext_iff]; omega)
  · exact d.unitaryForm_apply _ _ ▸
      d.unitaryForm_single_single_eq_zero_of_ne (by simp [i₁, Fin.ext_iff]; omega)
  · exact d.unitaryForm_apply _ _ ▸
      d.unitaryForm_single_single_eq_zero_of_ne (by simp [i₀, i₁, Fin.ext_iff]; omega)

end UnitaryForm

/-! ### The action on isotropic points -/

section IsotropicPoints

variable {r : ℕ}

/-- The field with $`q^2` elements has $`q^2` elements, with $`q = p^e`. -/
theorem natCard_galoisField_mul_two :
    Nat.card (GaloisField d.characteristic (d.fieldExponent * 2)) =
      (d.characteristic ^ d.fieldExponent) ^ 2 := by
  rw [GaloisField.card _ _ (Nat.mul_ne_zero d.fieldExponent_pos.ne' two_ne_zero), pow_mul]

/-- The trace $`t \mapsto t + (-1)^r \sigma(t)` is onto the elements {lean}`s` with
$`\sigma(s) = (-1)^r s`. -/
theorem exists_add_neg_one_pow_mul_iterateFrobenius_eq
    {s : GaloisField d.characteristic (d.fieldExponent * 2)}
    (hs : iterateFrobenius _ d.characteristic d.fieldExponent s = (-1) ^ r * s) :
    ∃ t, t + (-1) ^ r * iterateFrobenius _ d.characteristic d.fieldExponent t = s := by
  simp_rw [iterateFrobenius_def] at hs ⊢
  exact FiniteField.exists_add_neg_one_pow_mul_pow_eq natCard_galoisField_mul_two r hs

/-- The trace $`t \mapsto t + (-1)^r \sigma(t)` has a nonzero kernel element. -/
theorem exists_ne_zero_add_neg_one_pow_mul_iterateFrobenius_eq_zero :
    ∃ a ≠ (0 : GaloisField d.characteristic (d.fieldExponent * 2)),
      a + (-1) ^ r * iterateFrobenius _ d.characteristic d.fieldExponent a = 0 := by
  simp_rw [iterateFrobenius_def]
  exact FiniteField.exists_ne_zero_add_neg_one_pow_mul_pow_eq_zero natCard_galoisField_mul_two r

/-- *$`\operatorname{SU}_{r+1}(q)` acts primitively on its isotropic points.* The special isometry
group of the form $`B(x, y) = \sigma(x)^T Q y`, with $`\sigma : x \mapsto x^q` and $`Q` the signed
reversal matrix, acts primitively on the isotropic points of the projective space of
$`\mathbb{F}_{q^2}^{r + 1}`. -/
instance isPreprimitive_isotropicPoints_galoisField :
    MulAction.IsPreprimitive
      ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
        Matrix (Fin (r + 1)) (Fin (r + 1))
          (GaloisField d.characteristic (d.fieldExponent * 2))).specialIsometryGroup
        (iterateFrobenius _ d.characteristic d.fieldExponent))
      ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
        Matrix (Fin (r + 1)) (Fin (r + 1))
          (GaloisField d.characteristic (d.fieldExponent * 2))).isotropicPoints
        (iterateFrobenius _ d.characteristic d.fieldExponent)) :=
  isPreprimitive_isotropicPoints involutive_iterateFrobenius_galoisField
    transpose_map_typeAGraphConjugator_galoisField (isUnits_det_units _).ne_zero
    (fun _ ↦ exists_add_neg_one_pow_mul_iterateFrobenius_eq)
    exists_ne_zero_add_neg_one_pow_mul_iterateFrobenius_eq_zero

/-- The subgroup generated by unitary transvections in $`\operatorname{SU}_{r+1}(q)` already acts
transitively on the isotropic points, over every finite field, including characteristic two. -/
instance isPretransitive_elementaryUnitaryGroup_galoisField :
    MulAction.IsPretransitive
      ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
        Matrix (Fin (r + 1)) (Fin (r + 1))
          (GaloisField d.characteristic (d.fieldExponent * 2))).elementaryUnitaryGroup
        (iterateFrobenius _ d.characteristic d.fieldExponent))
      ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
        Matrix (Fin (r + 1)) (Fin (r + 1))
          (GaloisField d.characteristic (d.fieldExponent * 2))).isotropicPoints
        (iterateFrobenius _ d.characteristic d.fieldExponent)) :=
  isPretransitive_elementaryUnitaryGroup involutive_iterateFrobenius_galoisField
    transpose_map_typeAGraphConjugator_galoisField (isUnits_det_units _).ne_zero
    (fun _ ↦ exists_add_neg_one_pow_mul_iterateFrobenius_eq)
    exists_ne_zero_add_neg_one_pow_mul_iterateFrobenius_eq_zero

/-- In positive rank {lean}`r`, the coordinate vector $`e_0` gives an isotropic point. -/
instance nonempty_isotropicPoints_galoisField [NeZero r] :
    Nonempty ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
      Matrix (Fin (r + 1)) (Fin (r + 1))
        (GaloisField d.characteristic (d.fieldExponent * 2))).isotropicPoints
      (iterateFrobenius _ d.characteristic d.fieldExponent)) := by
  have h0 : (0 : Fin (r + 1)) ≠ Fin.rev 0 := by
    rw [Fin.rev_zero, ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    exact (NeZero.ne r).symm
  have hiso := unitaryForm_single_single_eq_zero_of_ne (d := d) h0
  rw [unitaryForm_apply] at hiso
  exact ⟨⟨_, (mk_mem_isotropicPoints_iff (Pi.single_ne_zero_iff.mpr one_ne_zero)).mpr hiso⟩⟩

/-- *An element of $`\operatorname{SU}_{r+1}(q)` fixing every isotropic point is central.* In rank
$`r = 0` the group is trivial. Here $`\operatorname{SU}_{r+1}(q)` is the special isometry group of
the form $`B(x, y) = \sigma(x)^T Q y`, with $`\sigma : x \mapsto x^q` and $`Q` the signed reversal
matrix. -/
theorem mem_center_specialIsometryGroup_of_forall_smul_eq_galoisField
    {g : (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
      Matrix (Fin (r + 1)) (Fin (r + 1))
        (GaloisField d.characteristic (d.fieldExponent * 2))).specialIsometryGroup
      (iterateFrobenius _ d.characteristic d.fieldExponent)}
    (hg : ∀ p : (typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
      Matrix (Fin (r + 1)) (Fin (r + 1))
        (GaloisField d.characteristic (d.fieldExponent * 2))).isotropicPoints
      (iterateFrobenius _ d.characteristic d.fieldExponent), g • p = p) :
    g ∈ Subgroup.center
      ((typeAGraphConjugator r (GaloisField d.characteristic (d.fieldExponent * 2)) :
        Matrix (Fin (r + 1)) (Fin (r + 1))
          (GaloisField d.characteristic (d.fieldExponent * 2))).specialIsometryGroup
        (iterateFrobenius _ d.characteristic d.fieldExponent)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : g = 1 :=
      Subtype.ext (Subsingleton.elim (α := Matrix.SpecialLinearGroup (Fin 1) _) _ _)
    exact one_mem _
  have : NeZero r := ⟨hr.ne'⟩
  exact mem_center_specialIsometryGroup_of_forall_smul_eq involutive_iterateFrobenius_galoisField
    transpose_map_typeAGraphConjugator_galoisField (isUnits_det_units _).ne_zero
    (fun _ ↦ exists_add_neg_one_pow_mul_iterateFrobenius_eq)
    exists_ne_zero_add_neg_one_pow_mul_iterateFrobenius_eq_zero hg

end IsotropicPoints

/-! ### Descent to the closure -/

/-- The coefficient extension along the embedding of the field with $`q^2` elements intertwines
the finite graph-twisted Frobenius with the graph-twisted Frobenius over the closure. -/
private theorem specialLinear_map_extensionGaloisFieldEmbedding_comp (r : ℕ) :
    (SpecialLinearGroup.map (n := Fin (r + 1))
        (d.extensionGaloisFieldEmbedding 2 two_ne_zero)).comp (d.galoisFieldTwistedFrobenius r) =
      ((SpecialLinearGroup.typeAGraphAutomorphism r d.Closure : _ →* _).comp
        (SpecialLinearGroup.map
          (iterateFrobenius d.Closure d.characteristic d.fieldExponent))).comp
        (SpecialLinearGroup.map (d.extensionGaloisFieldEmbedding 2 two_ne_zero)) := by
  refine MonoidHom.ext fun g ↦ ?_
  simp only [MonoidHom.comp_apply, galoisFieldTwistedFrobenius_apply, MonoidHom.coe_ofClass,
    SpecialLinearGroup.map_typeAGraphAutomorphism]
  rw [← MonoidHom.comp_apply (SpecialLinearGroup.map _), SpecialLinearGroup.map_comp_map,
    (d.extensionGaloisFieldEmbedding 2 two_ne_zero).iterateFrobenius_comm d.characteristic
      d.fieldExponent,
    ← SpecialLinearGroup.map_comp_map, MonoidHom.comp_apply]

/-- A special linear matrix over the closure fixed by the graph-twisted Frobenius is fixed by its
square, the entrywise $`q^2`-power map, so it has coordinates in the field with $`q^2` elements. -/
private theorem fixedSubgroup_le_range_extensionGaloisFieldEmbedding (r : ℕ) :
    fixedSubgroup ((SpecialLinearGroup.typeAGraphAutomorphism r d.Closure : _ →* _).comp
        (SpecialLinearGroup.map
          (iterateFrobenius d.Closure d.characteristic d.fieldExponent))) ≤
      (SpecialLinearGroup.map (n := Fin (r + 1))
        (d.extensionGaloisFieldEmbedding 2 two_ne_zero)).range := by
  intro g hg
  -- The square of the twisted Frobenius is the entrywise `q²`-power Frobenius.
  have hg₂ : g ∈ fixedSubgroup (SpecialLinearGroup.map
      (iterateFrobenius d.Closure d.characteristic (d.fieldExponent * 2))) := by
    rw [mul_two, iterateFrobenius_add,
      ← SpecialLinearGroup.typeAGraphAutomorphism_comp_map_comp_self]
    exact fixedSubgroup_le_fixedSubgroup_pow _ 2 hg
  rw [mem_fixedSubgroup] at hg₂
  rw [specialLinear_mem_range_extensionGaloisFieldEmbedding_iff]
  intro i j
  have h := congrArg (fun x : SpecialLinearGroup (Fin (r + 1)) d.Closure ↦ x i j) hg₂
  simpa only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    iterateFrobenius_def, pow_mul, ← d.fieldOrder_eq_characteristic_pow] using h

/-- *The coefficient extension carries the finite fixed subgroup onto the fixed subgroup over the
closure.* The image of the points of $`\operatorname{SL}_{r+1}(\mathbb{F}_{q^2})` fixed by the
finite graph-twisted Frobenius is exactly the group of points of $`\operatorname{SL}_{r+1}` over the
closure fixed by $`g \mapsto \theta (g^q)`. -/
theorem specialLinear_map_extensionGaloisFieldEmbedding_fixedSubgroup (r : ℕ) :
    (fixedSubgroup (d.galoisFieldTwistedFrobenius r)).map
        (SpecialLinearGroup.map (d.extensionGaloisFieldEmbedding 2 two_ne_zero)) =
      fixedSubgroup ((SpecialLinearGroup.typeAGraphAutomorphism r d.Closure : _ →* _).comp
        (SpecialLinearGroup.map
          (iterateFrobenius d.Closure d.characteristic d.fieldExponent))) := by
  rw [MonoidHom.map_fixedSubgroup_of_injective _
      (specialLinear_map_extensionGaloisFieldEmbedding_comp r)
      (SpecialLinearGroup.map_injective (RingHom.injective _)),
    inf_eq_right]
  exact fixedSubgroup_le_range_extensionGaloisFieldEmbedding r

variable (d) in
/-- *The finite special unitary group is the group of fixed points of the graph-twisted Frobenius of
$`\operatorname{SL}_{r+1}` over the closure.* The coefficient extension along the embedding of the
field with $`q^2` elements restricts to an isomorphism between the two fixed subgroups. -/
def specialUnitaryEquivFrobeniusFixedPoints (r : ℕ) :
    fixedSubgroup (d.galoisFieldTwistedFrobenius r) ≃*
      fixedSubgroup ((SpecialLinearGroup.typeAGraphAutomorphism r d.Closure :
          SpecialLinearGroup (Fin (r + 1)) d.Closure →*
            SpecialLinearGroup (Fin (r + 1)) d.Closure).comp
        (SpecialLinearGroup.map
          (iterateFrobenius d.Closure d.characteristic d.fieldExponent))) :=
  ((fixedSubgroup (d.galoisFieldTwistedFrobenius r)).equivMapOfInjective _
      (SpecialLinearGroup.map_injective (RingHom.injective _))).trans
    (MulEquiv.subgroupCongr (specialLinear_map_extensionGaloisFieldEmbedding_fixedSubgroup r))

/-- The isomorphism with the fixed points over the closure is the entrywise extension of
coefficients along the embedding of the field with $`q^2` elements. -/
@[simp]
theorem coe_specialUnitaryEquivFrobeniusFixedPoints (r : ℕ)
    (g : fixedSubgroup (d.galoisFieldTwistedFrobenius r)) :
    (((d.specialUnitaryEquivFrobeniusFixedPoints r g : SpecialLinearGroup (Fin (r + 1))
        d.Closure)) : Matrix (Fin (r + 1)) (Fin (r + 1)) d.Closure) =
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) _).map
        (d.extensionGaloisFieldEmbedding 2 two_ne_zero) := (rfl)

end TauCeti.ValidLieTypeIndex

end
